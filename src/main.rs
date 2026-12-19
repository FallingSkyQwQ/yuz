use serde::Deserialize;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use yuz::{
    artifact::{self, Package},
    ast::Item,
};

#[derive(Default, Deserialize)]
struct Manifest {
    #[serde(default)]
    package: PackageConfig,
    #[serde(default)]
    resources: BTreeMap<String, String>,
    #[serde(default)]
    dependencies: BTreeMap<String, yuz::project::Dependency>,
}
#[derive(Default, Deserialize)]
struct PackageConfig {
    name: Option<String>,
}
#[derive(Clone, Copy, PartialEq)]
enum Engine {
    Auto,
    Reference,
    Vm,
    Jit,
}
impl Engine {
    fn parse(value: &str) -> Result<Self, String> {
        match value {
            "auto" => Ok(Self::Auto),
            "reference" => Ok(Self::Reference),
            "vm" => Ok(Self::Vm),
            "jit" => Ok(Self::Jit),
            _ => Err(format!(
                "unknown engine `{value}`; use auto/reference/vm/jit"
            )),
        }
    }
}
fn execution_args(args: &[String]) -> Result<(Option<&str>, Engine, bool), String> {
    let mut input = None;
    let mut engine = Engine::Auto;
    let mut statistics = false;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--stats" => statistics = true,
            "--engine" => {
                index += 1;
                engine = Engine::parse(args.get(index).ok_or("missing engine")?)?;
            }
            a if a.starts_with('-') => return Err(format!("unknown execution option `{a}`")),
            a => {
                if input.replace(a).is_some() {
                    return Err("only one entry may be specified".into());
                }
            }
        }
        index += 1;
    }
    Ok((input, engine, statistics))
}
fn main() {
    if let Err(message) = entry() {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
fn entry() -> Result<(), String> {
    if std::env::args().nth(1).as_deref() == Some("--licenses") {
        print!("{}", include_str!("../THIRD_PARTY_NOTICES"));
        return Ok(());
    }
    let executable = std::env::current_exe().map_err(|e| e.to_string())?;
    if let Some(package) = artifact::read_embedded(&executable)? {
        let args: Vec<String> = std::env::args().skip(1).collect();
        let (input, engine, statistics) = execution_args(&args)?;
        if input.is_some() {
            return Err("embedded programs do not take an entry file".into());
        }
        return run(&package, None, engine, statistics);
    }
    let args: Vec<String> = std::env::args().skip(1).collect();
    let Some(command) = args.first().map(String::as_str) else {
        help();
        return Ok(());
    };
    match command {
        "--help" | "-h" | "help" => {
            help();
            Ok(())
        }
        "--version" | "-V" => {
            println!("yuz {}", env!("CARGO_PKG_VERSION"));
            Ok(())
        }
        "run" | "check" | "test" => {
            let (input, engine, statistics) = execution_args(&args[1..])?;
            let package = load(input)?;
            match command {
                "run" => run(&package, None, engine, statistics),
                "check" => {
                    println!("checked {}", package.source_name);
                    Ok(())
                }
                _ => {
                    let names: Vec<String> = package
                        .program
                        .items
                        .iter()
                        .filter_map(|i| {
                            if let Item::Function(f) = i {
                                if f.name.starts_with("test_") {
                                    Some(f.name.clone())
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        })
                        .collect();
                    if names.is_empty() {
                        return Err("no test_ functions found".into());
                    }
                    let mut failures = 0;
                    for name in &names {
                        match run(&package, Some(name), engine, statistics) {
                            Ok(()) => println!("PASS {name}"),
                            Err(e) => {
                                failures += 1;
                                eprintln!("FAIL {name}: {e}");
                            }
                        }
                    }
                    println!("{} passed; {failures} failed", names.len() - failures);
                    if failures == 0 {
                        Ok(())
                    } else {
                        Err("tests failed".into())
                    }
                }
            }
        }
        "build" => build(&args[1..]),
        "lsp" => std::process::exit(yuz::lsp::run_stdio()),

        "fmt" => Err("fmt is not available".into()),
        _ => Err(format!("unknown command `{command}`; use yuz --help")),
    }
}
fn lower_package(
    package: &Package,
    entry: &str,
) -> Result<yuz::vm::ir::Module, yuz::vm::ir::LowerError> {
    match package
        .checked
        .as_ref()
        .filter(|c| c.program() == &package.program)
    {
        Some(checked) => yuz::vm::lower::lower_checked(checked, entry),
        None => yuz::vm::lower::lower(&package.program, entry),
    }
}
fn run(
    package: &Package,
    function: Option<&str>,
    engine: Engine,
    statistics: bool,
) -> Result<(), String> {
    let _realtime = yuz::execution::install_realtime_output();
    let entry = function.unwrap_or("main");
    let mut stats = yuz::execution::Statistics {
        entry: entry.into(),
        ..Default::default()
    };
    if engine != Engine::Reference {
        let lowered = if function.is_none() {
            package
                .bytecode
                .clone()
                .map(Ok)
                .unwrap_or_else(|| lower_package(package, entry))
        } else {
            lower_package(package, entry)
        };
        match lowered {
            Ok(module) => {
                stats.engine = "vm".into();
                stats.lowered_functions = module.functions.len();
                let execution = if engine == Engine::Jit {
                    #[cfg(feature = "llvm-jit")]
                    {
                        let report = yuz::jit::native::execute_report_with_resources(
                            &module,
                            &yuz::vm::execute::Options::default(),
                            &package.resources,
                        )
                        .map_err(|e| package.render(&e))?;
                        stats.engine = "jit".into();
                        stats.native_calls = report.native_calls;
                        stats.compiled_functions = report.compiled_functions;
                        report.execution
                    }
                    #[cfg(not(feature = "llvm-jit"))]
                    {
                        return Err("JIT requires --features llvm-jit".into());
                    }
                } else {
                    #[cfg(feature = "llvm-jit")]
                    {
                        if engine == Engine::Auto {
                            if let Some(path) = yuz::jit::native::auto_library_path() {
                                let report = yuz::jit::native::execute_tiered_with_resources(
                                    &module,
                                    &yuz::vm::execute::Options::default(),
                                    yuz::jit::native::TieringPolicy::default(),
                                    &path,
                                    &package.resources,
                                )
                                .map_err(|e| package.render(&e))?;
                                stats.engine = "tiered".into();
                                stats.native_calls = report.native_calls;
                                stats.vm_calls = Some(report.vm_calls);
                                stats.compiled_functions = report.compiled_functions;
                                stats.compilation_failures = report.compilation_failures;
                                if let Some(error) = report.last_compile_error {
                                    stats.last_compile_error = Some(package.render(&error));
                                    if !statistics {
                                        eprintln!(
                                            "JIT compilation disabled: {}",
                                            package.render(&error)
                                        );
                                    }
                                }
                                report.execution
                            } else {
                                yuz::vm::execute::execute_with_resources(
                                    &module,
                                    &package.resources,
                                )
                                .map_err(|e| package.render(&e))?
                            }
                        } else {
                            yuz::vm::execute::execute_with_resources(&module, &package.resources)
                                .map_err(|e| package.render(&e))?
                        }
                    }
                    #[cfg(not(feature = "llvm-jit"))]
                    {
                        yuz::vm::execute::execute_with_resources(&module, &package.resources)
                            .map_err(|e| package.render(&e))?
                    }
                };
                stats.steps = execution.steps;
                emit_buffered_output(&execution.stdout, &execution.stderr);
                report_statistics(&stats, statistics)?;
                return Ok(());
            }
            Err(yuz::vm::ir::LowerError::Unsupported(error)) if engine == Engine::Auto => {
                stats.reference_fallback = true;
                stats.fallback_reason = Some(error.message);
            }
            Err(error) => {
                return Err(package.render(error.diagnostic()));
            }
        }
    }
    let execution = match function {
        Some(name) => yuz::runtime::execute_function_with_resources(
            &package.program,
            name,
            &package.resources,
        ),
        None => yuz::runtime::execute_with_resources(&package.program, &package.resources),
    }
    .map_err(|e| package.render(&e))?;
    stats.engine = "reference".into();
    stats.steps = execution.steps;
    emit_buffered_output(&execution.stdout, &execution.stderr);
    report_statistics(&stats, statistics)?;
    if let yuz::runtime::Value::Variant {
        enum_name,
        name,
        values,
    } = &execution.value
    {
        if enum_name == "Result" && name == "Err" {
            return Err(format!(
                "{} returned Err({})",
                function.unwrap_or("main"),
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    }
    Ok(())
}
fn report_statistics(stats: &yuz::execution::Statistics, enabled: bool) -> Result<(), String> {
    if enabled {
        eprintln!(
            "{}",
            serde_json::to_string(stats).map_err(|e| e.to_string())?
        );
    }
    Ok(())
}
fn emit_buffered_output(stdout: &str, stderr: &str) {
    if yuz::execution::realtime_output_active() {
        return;
    }
    if !stdout.is_empty() {
        print!("{stdout}");
    }
    if !stderr.is_empty() {
        eprint!("{stderr}");
    }
}
fn load(input: Option<&str>) -> Result<Package, String> {
    if let Some(path) = input {
        if Path::new(path).extension().is_some_and(|e| e == "yuzb") {
            return artifact::read_package(Path::new(path));
        }
    }
    let current = std::env::current_dir().map_err(|e| e.to_string())?;
    let manifest_path = current.join("yuz.toml");
    let manifest = if manifest_path.is_file() {
        toml::from_str::<Manifest>(
            &std::fs::read_to_string(&manifest_path).map_err(|e| e.to_string())?,
        )
        .map_err(|e| format!("yuz.toml: {e}"))?
    } else {
        Manifest::default()
    };
    let entry = input
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("src/main.yuz"));
    let source =
        std::fs::read_to_string(&entry).map_err(|e| format!("{}: {e}", entry.display()))?;
    let source_root = if manifest_path.is_file() {
        current.join("src")
    } else {
        entry
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
            .to_path_buf()
    };
    let package_name = manifest.package.name.as_deref().unwrap_or("app");
    let roots = yuz::project::resolve(
        &current,
        &source_root,
        &entry,
        package_name,
        &manifest.dependencies,
    )?;
    let loaded = yuz::modules::load_project_with_packages(
        &source,
        &entry.display().to_string(),
        package_name,
        roots,
    )?;
    let checked = yuz::check::checked(loaded.program).map_err(|e| loaded.sources.render(&e))?;
    let program = checked.program().clone();
    let root = current.canonicalize().map_err(|e| e.to_string())?;
    let mut resources = BTreeMap::new();
    for (key, path) in manifest.resources {
        if key.is_empty()
            || key.split('/').any(|part| part == ".." || part.is_empty())
            || key.contains('\\')
        {
            return Err(format!("invalid embedded resource name `{key}`"));
        }
        let file = root
            .join(&path)
            .canonicalize()
            .map_err(|e| format!("resource `{key}`: {e}"))?;
        if !file.starts_with(&root) {
            return Err(format!("resource `{key}` must remain inside the project"));
        }
        let bytes = std::fs::read(&file).map_err(|e| e.to_string())?;
        resources.insert(key, bytes);
    }
    let mut package = Package::new(program, entry.display().to_string(), source, resources);
    package.sources = loaded.sources;
    package.checked = Some(checked);
    Ok(package)
}
fn build(args: &[String]) -> Result<(), String> {
    let (mut standalone, mut experimental, mut release, mut input, mut output) =
        (false, false, false, None, None);
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--standalone" => standalone = true,
            "--experimental-interpreter-only" => experimental = true,
            "--release" => release = true,
            "-o" | "--output" => {
                index += 1;
                output = Some(args.get(index).ok_or("missing output path")?.clone());
            }
            a if a.starts_with('-') => return Err(format!("unknown build option `{a}`")),
            a => {
                if input.replace(a.to_string()).is_some() {
                    return Err("only one entry file may be specified".into());
                }
            }
        }
        index += 1;
    }
    if experimental && !standalone {
        return Err("--experimental-interpreter-only requires --standalone".into());
    }
    if standalone && !experimental {
        return Err("standalone runtime is not implemented; use --experimental-interpreter-only for the interpreter package".into());
    }
    if release && cfg!(debug_assertions) {
        return Err("--release requires cargo build --release".into());
    }
    let mut package = load(input.as_deref())?;
    match lower_package(&package, "main") {
        Ok(module) => {
            yuz::vm::verify::verify(&module).map_err(|e| e.message)?;
            package.version = 3;
            package.representation = "register-bytecode".into();
            package.bytecode = Some(module);
        }
        Err(yuz::vm::ir::LowerError::Unsupported(_)) => {}
        Err(e) => return Err(package.render(e.diagnostic())),
    }
    let default = if standalone {
        if cfg!(windows) {
            "dist/app.exe"
        } else {
            "dist/app"
        }
    } else {
        "dist/app.yuzb"
    };
    let path = PathBuf::from(output.as_deref().unwrap_or(default));
    if standalone {
        artifact::write_standalone(&path, &package)?;
        println!("built {}", path.display());
    } else {
        artifact::write_package(&path, &package)?;
        println!("built {}", path.display());
    }
    Ok(())
}
fn help() {
    println!(
        "yuz run [file] [--engine auto|reference|vm|jit] [--stats]\nyuz check [file]\nyuz test [file]\nyuz lsp\nyuz build [file] [-o path]\nyuz build [file] --standalone --experimental-interpreter-only [-o path]"
    );
}
