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
fn execution_args(args: &[String]) -> Result<(Option<&str>, Engine), String> {
    let mut input = None;
    let mut engine = Engine::Auto;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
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
    Ok((input, engine))
}
fn main() {
    if let Err(message) = entry() {
        eprintln!("{message}");
        std::process::exit(1);
    }
}
fn entry() -> Result<(), String> {
    let executable = std::env::current_exe().map_err(|e| e.to_string())?;
    if let Some(package) = artifact::read_embedded(&executable)? {
        return run(&package, None, Engine::Auto);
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
            let (input, engine) = execution_args(&args[1..])?;
            let package = load(input)?;
            match command {
                "run" => run(&package, None, engine),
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
                        match run(&package, Some(name), engine) {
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

        "fmt" => Err("fmt is not available".into()),
        _ => Err(format!("unknown command `{command}`; use yuz --help")),
    }
}
fn run(package: &Package, function: Option<&str>, engine: Engine) -> Result<(), String> {
    let entry = function.unwrap_or("main");
    if engine != Engine::Reference {
        let lowered = if function.is_none() {
            package
                .bytecode
                .clone()
                .map(Ok)
                .unwrap_or_else(|| yuz::vm::lower::lower(&package.program, entry))
        } else {
            yuz::vm::lower::lower(&package.program, entry)
        };
        match lowered {
            Ok(module) => {
                let execution = if engine == Engine::Jit {
                    #[cfg(feature = "llvm-jit")]
                    {
                        yuz::jit::native::execute(&module)
                            .map_err(|e| e.render(&package.source_name, &package.source))?
                    }
                    #[cfg(not(feature = "llvm-jit"))]
                    {
                        return Err("JIT requires --features llvm-jit".into());
                    }
                } else {
                    #[cfg(feature = "llvm-jit")]
                    {
                        if engine == Engine::Auto {
                            if let Some(path) = std::env::var_os("YUZ_LLVM_LIBRARY") {
                                yuz::jit::native::execute_tiered(
                                    &module,
                                    &yuz::vm::execute::Options::default(),
                                    yuz::jit::native::TieringPolicy::default(),
                                    &PathBuf::from(path),
                                )
                                .map_err(|e| e.render(&package.source_name, &package.source))?
                                .execution
                            } else {
                                yuz::vm::execute::execute(&module)
                                    .map_err(|e| e.render(&package.source_name, &package.source))?
                            }
                        } else {
                            yuz::vm::execute::execute(&module)
                                .map_err(|e| e.render(&package.source_name, &package.source))?
                        }
                    }
                    #[cfg(not(feature = "llvm-jit"))]
                    {
                        yuz::vm::execute::execute(&module)
                            .map_err(|e| e.render(&package.source_name, &package.source))?
                    }
                };
                print!("{}", execution.stdout);
                return Ok(());
            }
            Err(yuz::vm::ir::LowerError::Unsupported(_)) if engine == Engine::Auto => {}
            Err(error) => {
                return Err(error
                    .diagnostic()
                    .render(&package.source_name, &package.source));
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
    .map_err(|e| e.render(&package.source_name, &package.source))?;
    print!("{}", execution.stdout);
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
    let program = yuz::modules::load(
        &source,
        &entry.display().to_string(),
        &source_root,
        package_name,
    )?;
    yuz::check::check(&program).map_err(|e| e.render(&entry.display().to_string(), &source))?;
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
    Ok(Package::new(
        program,
        entry.display().to_string(),
        source,
        resources,
    ))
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
    match yuz::vm::lower::lower(&package.program, "main") {
        Ok(module) => {
            yuz::vm::verify::verify(&module).map_err(|e| e.message)?;
            package.version = 3;
            package.representation = "register-bytecode".into();
            package.bytecode = Some(module);
        }
        Err(yuz::vm::ir::LowerError::Unsupported(_)) => {}
        Err(e) => return Err(e.diagnostic().render(&package.source_name, &package.source)),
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
        "yuz run [file] [--engine auto|reference|vm|jit]\nyuz check [file]\nyuz test [file]\nyuz build [file] [-o path]\nyuz build [file] --standalone --experimental-interpreter-only [-o path]"
    );
}
