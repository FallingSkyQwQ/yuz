use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};
const COMPONENTS: &[&str] = &[
    "core",
    "orcjit",
    "x86codegen",
    "x86asmparser",
    "x86desc",
    "x86info",
    "passes",
    "irreader",
    "analysis",
    "support",
];
fn query(config: &Path, args: &[&str]) -> String {
    let output = Command::new(config)
        .args(args)
        .output()
        .unwrap_or_else(|e| panic!("{}: {e}", config.display()));
    assert!(
        output.status.success(),
        "llvm-config failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("llvm-config output is not UTF-8")
        .trim()
        .into()
}
fn main() {
    println!("cargo:rerun-if-env-changed=YUZ_LLVM_PREFIX");
    println!("cargo:rerun-if-changed=src/jit/native.rs");
    if env::var_os("CARGO_FEATURE_LLVM_STATIC").is_none() {
        return;
    }
    let target = env::var("TARGET").unwrap();
    assert!(
        target.contains("windows") || target.contains("linux-gnu"),
        "llvm-static supports Windows MSVC and GNU/Linux x64 SDKs"
    );
    assert!(
        target.starts_with("x86_64-"),
        "llvm-static currently targets x64 only"
    );
    assert!(
        !target.contains("windows") || target.ends_with("msvc"),
        "Windows llvm-static requires the MSVC ABI"
    );
    let root = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let prefix = env::var_os("YUZ_LLVM_PREFIX")
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".local/llvm/build"));
    let config = prefix.join("bin").join(if target.contains("windows") {
        "llvm-config.exe"
    } else {
        "llvm-config"
    });
    assert!(
        config.is_file(),
        "llvm-static requires an LLVM 23.1.8 SDK; set YUZ_LLVM_PREFIX to its build/install prefix"
    );
    assert_eq!(
        query(&config, &["--version"]),
        "23.1.8",
        "LLVM SDK version does not match the pinned C ABI"
    );
    let host = query(&config, &["--host-target"]);
    assert!(
        host.starts_with("x86_64-"),
        "LLVM SDK must contain the x64 target"
    );
    assert_eq!(
        host.contains("windows"),
        target.contains("windows"),
        "LLVM SDK platform does not match Rust target"
    );
    assert_eq!(
        host.contains("linux"),
        target.contains("linux"),
        "LLVM SDK platform does not match Rust target"
    );
    let libdir = query(&config, &["--libdir"]);
    println!("cargo:rustc-link-search=native={libdir}");
    let mut args = vec!["--link-static", "--libnames"];
    args.extend_from_slice(COMPONENTS);
    for file in query(&config, &args).split_whitespace() {
        let name = Path::new(file).file_name().unwrap().to_str().unwrap();
        let name = name
            .strip_prefix("lib")
            .unwrap_or(name)
            .strip_suffix(".lib")
            .or_else(|| name.strip_prefix("lib").unwrap_or(name).strip_suffix(".a"))
            .expect("unexpected LLVM archive name");
        println!("cargo:rustc-link-lib=static={name}");
    }
    if target.contains("windows") {
        // Build-tree SDKs can use Microsoft's optional DIA GUID archive.
        // llvm-config does not list this external CMake dependency.
        if let Ok(cache) = fs::read_to_string(prefix.join("CMakeCache.txt")) {
            if let Some(path) = cache
                .lines()
                .find_map(|line| line.strip_prefix("DIASDK_LIBRARIES:FILEPATH="))
            {
                let path = Path::new(path);
                if path.is_file() {
                    println!(
                        "cargo:rustc-link-search=native={}",
                        path.parent().unwrap().display()
                    );
                    println!("cargo:rustc-link-lib=static=diaguids");
                }
            }
        }
    } else {
        // The target's C++ runtime is a system dependency, not an LLVM SDK DLL.
        println!("cargo:rustc-link-lib=dylib=stdc++");
    }
    let mut args = vec!["--link-static", "--system-libs"];
    args.extend_from_slice(COMPONENTS);
    for flag in query(&config, &args).split_whitespace() {
        if let Some(name) = flag.strip_prefix("-l") {
            println!("cargo:rustc-link-lib={name}");
        } else if let Some(name) = flag.strip_suffix(".lib") {
            println!("cargo:rustc-link-lib={name}");
        } else {
            println!("cargo:rustc-link-arg={flag}");
        }
    }
    let source = fs::read_to_string(root.join("src/jit/native.rs")).unwrap();
    let table = source
        .split("api! {")
        .nth(1)
        .unwrap()
        .split("\n}")
        .next()
        .unwrap();
    let mut generated = String::from("unsafe extern \"C\" {\n");
    let mut fields = Vec::new();
    for line in table.lines().map(str::trim).filter(|line| !line.is_empty()) {
        let (field, rest) = line.split_once(':').expect("invalid LLVM API field");
        let (signature, symbol) = rest.split_once("=b\"").expect("invalid LLVM API symbol");
        let symbol = symbol.split("\\0\"").next().unwrap();
        let signature = signature
            .strip_prefix("unsafe extern \"C\" fn(")
            .expect("invalid LLVM API signature");
        let (arguments, return_type) = signature.split_once(')').unwrap();
        let arguments = arguments
            .split(',')
            .filter(|arg| !arg.is_empty())
            .enumerate()
            .map(|(i, t)| format!("a{i}:{t}"))
            .collect::<Vec<_>>()
            .join(",");
        generated.push_str(&format!(
            "#[link_name=\"{symbol}\"] fn linked_{field}({arguments}){return_type};\n"
        ));
        fields.push(format!("{field}:linked_{field}"));
    }
    assert_eq!(
        fields.len(),
        29,
        "LLVM binding table changed; review the static SDK ABI"
    );
    generated.push_str(&format!(
        "}}\nfn linked_api()->Api{{Api{{{},_library:None}}}}\n",
        fields.join(",")
    ));
    fs::write(
        PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("llvm-static.rs"),
        generated,
    )
    .unwrap();
}
