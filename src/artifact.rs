use crate::ast::{Diagnostic, Program, Span};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const MAGIC: &[u8; 16] = b"YUZ_PACKAGE_V001";
const FOOTER: u64 = 32;
const MAX_PAYLOAD: u64 = 64 * 1024 * 1024;
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Package {
    pub version: u32,
    pub representation: String,
    pub program: Program,
    #[serde(skip)]
    pub checked: Option<crate::hir::CheckedProgram>,
    #[serde(default)]
    pub bytecode: Option<crate::vm::ir::Module>,
    pub source_name: String,
    pub source: String,
    #[serde(default)]
    pub sources: crate::sources::SourceMap,
    pub resources: BTreeMap<String, Vec<u8>>,
}
impl Package {
    pub fn new(
        program: Program,
        source_name: String,
        source: String,
        resources: BTreeMap<String, Vec<u8>>,
    ) -> Self {
        Self {
            version: 3,
            representation: "source-ir".into(),
            program,
            checked: None,
            bytecode: None,
            source_name,
            source,
            sources: crate::sources::SourceMap::default(),
            resources,
        }
    }
    pub fn render(&self, diagnostic: &Diagnostic) -> String {
        if self.sources.is_empty() {
            diagnostic.render(&self.source_name, &self.source)
        } else {
            self.sources.render(diagnostic)
        }
    }
    pub fn validate(&self) -> Result<(), String> {
        self.sources.validate_program(&self.program, &self.source)?;
        if let Some(module) = &self.bytecode {
            for function in &module.functions {
                self.sources.validate_span(function.span, &self.source)?;
                for instruction in &function.code {
                    self.sources.validate_span(instruction.span, &self.source)?;
                }
            }
        }
        match (&self.bytecode, self.version, self.representation.as_str()) {
            (None, 3, "source-ir") => {}
            (Some(module), 3, "register-bytecode") => {
                crate::vm::verify::verify(module).map_err(|e| e.message)?
            }
            _ => return Err("package format changed; rebuild from source".into()),
        }
        crate::check::check(&self.program).map_err(|e| self.render(&e))?;
        Ok(())
    }
}
fn checksum(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf29ce484222325, |h, b| {
        (h ^ u64::from(*b)).wrapping_mul(0x100000001b3)
    })
}
fn encode(package: &Package) -> Result<Vec<u8>, String> {
    package.validate()?;
    let bytes = serde_json::to_vec(package).map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_PAYLOAD {
        return Err("package exceeds 64 MiB reference-format limit".into());
    }
    Ok(bytes)
}
fn footer(file: &mut File, payload: &[u8]) -> Result<(), String> {
    file.write_all(payload).map_err(|e| e.to_string())?;
    file.write_all(&(payload.len() as u64).to_le_bytes())
        .map_err(|e| e.to_string())?;
    file.write_all(&checksum(payload).to_le_bytes())
        .map_err(|e| e.to_string())?;
    file.write_all(MAGIC).map_err(|e| e.to_string())?;
    Ok(())
}
static NEXT_OUTPUT: AtomicU64 = AtomicU64::new(0);
struct PendingOutput {
    path: PathBuf,
    file: File,
}
impl PendingOutput {
    fn new(output: &Path) -> Result<Self, String> {
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
        let path = parent.join(format!(
            ".yuz-{}-{}.pending",
            std::process::id(),
            NEXT_OUTPUT.fetch_add(1, Ordering::Relaxed)
        ));
        let file = File::options()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|e| e.to_string())?;
        Ok(Self { path, file })
    }
    fn commit(self, output: &Path) -> Result<(), String> {
        self.file.sync_all().map_err(|e| e.to_string())?;
        fs::rename(&self.path, output).map_err(|e| e.to_string())?;
        Ok(())
    }
}
impl Drop for PendingOutput {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}
fn protect_source(output: &Path, package: &Package) -> Result<(), String> {
    let absolute = std::path::absolute(output).map_err(|e| e.to_string())?;
    let canonical = output.canonicalize().ok();
    for source_name in std::iter::once(package.source_name.as_str())
        .chain(package.sources.files().map(|file| file.name.as_str()))
    {
        if let Ok(source) = Path::new(source_name).canonicalize() {
            if canonical.as_ref() == Some(&source) || absolute == source {
                return Err(format!(
                    "build output cannot overwrite source {source_name}"
                ));
            }
        }
    }
    Ok(())
}
pub fn write_package(path: &Path, package: &Package) -> Result<(), String> {
    protect_source(path, package)?;
    let bytes = encode(package)?;
    let mut pending = PendingOutput::new(path)?;
    footer(&mut pending.file, &bytes)?;
    pending.commit(path)
}
pub fn read_package(path: &Path) -> Result<Package, String> {
    read_embedded(path)?.ok_or_else(|| "not a Yuz package".into())
}
pub fn read_embedded(path: &Path) -> Result<Option<Package>, String> {
    let mut file = File::open(path).map_err(|e| e.to_string())?;
    let size = file.metadata().map_err(|e| e.to_string())?.len();
    if size < FOOTER {
        return Ok(None);
    }
    file.seek(SeekFrom::End(-(FOOTER as i64)))
        .map_err(|e| e.to_string())?;
    let mut tail = [0u8; 32];
    file.read_exact(&mut tail).map_err(|e| e.to_string())?;
    if &tail[16..] != MAGIC {
        return Ok(None);
    }
    let length = u64::from_le_bytes(tail[0..8].try_into().unwrap());
    let hash = u64::from_le_bytes(tail[8..16].try_into().unwrap());
    if length > MAX_PAYLOAD || length > size - FOOTER {
        return Err("invalid or oversized package payload length".into());
    }
    file.seek(SeekFrom::Start(size - FOOTER - length))
        .map_err(|e| e.to_string())?;
    let mut payload = vec![0; length as usize];
    file.read_exact(&mut payload).map_err(|e| e.to_string())?;
    if checksum(&payload) != hash {
        return Err("package checksum mismatch".into());
    }
    let package: Package =
        serde_json::from_slice(&payload).map_err(|e| format!("invalid package: {e}"))?;
    drop(payload);
    package.validate()?;
    Ok(Some(package))
}
pub fn write_standalone(output: &Path, package: &Package) -> Result<(), String> {
    let host = std::env::current_exe().map_err(|e| e.to_string())?;
    let absolute = std::path::absolute(output).map_err(|e| e.to_string())?;
    if absolute == host || output.canonicalize().ok().as_ref() == Some(&host) {
        return Err("cannot overwrite the running Yuz executable".into());
    }
    // Never embed an already bundled application as another launcher.
    if read_embedded(&host)?.is_some() {
        return Err("standalone packages cannot act as build tools".into());
    }
    protect_source(output, package)?;
    let payload = encode(package)?;
    let mut pending = PendingOutput::new(output)?;
    let mut input = File::open(&host).map_err(|e| e.to_string())?;
    std::io::copy(&mut input, &mut pending.file).map_err(|e| e.to_string())?;
    footer(&mut pending.file, &payload)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        pending
            .file
            .set_permissions(fs::Permissions::from_mode(0o755))
            .map_err(|e| e.to_string())?;
    }
    pending.commit(output)
}

pub fn artifact_diagnostic(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(message, Span::default())
}
