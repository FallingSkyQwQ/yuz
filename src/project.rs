//! Local path package graph. Dependency cycles are rejected before source loading.
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum Dependency {
    Path(String),
    Detailed(PathDependency),
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PathDependency {
    pub path: String,
}
impl Dependency {
    fn path(&self) -> &str {
        match self {
            Self::Path(path) => path,
            Self::Detailed(d) => &d.path,
        }
    }
}
#[derive(Debug, Clone)]
pub struct PackageRoot {
    pub source_root: PathBuf,
    pub entry: PathBuf,
    pub dependencies: BTreeSet<String>,
}
#[derive(Default, Deserialize)]
struct Manifest {
    #[serde(default)]
    package: Package,
    #[serde(default)]
    dependencies: BTreeMap<String, Dependency>,
}
#[derive(Default, Deserialize)]
struct Package {
    name: Option<String>,
}

pub fn resolve(
    project_root: &Path,
    source_root: &Path,
    entry: &Path,
    name: &str,
    dependencies: &BTreeMap<String, Dependency>,
) -> Result<BTreeMap<String, PackageRoot>, String> {
    let mut graph = Graph {
        roots: BTreeMap::new(),
        directories: BTreeMap::new(),
        active: vec![],
    };
    graph.visit(name, project_root, source_root, entry, dependencies)?;
    Ok(graph.roots)
}
struct Graph {
    roots: BTreeMap<String, PackageRoot>,
    directories: BTreeMap<String, PathBuf>,
    active: Vec<String>,
}
impl Graph {
    fn visit(
        &mut self,
        name: &str,
        directory: &Path,
        source_root: &Path,
        entry: &Path,
        dependencies: &BTreeMap<String, Dependency>,
    ) -> Result<(), String> {
        let mut chars = name.chars();
        if name == "std"
            || !chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
            || !chars.all(|c| c == '_' || c.is_alphanumeric())
        {
            return Err(format!("invalid or reserved package name {name:?}"));
        }
        if self.active.iter().any(|n| n == name) {
            let mut cycle = self.active.clone();
            cycle.push(name.into());
            return Err(format!("package dependency cycle: {}", cycle.join(" -> ")));
        }
        let directory = directory
            .canonicalize()
            .map_err(|e| format!("package {name}: {e}"))?;
        if let Some(previous) = self.directories.get(name) {
            if previous != &directory {
                return Err(format!(
                    "package name `{name}` identifies multiple directories"
                ));
            }
            return Ok(());
        }
        if self.roots.len() >= 256 || self.active.len() >= 32 {
            return Err("package graph limit exceeded".into());
        }
        let source_root = source_root
            .canonicalize()
            .map_err(|e| format!("package {name} source root: {e}"))?;
        if !source_root.is_dir() {
            return Err(format!("package {name} source root is not a directory"));
        }
        self.directories.insert(name.into(), directory.clone());
        self.roots.insert(
            name.into(),
            PackageRoot {
                source_root,
                entry: entry.into(),
                dependencies: dependencies.keys().cloned().collect(),
            },
        );
        self.active.push(name.into());
        for (alias, dependency) in dependencies {
            if dependency.path().is_empty() {
                return Err(format!("dependency `{alias}` has an empty path"));
            }
            let dependency_directory = directory
                .join(dependency.path())
                .canonicalize()
                .map_err(|e| format!("dependency `{alias}`: {e}"))?;
            let manifest_path = dependency_directory.join("yuz.toml");
            let text = std::fs::read_to_string(&manifest_path)
                .map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            let manifest: Manifest =
                toml::from_str(&text).map_err(|e| format!("{}: {e}", manifest_path.display()))?;
            let declared = manifest.package.name.as_deref().unwrap_or(alias);
            if declared != alias {
                return Err(format!(
                    "dependency key `{alias}` must match declared package `{declared}`"
                ));
            }
            self.visit(
                alias,
                &dependency_directory,
                &dependency_directory.join("src"),
                &dependency_directory.join("src/index.yuz"),
                &manifest.dependencies,
            )?;
        }
        self.active.pop();
        Ok(())
    }
}
