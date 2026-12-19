//! Filesystem helpers shared by execution bridges. Removal is never recursive.
use super::{HostFailure, io};
use std::{fs, path::Path};

pub(crate) fn read_bytes(path: &str) -> Result<Vec<u8>, HostFailure> {
    let mut file = fs::File::open(path).map_err(HostFailure::io)?;
    io::read_all(&mut file)
}
pub(crate) fn read_text(path: &str) -> Result<String, HostFailure> {
    let bytes = read_bytes(path)?;
    String::from_utf8(bytes)
        .map_err(|_| HostFailure::Business("stream did not contain valid UTF-8".into()))
}

pub(crate) fn write_bytes(path: &str, bytes: &[u8]) -> Result<(), HostFailure> {
    // Like ordinary filesystem write, success truncates existing contents. A
    // failed write may leave partial contents; this API is not an atomic replace.
    let mut file = fs::File::create(path).map_err(HostFailure::io)?;
    io::write_all(&mut file, bytes)
}
pub(crate) fn write_text(path: &str, text: &str) -> Result<(), HostFailure> {
    write_bytes(path, text.as_bytes())
}
pub(crate) fn create_dir(path: &str) -> Result<(), HostFailure> {
    fs::create_dir(path).map_err(HostFailure::io)
}
pub(crate) fn create_dir_all(path: &str) -> Result<(), HostFailure> {
    fs::create_dir_all(path).map_err(HostFailure::io)
}
pub(crate) fn remove_file(path: &str) -> Result<(), HostFailure> {
    fs::remove_file(path).map_err(HostFailure::io)
}
pub(crate) fn remove_dir(path: &str) -> Result<(), HostFailure> {
    fs::remove_dir(path).map_err(HostFailure::io)
}
pub(crate) fn read_dir(path: &str) -> Result<Vec<String>, HostFailure> {
    let mut names = Vec::new();
    for entry in fs::read_dir(Path::new(path)).map_err(HostFailure::io)? {
        let entry = entry.map_err(HostFailure::io)?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|_| HostFailure::Business("directory entry name is not valid UTF-8".into()))?;
        names.try_reserve(1).map_err(HostFailure::allocation)?;
        names.push(name);
    }
    names.sort_unstable();
    Ok(names)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        path::PathBuf,
        sync::atomic::{AtomicUsize, Ordering},
    };
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    fn directory() -> PathBuf {
        let parent = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/stdlib-host-fs");
        fs::create_dir_all(&parent).unwrap();
        let root = parent.join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&root).unwrap();
        root
    }
    fn path(path: &Path) -> &str {
        path.to_str().unwrap()
    }
    #[test]
    fn writes_truncate_and_binary_reads_preserve_all_byte_values() {
        let root = directory();
        let file = root.join("猫.txt");
        write_text(path(&file), "猫😀\0").unwrap();
        assert_eq!(read_bytes(path(&file)).unwrap(), "猫😀\0".as_bytes());
        write_text(path(&file), "").unwrap();
        assert!(read_bytes(path(&file)).unwrap().is_empty());
        write_bytes(path(&file), &[0, 128, 255]).unwrap();
        assert_eq!(read_bytes(path(&file)).unwrap(), vec![0, 128, 255]);
        remove_file(path(&file)).unwrap();
        assert!(matches!(
            read_bytes(path(&file)),
            Err(HostFailure::Business(_))
        ));
        remove_dir(path(&root)).unwrap();
    }
    #[test]
    fn directory_listing_is_sorted_nonrecursive_and_removal_is_empty_only() {
        let root = directory();
        let a = root.join("a.txt");
        let z = root.join("z.txt");
        let nested = root.join("nested");
        write_text(path(&z), "z").unwrap();
        write_text(path(&a), "a").unwrap();
        create_dir(path(&nested)).unwrap();
        let child = nested.join("child");
        create_dir_all(path(&child)).unwrap();
        assert_eq!(
            read_dir(path(&root)).unwrap(),
            vec!["a.txt", "nested", "z.txt"]
        );
        assert!(matches!(
            remove_dir(path(&nested)),
            Err(HostFailure::Business(_))
        ));
        remove_dir(path(&child)).unwrap();
        remove_dir(path(&nested)).unwrap();
        remove_file(path(&a)).unwrap();
        remove_file(path(&z)).unwrap();
        remove_dir(path(&root)).unwrap();
    }
}
