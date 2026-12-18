use std::{
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};
use yuz::artifact::{self, Package};
static NEXT: AtomicUsize = AtomicUsize::new(0);
fn file() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/artifact-tests")
        .join(format!(
            "{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join("app.yuzb")
}
fn package() -> Package {
    let source = "func main(){}";
    Package::new(
        yuz::compile(source).unwrap(),
        "main.yuz".into(),
        source.into(),
        Default::default(),
    )
}
#[test]
fn package_round_trip_and_payload_corruption_are_checked() {
    let path = file();
    artifact::write_package(&path, &package()).unwrap();
    let restored = artifact::read_package(&path).unwrap();
    assert_eq!(restored.program, package().program);
    let mut bytes = std::fs::read(&path).unwrap();
    bytes[0] ^= 1;
    std::fs::write(&path, &bytes).unwrap();
    assert!(
        artifact::read_package(&path)
            .unwrap_err()
            .contains("checksum")
    );
}
#[test]
fn footer_lengths_and_non_packages_are_rejected_without_allocating_payloads() {
    let path = file();
    artifact::write_package(&path, &package()).unwrap();
    let original = std::fs::read(&path).unwrap();
    for length in [u64::MAX, 64 * 1024 * 1024 + 1, original.len() as u64] {
        let mut bytes = original.clone();
        let at = bytes.len() - 32;
        bytes[at..at + 8].copy_from_slice(&length.to_le_bytes());
        std::fs::write(&path, bytes).unwrap();
        assert!(
            artifact::read_package(&path)
                .unwrap_err()
                .contains("payload length")
        );
    }
    for bytes in [
        vec![],
        b"not a package".to_vec(),
        original[..original.len() - 1].to_vec(),
    ] {
        std::fs::write(&path, bytes).unwrap();
        assert!(
            artifact::read_package(&path)
                .unwrap_err()
                .contains("not a Yuz package")
        );
    }
}
#[test]
fn invalid_format_and_program_never_replace_previous_outputs() {
    let path = file();
    std::fs::write(&path, "previous").unwrap();
    let mut invalid = package();
    invalid.version = 999;
    assert!(
        artifact::write_package(&path, &invalid)
            .unwrap_err()
            .contains("rebuild")
    );
    assert_eq!(std::fs::read(&path).unwrap(), b"previous");
    invalid = package();
    invalid.program = yuz::parser::parse("func main(){const x=1;x=2;}").unwrap();
    assert!(artifact::write_package(&path, &invalid).is_err());
    assert_eq!(std::fs::read(&path).unwrap(), b"previous");
    assert_eq!(
        std::fs::read_dir(path.parent().unwrap()).unwrap().count(),
        1
    );
}

#[test]
fn forged_source_identities_and_non_utf8_boundaries_are_rejected() {
    let mut package = package();
    let yuz::ast::Item::Function(function) = &mut package.program.items[0] else {
        panic!();
    };
    function.span.source = 99;
    assert!(package.validate().unwrap_err().contains("source identity"));
    let mut package = self::package();
    package.source = "猫".into();
    let yuz::ast::Item::Function(function) = &mut package.program.items[0] else {
        panic!();
    };
    function.span = yuz::ast::Span::new(1, 2);
    assert!(package.validate().unwrap_err().contains("source span"));
}
