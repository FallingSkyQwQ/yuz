//! The standard module export table, shared by source and project loading.
use crate::ast::{Diagnostic, Item, Program, Span};

pub fn validate_import(path: &[String], span: Span) -> Result<(), Diagnostic> {
    if path.first().map(String::as_str) != Some("std") {
        return Ok(());
    }
    let rest: Vec<_> = path.iter().skip(1).map(String::as_str).collect();
    let valid = match rest.as_slice() {
        ["io" | "math" | "fs" | "resource"] => true,
        ["io", "print" | "println"] => true,
        ["math", "abs" | "sqrt"] => true,
        ["fs" | "resource", "readText"] => true,
        ["Error" | "assert" | "assert_eq" | "panic" | "weak"] => true,
        _ => false,
    };
    if valid {
        Ok(())
    } else {
        Err(Diagnostic::new(
            format!("unknown standard module or export `{}`", path.join(".")),
            span,
        ))
    }
}
pub(crate) fn validate_imports(program: &Program) -> Result<(), Diagnostic> {
    for item in &program.items {
        if let Item::Use(import) = item {
            validate_import(&import.path, import.span)?;
        }
    }
    Ok(())
}
