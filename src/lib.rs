pub mod artifact;
pub mod ast;
pub mod check;
pub mod hir;
pub mod lexer;
pub mod lsp;
pub mod modules;
pub mod parser;
pub mod runtime;

pub fn compile_checked(source: &str) -> Result<hir::CheckedProgram, ast::Diagnostic> {
    let program = parser::parse(source)?;
    stdlib::validate_imports(&program)?;
    check::checked(program)
}
pub fn compile(source: &str) -> Result<ast::Program, ast::Diagnostic> {
    compile_checked(source).map(hir::CheckedProgram::into_program)
}

pub mod vm;

pub mod jit;

pub mod sources;

pub mod stdlib;

pub mod project;

pub mod execution;
pub mod output;
