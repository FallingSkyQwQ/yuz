pub mod artifact;
pub mod ast;
pub mod check;
pub mod lexer;
pub mod modules;
pub mod parser;
pub mod runtime;

pub fn compile(source: &str) -> Result<ast::Program, ast::Diagnostic> {
    let program = parser::parse(source)?;
    check::check(&program)?;
    Ok(program)
}

pub mod vm;

pub mod jit;

pub mod sources;
