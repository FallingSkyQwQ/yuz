//! Standard exports and builtin signatures shared by all execution paths.
mod contract;
pub(crate) mod host;
mod records;
pub(crate) mod scalar;
use crate::ast::{Diagnostic, Item, Program, Span};
use crate::vm::ir::ValueType;
pub use contract::{
    CallContract, CallEffect, CallShapeError, ParameterConstraint, ResultConstraint, SPECIAL_CALLS,
    StandardCall, WeakTargetKind,
};
pub use host::call::{HOST_CALLS, HostCall, NUMERIC_ALIASES};
pub use host::process::ProcessOutput;
pub use records::{
    PROCESS_OUTPUT_RECORD, RECORDS, RecordContract, RecordFieldContract, record_contract,
};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum StringResult {
    Bool,
    Int,
    String,
    List,
    CharList,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Signature {
    Print,
    Assert,
    Same,
    NumericSame(usize),
    NumericFloat(usize),
    NumericBool,
    Strings(usize, StringResult),
    Join,
}
impl Signature {
    pub(crate) fn arity(self) -> usize {
        match self {
            Self::Same | Self::Join => 2,
            Self::NumericSame(n) | Self::NumericFloat(n) | Self::Strings(n, _) => n,
            _ => 1,
        }
    }
}
macro_rules! builtins {
    ($($variant:ident => ($path:literal, $signature:expr)),* $(,)?) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
        pub enum Builtin { $($variant),* }
        impl Builtin {
            pub fn from_name(name: &str) -> Option<Self> {
                match name.strip_prefix("std::").unwrap_or(name) {
                    $($path => Some(Self::$variant),)*
                    _ => None,
                }
            }
            pub fn name(self) -> &'static str {
                match self { $(Self::$variant => $path,)* }
            }
            pub(crate) fn signature(self) -> Signature {
                match self { $(Self::$variant => $signature,)* }
            }
        }
        pub const BUILTINS: &[Builtin] = &[$(Builtin::$variant),*];
    }
}
use Signature::*;
use StringResult::{
    Bool as StringBool, CharList as StringCharList, Int as StringInt, List as StringList,
    String as Text,
};
builtins! {
    Print => ("io::print", Print),
    Println => ("io::println", Print),
    Assert => ("assert", Assert),
    AssertEq => ("assert_eq", Same),
    Sqrt => ("math::sqrt", NumericFloat(1)),
    Abs => ("math::abs", NumericSame(1)),
    Floor => ("math::floor", NumericFloat(1)),
    Ceil => ("math::ceil", NumericFloat(1)),
    Round => ("math::round", NumericFloat(1)),
    Pow => ("math::pow", NumericFloat(2)),
    Sin => ("math::sin", NumericFloat(1)),
    Cos => ("math::cos", NumericFloat(1)),
    Tan => ("math::tan", NumericFloat(1)),
    Asin => ("math::asin", NumericFloat(1)),
    Acos => ("math::acos", NumericFloat(1)),
    Atan => ("math::atan", NumericFloat(1)),
    Atan2 => ("math::atan2", NumericFloat(2)),
    Exp => ("math::exp", NumericFloat(1)),
    Log => ("math::log", NumericFloat(1)),
    Log10 => ("math::log10", NumericFloat(1)),
    Log2 => ("math::log2", NumericFloat(1)),
    Sinh => ("math::sinh", NumericFloat(1)),
    Cosh => ("math::cosh", NumericFloat(1)),
    Tanh => ("math::tanh", NumericFloat(1)),
    Trunc => ("math::trunc", NumericFloat(1)),
    IsFinite => ("math::isFinite", NumericBool),
    IsNaN => ("math::isNaN", NumericBool),
    Min => ("math::min", NumericSame(2)),
    Max => ("math::max", NumericSame(2)),
    Contains => ("string::contains", Strings(2, StringBool)),
    StartsWith => ("string::startsWith", Strings(2, StringBool)),
    EndsWith => ("string::endsWith", Strings(2, StringBool)),
    IndexOf => ("string::indexOf", Strings(2, StringInt)),
    LastIndexOf => ("string::lastIndexOf", Strings(2, StringInt)),
    Trim => ("string::trim", Strings(1, Text)),
    TrimStart => ("string::trimStart", Strings(1, Text)),
    TrimEnd => ("string::trimEnd", Strings(1, Text)),
    ToLower => ("string::toLower", Strings(1, Text)),
    ToUpper => ("string::toUpper", Strings(1, Text)),
    Replace => ("string::replace", Strings(3, Text)),
    Split => ("string::split", Strings(2, StringList)),
    Chars => ("string::chars", Strings(1, StringCharList)),
    Join => ("string::join", Join),
}

impl Builtin {
    /// Exact VM signature checking, also used by lowering. No numeric widening
    /// is permitted for min/max, including floating point or unsigned values.
    pub(crate) fn result_type(self, args: &[ValueType]) -> Result<ValueType, &'static str> {
        use ValueType as T;
        let sig = self.signature();
        if args.len() != sig.arity() {
            return Err(match sig.arity() {
                1 => "builtin requires exactly one argument",
                2 => "builtin requires exactly two arguments",
                3 => "builtin requires exactly three arguments",
                _ => "wrong number of builtin arguments",
            });
        }
        let first = &args[0];
        let result = match sig {
            Print => T::Unit,
            Assert if *first == T::Bool => T::Unit,
            Assert => return Err("assert requires bool"),
            Same if *first == args[1] => T::Unit,
            Same => return Err("builtin operand type mismatch"),
            NumericSame(_) => {
                if !first.is_numeric() {
                    return Err("math builtin requires numeric input");
                }
                if args.iter().any(|t| t != first) {
                    return Err("math operands must have exactly the same numeric type");
                }
                first.clone()
            }
            NumericFloat(_) | NumericBool => {
                if args.iter().any(|t| !t.is_numeric()) {
                    return Err("math builtin requires numeric input");
                }
                if sig == NumericBool {
                    T::Bool
                } else {
                    T::float()
                }
            }
            Strings(_, result) => {
                if args.iter().any(|t| *t != T::String) {
                    return Err("string builtin requires string arguments");
                }
                match result {
                    StringBool => T::Bool,
                    StringInt => T::int(),
                    Text => T::String,
                    StringList => T::List {
                        element: Box::new(T::String),
                    },
                    StringCharList => T::List {
                        element: Box::new(T::Char),
                    },
                }
            }
            Join => {
                if *first
                    != (T::Slice {
                        element: Box::new(T::String),
                    })
                    || args[1] != T::String
                {
                    return Err("join requires View[string] and a string separator");
                }
                T::String
            }
        };
        Ok(result)
    }
    pub(crate) fn argument_hint(
        self,
        index: usize,
        first: Option<&ValueType>,
    ) -> Option<ValueType> {
        match self.signature() {
            Assert => Some(ValueType::Bool),
            Same | NumericSame(_) if index > 0 => first.cloned(),
            Strings(_, _) => Some(ValueType::String),
            Join if index == 0 => Some(ValueType::Slice {
                element: Box::new(ValueType::String),
            }),
            Join => Some(ValueType::String),
            _ => None,
        }
    }
}

pub const MODULES: &[&str] = &[
    "io",
    "math",
    "string",
    "fs",
    "resource",
    "num",
    "env",
    "time",
    "collection",
    "process",
];
pub(crate) fn is_standard_callable(name: &str) -> bool {
    StandardCall::from_name(name).is_some()
}
pub(crate) fn is_namespace(name: &str) -> bool {
    name == "std" || MODULES.contains(&name.strip_prefix("std::").unwrap_or(name))
}

pub fn validate_import(path: &[String], span: Span) -> Result<(), Diagnostic> {
    if path.first().map(String::as_str) != Some("std") {
        return Ok(());
    }
    let rest = path[1..].join("::");
    if MODULES.contains(&rest.as_str())
        || is_standard_callable(&rest)
        || record_contract(&rest).is_some()
    {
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

/// Contextual numeric literals for preserving math calls. Only literal syntax
/// is rewritten; typed variables and calls must still match exactly. Integer
/// magnitudes convert directly to the requested float width, not via f64 first.
pub(crate) fn float_literal(expr: &crate::ast::Expr, bits: u8) -> Option<crate::ast::Expr> {
    use crate::ast::{BinaryOp as O, ExprKind as E, UnaryOp};
    let kind = match &expr.kind {
        E::Int(n) => E::Float(if bits == 32 {
            *n as f32 as f64
        } else {
            *n as f64
        }),
        E::UInt(n) => E::Float(if bits == 32 {
            *n as f32 as f64
        } else {
            *n as f64
        }),
        E::Float(n) => E::Float(*n),
        E::Unary {
            op: UnaryOp::Neg,
            expr,
        } => E::Unary {
            op: UnaryOp::Neg,
            expr: Box::new(float_literal(expr, bits)?),
        },
        E::Binary { op, left, right }
            if matches!(op, O::Add | O::Sub | O::Mul | O::Div | O::Rem) =>
        {
            E::Binary {
                op: *op,
                left: Box::new(float_literal(left, bits)?),
                right: Box::new(float_literal(right, bits)?),
            }
        }
        _ => return None,
    };
    Some(crate::ast::Expr {
        // Literal contextualization preserves the source node's identity.
        id: expr.id,
        kind,
        span: expr.span,
    })
}
