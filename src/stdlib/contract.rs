//! Backend-neutral contracts for existing standard calls.
//!
//! These describe language calls, not a native ABI. Diagnostics for malformed
//! calls and engine safety failures are independent of the business Error effect.
use super::{Builtin, Signature, StringResult};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParameterConstraint {
    Any,
    Bool,
    SameAsFirst,
    Numeric,
    NumericSameAsFirst,
    String,
    StringView,
    ByteView,
    CollectionView,
    PredicateOfFirst,
    FoldStep,
    LessOfFirst,
    /// List, View, or an anonymous closure. A callable type alone is insufficient:
    /// named functions and bound method values must be rejected by identity.
    ManagedWeakTarget,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultConstraint {
    Unit,
    Bool,
    SameAsFirst,
    Float64,
    Int {
        bits: u8,
        signed: bool,
    },
    Float32,
    String,
    StringList,
    CharList,
    NullableString,
    NullableInt64,
    ByteList,
    Error,
    WeakOfFirst,
    ElementOfFirstNullable,
    ListOfFirst,
    SameAsSecond,
    Record(&'static str),
    /// The checker may represent this bottom result as Infer for contextual use.
    Never,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallEffect {
    None,
    /// A catchable language Error, not a runtime diagnostic.
    BusinessError,
    /// The selected callback may raise business Error; its actual signature
    /// determines the checked call effect, not closure creation effects.
    Callback(usize),
    /// Assertion failure or panic. A language catch must not intercept this.
    Diagnostic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CallContract {
    pub parameters: &'static [ParameterConstraint],
    pub result: ResultConstraint,
    pub effect: CallEffect,
}
impl CallContract {
    pub fn arity(self) -> usize {
        self.parameters.len()
    }
    pub fn throws(self) -> bool {
        matches!(
            self.effect,
            CallEffect::BusinessError | CallEffect::Callback(_)
        )
    }
    pub fn callback_argument(self) -> Option<usize> {
        match self.effect {
            CallEffect::Callback(index) => Some(index),
            _ => None,
        }
    }
    pub fn throws_with_callback(self, callback_throws: bool) -> bool {
        match self.effect {
            CallEffect::BusinessError => true,
            CallEffect::Callback(_) => callback_throws,
            _ => false,
        }
    }
    pub fn never_returns(self) -> bool {
        self.result == ResultConstraint::Never
    }
    /// All current standard exports reject ref and explicit generic arguments.
    /// Intrinsics such as scalar casts, len and clone are not standard exports.
    pub fn check_shape(
        self,
        argument_count: usize,
        has_ref: bool,
        type_argument_count: usize,
    ) -> Result<(), CallShapeError> {
        if has_ref {
            return Err(CallShapeError::RefArguments);
        }
        if type_argument_count != 0 {
            return Err(CallShapeError::GenericArguments);
        }
        if argument_count != self.arity() {
            return Err(CallShapeError::Arity {
                expected: self.arity(),
                actual: argument_count,
            });
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallShapeError {
    RefArguments,
    GenericArguments,
    Arity { expected: usize, actual: usize },
}
impl fmt::Display for CallShapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RefArguments => f.write_str("builtin does not accept ref arguments"),
            Self::GenericArguments => f.write_str("builtin does not accept generic arguments"),
            Self::Arity { expected, actual } => {
                write!(f, "expected {expected} arguments, got {actual}")
            }
        }
    }
}
impl std::error::Error for CallShapeError {}

/// The complete registry of currently implemented standard function exports.
/// This does not extend the VM Builtin enum or change its serialized format.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StandardCall {
    Builtin(Builtin),
    Host(super::HostCall),
    Error,
    Panic,
    Weak,
    ReadText,
    ReadResourceText,
}
pub const SPECIAL_CALLS: &[StandardCall] = &[
    StandardCall::Error,
    StandardCall::Panic,
    StandardCall::Weak,
    StandardCall::ReadText,
    StandardCall::ReadResourceText,
];
impl StandardCall {
    pub fn from_name(name: &str) -> Option<Self> {
        if let Some(builtin) = Builtin::from_name(name) {
            return Some(Self::Builtin(builtin));
        }
        if let Some(call) = super::HostCall::from_name(name) {
            return Some(Self::Host(call));
        }
        let name = name.strip_prefix("std::").unwrap_or(name);
        SPECIAL_CALLS
            .iter()
            .copied()
            .find(|call| call.name() == name)
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::Builtin(builtin) => builtin.name(),
            Self::Host(call) => call.name(),
            Self::Error => "Error",
            Self::Panic => "panic",
            Self::Weak => "weak",
            Self::ReadText => "fs::readText",
            Self::ReadResourceText => "resource::readText",
        }
    }
    pub fn contract(self) -> CallContract {
        use ParameterConstraint as P;
        use ResultConstraint as R;
        let (parameters, result, effect): (&'static [P], R, CallEffect) = match self {
            Self::Host(call) => return call.contract(),
            Self::Builtin(builtin) => {
                let (parameters, result): (&'static [P], R) = match builtin.signature() {
                    Signature::Print => (&[P::Any], R::Unit),
                    Signature::Assert => (&[P::Bool], R::Unit),
                    Signature::Same => (&[P::Any, P::SameAsFirst], R::Unit),
                    Signature::NumericSame(1) => (&[P::Numeric], R::SameAsFirst),
                    Signature::NumericSame(2) => {
                        (&[P::Numeric, P::NumericSameAsFirst], R::SameAsFirst)
                    }
                    Signature::NumericFloat(1) => (&[P::Numeric], R::Float64),
                    Signature::NumericFloat(2) => (&[P::Numeric, P::Numeric], R::Float64),
                    Signature::NumericBool => (&[P::Numeric], R::Bool),
                    Signature::Strings(count, result) => {
                        let parameters: &'static [P] = match count {
                            1 => &[P::String],
                            2 => &[P::String, P::String],
                            3 => &[P::String, P::String, P::String],
                            _ => unreachable!("invalid builtin string arity"),
                        };
                        let result = match result {
                            StringResult::Bool => R::Bool,
                            StringResult::Int => R::Int {
                                bits: 64,
                                signed: true,
                            },
                            StringResult::String => R::String,
                            StringResult::List => R::StringList,
                            StringResult::CharList => R::CharList,
                        };
                        (parameters, result)
                    }
                    Signature::Join => (&[P::StringView, P::String], R::String),
                    _ => unreachable!("invalid builtin numeric arity"),
                };
                let effect = if matches!(builtin, Builtin::Assert | Builtin::AssertEq) {
                    CallEffect::Diagnostic
                } else {
                    CallEffect::None
                };
                (parameters, result, effect)
            }
            Self::Error => (&[P::String], R::Error, CallEffect::None),
            Self::Panic => (&[P::Any], R::Never, CallEffect::Diagnostic),
            Self::Weak => (&[P::ManagedWeakTarget], R::WeakOfFirst, CallEffect::None),
            Self::ReadText | Self::ReadResourceText => {
                (&[P::String], R::String, CallEffect::BusinessError)
            }
        };
        CallContract {
            parameters,
            result,
            effect,
        }
    }
}
impl Builtin {
    pub fn contract(self) -> CallContract {
        StandardCall::Builtin(self).contract()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WeakTargetKind {
    List,
    View,
    AnonymousClosure,
    NamedCallable,
    Other,
}
impl WeakTargetKind {
    pub fn is_supported(self) -> bool {
        matches!(self, Self::List | Self::View | Self::AnonymousClosure)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn legacy_vm_signatures_agree_with_public_contract_arity() {
        for builtin in super::super::BUILTINS {
            assert_eq!(builtin.contract().arity(), builtin.signature().arity());
        }
    }
}

impl ParameterConstraint {
    /// A contextual hint, not a proof that an actual argument has this type.
    pub fn type_hint(self) -> Option<crate::ast::Type> {
        use crate::ast::Type;
        Some(match self {
            Self::Bool => Type::named("bool"),
            Self::String => Type::named("string"),
            Self::StringView => Type::Slice(Box::new(Type::named("string"))),
            Self::ByteView => Type::Slice(Box::new(Type::named("uint8"))),
            _ => return None,
        })
    }
    pub fn callback_hint(
        self,
        element: &crate::ast::Type,
        seed: Option<&crate::ast::Type>,
    ) -> Option<crate::ast::Type> {
        use crate::ast::{FunctionParameter, FunctionType, Type};
        let (params, result) = match self {
            Self::PredicateOfFirst => (vec![element.clone()], Type::named("bool")),
            Self::LessOfFirst => (vec![element.clone(), element.clone()], Type::named("bool")),
            Self::FoldStep => {
                let seed = seed?;
                (vec![seed.clone(), element.clone()], seed.clone())
            }
            _ => return None,
        };
        Some(Type::Function(FunctionType {
            params: params
                .into_iter()
                .map(|ty| FunctionParameter { ty, mutable: false })
                .collect(),
            return_type: Box::new(result),
            throws: true,
        }))
    }
}
impl ResultConstraint {
    /// Concrete outputs have a shared frontend type. Generic relations and the
    /// contextual bottom result are resolved by the checked semantic owner.
    pub fn concrete_type(self) -> Option<crate::ast::Type> {
        use crate::ast::Type;
        Some(match self {
            Self::Unit => Type::Unit,
            Self::Bool => Type::named("bool"),
            Self::Float64 => Type::named("float64"),
            Self::Float32 => Type::named("float32"),
            Self::Int { bits, signed } => {
                Type::named(format!("{}{bits}", if signed { "int" } else { "uint" }))
            }
            Self::String => Type::named("string"),
            Self::StringList => Type::Named("List".into(), vec![Type::named("string")]),
            Self::CharList => Type::Named("List".into(), vec![Type::named("char")]),
            Self::ByteList => Type::Named("List".into(), vec![Type::named("uint8")]),
            Self::NullableString => Type::Nullable(Box::new(Type::named("string"))),
            Self::NullableInt64 => Type::Nullable(Box::new(Type::named("int64"))),
            Self::Error => Type::named("Error"),
            Self::Record(name) => Type::named(name),
            _ => return None,
        })
    }
}
