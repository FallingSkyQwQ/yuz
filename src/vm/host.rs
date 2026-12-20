//! Typed admission for direct synchronous standard host operations.
//! Callback collection helpers admit value-mode callable signatures only.
use super::ir::ValueType as T;
use crate::stdlib::{HostCall, ParameterConstraint as P, ResultConstraint as R};
pub(super) fn validate(call: HostCall, args: &[T], result: &T) -> Result<(), &'static str> {
    let contract = call.contract();
    if args.iter().any(|ty| matches!(ty, T::Place(_))) || matches!(result, T::Place(_)) {
        return Err("host call does not accept storage locations");
    }
    if args.len() != contract.arity() {
        return Err("host argument count mismatch");
    }
    let collection_element = args.first().and_then(|ty| ty.element()).cloned();
    let fold_seed = if call == HostCall::CollectionFold {
        args.get(1).cloned()
    } else {
        None
    };
    for (constraint, actual) in contract.parameters.iter().zip(args) {
        let valid = match constraint {
            P::Any => true,
            P::Numeric => actual.is_numeric(),
            P::Bool => *actual == T::Bool,
            P::String => *actual == T::String,
            P::StringView => {
                matches!(actual, T::Slice { element } if matches!(element.as_ref(), T::String))
            }
            P::ByteView => matches!(
                actual,
                T::Slice { element }
                    if matches!(
                        element.as_ref(),
                        T::Int {
                            bits: 8,
                            signed: false
                        }
                    )
            ),
            P::CollectionView => actual.element().is_some(),
            P::PredicateOfFirst => {
                let Some(element) = collection_element.as_ref() else {
                    return Err("host collection type is unavailable");
                };
                let T::Function(callback) = actual else {
                    return Err("host callback must be callable");
                };
                callback.params.len() == 1
                    && !callback.params[0].mutable
                    && &callback.params[0].ty == element
                    && callback.return_type.as_ref() == &T::Bool
            }
            P::LessOfFirst => {
                let Some(element) = collection_element.as_ref() else {
                    return Err("host collection type is unavailable");
                };
                let T::Function(callback) = actual else {
                    return Err("host callback must be callable");
                };
                callback.params.len() == 2
                    && callback
                        .params
                        .iter()
                        .all(|param| !param.mutable && &param.ty == element)
                    && callback.return_type.as_ref() == &T::Bool
            }
            P::FoldStep => {
                let Some(element) = collection_element.as_ref() else {
                    return Err("host collection type is unavailable");
                };
                let Some(seed) = fold_seed.as_ref() else {
                    return Err("host fold seed type is unavailable");
                };
                let T::Function(callback) = actual else {
                    return Err("host callback must be callable");
                };
                callback.params.len() == 2
                    && !callback.params[0].mutable
                    && &callback.params[0].ty == seed
                    && !callback.params[1].mutable
                    && &callback.params[1].ty == element
                    && super::ir::callable_return_compatible(seed, callback.return_type.as_ref())
            }
            P::SameAsFirst | P::NumericSameAsFirst | P::ManagedWeakTarget => {
                return Err("invalid direct host parameter contract");
            }
        };
        if !valid {
            return Err("host argument type mismatch");
        }
    }
    if let R::Record(name) = contract.result {
        let T::Struct {
            name: actual,
            arguments,
            fields,
            ..
        } = result
        else {
            return Err("host result must be a record");
        };
        let record = crate::stdlib::record_contract(name).ok_or("unknown host record schema")?;
        if actual != name
            || !arguments.is_empty()
            || fields.len() != record.fields.len()
            || fields.iter().zip(record.fields).any(|(actual, expected)| {
                actual.name != expected.name
                    || concrete(expected.result).as_ref() != Some(&actual.ty)
            })
        {
            return Err("host record layout mismatch");
        }
    } else {
        let valid = match contract.result {
            R::ElementOfFirstNullable => collection_element
                .as_ref()
                .is_some_and(|element| result == &T::Nullable(Box::new(element.clone()))),
            R::ListOfFirst => collection_element.as_ref().is_some_and(|element| {
                result
                    == &T::List {
                        element: Box::new(element.clone()),
                    }
            }),
            R::SameAsSecond => args.get(1) == Some(result),
            _ => concrete(contract.result).as_ref() == Some(result),
        };
        if !valid {
            return Err("host result type mismatch");
        }
    }
    Ok(())
}
pub(super) fn argument_hint(call: HostCall, index: usize) -> Option<T> {
    match call.contract().parameters.get(index)? {
        P::String => Some(T::String),
        P::Bool => Some(T::Bool),
        P::StringView => Some(T::Slice {
            element: Box::new(T::String),
        }),
        P::ByteView => Some(T::Slice {
            element: Box::new(T::Int {
                bits: 8,
                signed: false,
            }),
        }),
        _ => None,
    }
}
fn concrete(result: R) -> Option<T> {
    Some(match result {
        R::Unit => T::Unit,
        R::Bool => T::Bool,
        R::String => T::String,
        R::Error => T::Error,
        R::Int { bits, signed } => T::Int { bits, signed },
        R::Float32 => T::Float { bits: 32 },
        R::Float64 => T::float(),
        R::NullableString => T::Nullable(Box::new(T::String)),
        R::NullableInt64 => T::Nullable(Box::new(T::int())),
        R::StringList => T::List {
            element: Box::new(T::String),
        },
        R::CharList => T::List {
            element: Box::new(T::Char),
        },
        R::ByteList => T::List {
            element: Box::new(T::Int {
                bits: 8,
                signed: false,
            }),
        },
        _ => return None,
    })
}
