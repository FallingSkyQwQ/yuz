//! Structural/type verification followed by a bounded must-initialize CFG analysis.
//! Unreachable instructions still undergo every structural and type check.
use super::ir::*;
use crate::ast::{BinaryOp, Diagnostic, Span, UnaryOp};
use std::collections::VecDeque;

const MAX_FUNCTIONS: usize = 4096;
const MAX_REGISTERS: usize = 16_384;
pub(crate) const MAX_CODE: usize = 262_144;
pub(crate) const MAX_TOTAL: usize = 1_048_576;
const MAX_CFG_WORDS: usize = 4_194_304;
const MAX_CFG_WORK: usize = 67_108_864;
const MAX_LAYOUTS: usize = 16_384;
pub(crate) const MAX_TYPE_DEPTH: usize = 16;

pub(crate) fn is_method(f: &Function) -> bool {
    matches!(f.code.first().map(|i| &i.op), Some(Op::Method))
        || matches!(f.code.first().map(|i| &i.op), Some(Op::Throws))
            && matches!(f.code.get(1).map(|i| &i.op), Some(Op::Method))
}
fn is_fallible(f: &Function) -> bool {
    matches!(f.code.first().map(|i| &i.op), Some(Op::Throws))
}
fn closure_captures(f: &Function) -> Option<u32> {
    let index = usize::from(is_fallible(f));
    match f.code.get(index).map(|i| &i.op) {
        Some(Op::Closure { captures }) => Some(*captures),
        _ => None,
    }
}
fn struct_fields<'a>(module: &'a Module, ty: &'a ValueType) -> Option<&'a [StructField]> {
    match ty {
        ValueType::Struct { fields, .. } => Some(fields),
        ValueType::StructRef {
            id,
            symbol,
            name,
            arguments,
        } => match module.layouts.get(*id as usize)? {
            LayoutDefinition::Struct {
                symbol: entry_symbol,
                name: entry_name,
                arguments: entry_arguments,
                fields,
            } if entry_symbol == symbol && entry_name == name && entry_arguments == arguments => {
                Some(fields)
            }
            _ => None,
        },
        _ => None,
    }
}
fn enum_variants<'a>(module: &'a Module, ty: &'a ValueType) -> Option<&'a [EnumVariant]> {
    match ty {
        ValueType::Enum { variants, .. } => Some(variants),
        ValueType::EnumRef {
            id,
            symbol,
            name,
            arguments,
        } => match module.layouts.get(*id as usize)? {
            LayoutDefinition::Enum {
                symbol: entry_symbol,
                name: entry_name,
                arguments: entry_arguments,
                variants,
            } if entry_symbol == symbol && entry_name == name && entry_arguments == arguments => {
                Some(variants)
            }
            _ => None,
        },
        _ => None,
    }
}
fn aggregate_name(ty: &ValueType) -> Option<&str> {
    match ty {
        ValueType::Struct { name, .. }
        | ValueType::StructRef { name, .. }
        | ValueType::Enum { name, .. }
        | ValueType::EnumRef { name, .. } => Some(name),
        _ => None,
    }
}
fn standard_error_struct(module: &Module, ty: &ValueType) -> bool {
    aggregate_name(ty) == Some("Error")
        && struct_fields(module, ty).is_some_and(|fields| {
            fields
                .iter()
                .any(|field| field.name == "message" && field.ty == ValueType::String)
        })
}
/// Locate the checked-style `message() string` implementation for a concrete
/// custom Error struct already present in this verified module.
pub(crate) fn error_message_function(module: &Module, ty: &ValueType) -> Option<FunctionId> {
    let name = aggregate_name(ty)?;
    if !ty.is_struct() {
        return None;
    }
    let prefix = format!("{name}::message");
    module
        .functions
        .iter()
        .enumerate()
        .find_map(|(index, function)| {
            if !is_method(function)
                || closure_captures(function).is_some()
                || is_fallible(function)
                || function.params.len() != 1
                || function.return_type != ValueType::String
            {
                return None;
            }
            let matches_name = function.name == prefix
                || function
                    .name
                    .strip_prefix(&prefix)
                    .is_some_and(|rest| rest.starts_with('$'));
            if !matches_name {
                return None;
            }
            match &function.params[0].ty {
                ValueType::Place(inner) if inner.as_ref() == ty => Some(index as FunctionId),
                _ => None,
            }
        })
}
fn has_error_contract(module: &Module, ty: &ValueType) -> bool {
    match ty {
        ValueType::Error => true,
        ty if ty.is_struct() => {
            standard_error_struct(module, ty) || error_message_function(module, ty).is_some()
        }
        _ => false,
    }
}
fn error_target_contract(module: &Module, source: &ValueType, target: &ValueType) -> bool {
    match (source, target) {
        (ValueType::Nullable(source), ValueType::Nullable(target)) => {
            error_target_contract(module, source, target)
        }
        (source, ValueType::Error) if source.is_struct() => has_error_contract(module, source),
        _ => true,
    }
}
fn parameter_type(param: &CallableParameter) -> ValueType {
    if param.mutable {
        ValueType::Place(Box::new(param.ty.clone()))
    } else {
        param.ty.clone()
    }
}
fn err(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(format!("bytecode verification: {}", message.into()), span)
}
fn bound(
    total: &mut usize,
    amount: usize,
    limit: usize,
    what: &str,
    span: Span,
) -> Result<(), Diagnostic> {
    *total = total
        .checked_add(amount)
        .ok_or_else(|| err(format!("{what} count overflow"), span))?;
    if *total > limit {
        return Err(err(format!("{what} exceeds limit {limit}"), span));
    }
    Ok(())
}

// Validate depth before using derived equality or recursively walking a type.
// Place types are only allowed at the top level of a parameter or register, never
// as a return type or inside a composite/reference type.
fn validate_type(
    ty: &ValueType,
    span: Span,
    nodes: &mut usize,
    allow_place: bool,
) -> Result<(), Diagnostic> {
    validate_type_at(ty, span, nodes, allow_place, 0)
}
fn validate_type_at(
    ty: &ValueType,
    span: Span,
    nodes: &mut usize,
    allow_place: bool,
    initial_depth: usize,
) -> Result<(), Diagnostic> {
    let mut todo = vec![(ty, initial_depth, 1usize, allow_place)];
    while let Some((ty, depth, product, allow_place)) = todo.pop() {
        bound(nodes, 1, MAX_TOTAL, "type nodes", span)?;
        if depth > MAX_TYPE_DEPTH {
            return Err(err("type nesting exceeds limit 16", span));
        }
        match ty {
            ValueType::Int { bits, .. } if !matches!(bits, 8 | 16 | 32 | 64) => {
                return Err(err(
                    "invalid integer width (expected 8, 16, 32 or 64)",
                    span,
                ));
            }
            ValueType::Float { bits } if !matches!(bits, 32 | 64) => {
                return Err(err("invalid float width (expected 32 or 64)", span));
            }
            ValueType::Place(inner) => {
                if !allow_place {
                    return Err(err(
                        "place type is only allowed as a top-level parameter or register type",
                        span,
                    ));
                }
                if matches!(inner.as_ref(), ValueType::Place(_)) {
                    return Err(err("nested place type is not allowed", span));
                }
                todo.push((inner, depth + 1, product, false));
            }
            ValueType::Array { element, len } => {
                if *len > isize::MAX as usize / std::mem::size_of::<super::execute::Value>() {
                    return Err(err(
                        "array length exceeds addressable allocation range",
                        span,
                    ));
                }
                let product = product
                    .checked_mul((*len).max(1))
                    .ok_or_else(|| err("nested array size overflow", span))?;
                todo.push((element, depth + 1, product, false));
            }
            ValueType::Nullable(element)
            | ValueType::Slice { element }
            | ValueType::List { element } => todo.push((element, depth + 1, product, false)),
            ValueType::Function(callable) => {
                for parameter in &callable.params {
                    todo.push((&parameter.ty, depth + 1, 1, false));
                }
                todo.push((callable.return_type.as_ref(), depth + 1, 1, false));
            }
            ValueType::Weak { target } => {
                if !matches!(
                    target.as_ref(),
                    ValueType::List { .. } | ValueType::Slice { .. } | ValueType::Function(_)
                ) {
                    return Err(err("Weak target must be List, View or Function", span));
                }
                todo.push((target, depth + 1, product, false));
            }
            ValueType::Task { result, .. } => {
                todo.push((result, depth + 1, product, false));
            }
            ValueType::StructRef {
                name, arguments, ..
            } => {
                if name.is_empty() {
                    return Err(err("empty struct reference name", span));
                }
                for argument in arguments {
                    todo.push((argument, depth + 1, 1, false));
                }
            }
            ValueType::EnumRef {
                name, arguments, ..
            } => {
                if name.is_empty() {
                    return Err(err("empty enum reference name", span));
                }
                for argument in arguments {
                    todo.push((argument, depth + 1, 1, false));
                }
            }
            ValueType::Enum {
                name,
                arguments,
                variants,
                ..
            } => {
                if name.is_empty() {
                    return Err(err("empty enum type name", span));
                }
                if variants.len() > u32::MAX as usize {
                    return Err(err("enum discriminant count exceeds representation", span));
                }
                let mut names = std::collections::BTreeSet::new();
                for variant in variants {
                    if variant.name.is_empty() || !names.insert(&variant.name) {
                        return Err(err("empty or duplicate enum variant name", span));
                    }
                    if variant.payload.len() > u32::MAX as usize {
                        return Err(err("enum payload count exceeds representation", span));
                    }
                    for ty in &variant.payload {
                        todo.push((ty, depth + 1, product, false));
                    }
                }
                for argument in arguments {
                    todo.push((argument, depth + 1, 1, false));
                }
            }
            ValueType::Interface {
                name, arguments, ..
            } => {
                if name.is_empty() {
                    return Err(err("empty interface type name", span));
                }
                for argument in arguments {
                    todo.push((argument, depth + 1, 1, false));
                }
            }
            ValueType::Struct {
                name,
                arguments,
                fields,
                ..
            } => {
                if name.is_empty() {
                    return Err(err("empty struct type name", span));
                }
                let mut names = std::collections::BTreeSet::new();
                for field in fields {
                    if field.name.is_empty() || !names.insert(&field.name) {
                        return Err(err("empty or duplicate struct field name", span));
                    }
                    todo.push((&field.ty, depth + 1, product, false));
                }
                for argument in arguments {
                    todo.push((argument, depth + 1, 1, false));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum NominalShape<'a> {
    Struct {
        name: &'a str,
        fields: &'a [StructField],
    },
    Enum {
        name: &'a str,
        variants: &'a [EnumVariant],
    },
    Interface {
        name: &'a str,
    },
}
fn same_shape(left: NominalShape<'_>, right: NominalShape<'_>) -> bool {
    match (left, right) {
        (
            NominalShape::Struct {
                name: a,
                fields: af,
            },
            NominalShape::Struct {
                name: b,
                fields: bf,
            },
        ) => a == b && af == bf,
        (
            NominalShape::Enum {
                name: a,
                variants: av,
            },
            NominalShape::Enum {
                name: b,
                variants: bv,
            },
        ) => a == b && av == bv,
        (NominalShape::Interface { name: a }, NominalShape::Interface { name: b }) => a == b,
        _ => false,
    }
}
fn shape_label(shape: NominalShape<'_>) -> &'static str {
    match shape {
        NominalShape::Struct { .. } => "struct",
        NominalShape::Enum { .. } => "enum",
        NominalShape::Interface { .. } => "interface",
    }
}
fn validate_layout_definition(
    definition: &LayoutDefinition,
    nodes: &mut usize,
    span: Span,
) -> Result<(), Diagnostic> {
    bound(nodes, 1, MAX_TOTAL, "type nodes", span)?;
    match definition {
        LayoutDefinition::Struct {
            name,
            arguments,
            fields,
            ..
        } => {
            if name.is_empty() {
                return Err(err("empty struct layout name", span));
            }
            if fields.len() > MAX_TOTAL {
                return Err(err("struct layout field count exceeds limit", span));
            }
            let mut names = std::collections::BTreeSet::new();
            for field in fields {
                if field.name.is_empty() || !names.insert(&field.name) {
                    return Err(err("empty or duplicate struct layout field name", span));
                }
                validate_type_at(&field.ty, span, nodes, false, 1)?;
            }
            for argument in arguments {
                validate_type_at(argument, span, nodes, false, 1)?;
            }
        }
        LayoutDefinition::Enum {
            name,
            arguments,
            variants,
            ..
        } => {
            if name.is_empty() {
                return Err(err("empty enum layout name", span));
            }
            if variants.len() > MAX_TOTAL {
                return Err(err("enum layout variant count exceeds limit", span));
            }
            if variants.len() > u32::MAX as usize {
                return Err(err(
                    "enum layout discriminant count exceeds representation",
                    span,
                ));
            }
            let mut names = std::collections::BTreeSet::new();
            for variant in variants {
                if variant.name.is_empty() || !names.insert(&variant.name) {
                    return Err(err("empty or duplicate enum layout variant name", span));
                }
                if variant.payload.len() > u32::MAX as usize {
                    return Err(err(
                        "enum layout payload count exceeds representation",
                        span,
                    ));
                }
                for ty in &variant.payload {
                    validate_type_at(ty, span, nodes, false, 1)?;
                }
            }
            for argument in arguments {
                validate_type_at(argument, span, nodes, false, 1)?;
            }
        }
    }
    Ok(())
}
/// Verify before any effects or execution allocations. This cannot constrain a
/// serializer's own allocations; serialized input must also have a byte limit.
pub fn verify(module: &Module) -> Result<(), Diagnostic> {
    let default = Span::default();
    if module.version != FORMAT_VERSION {
        return Err(err(
            format!("unsupported version {}", module.version),
            default,
        ));
    }
    if module.functions.is_empty() || module.functions.len() > MAX_FUNCTIONS {
        return Err(err("function count must be between 1 and 4096", default));
    }
    let entry = module
        .functions
        .get(module.entry as usize)
        .ok_or_else(|| err("entry function ID out of bounds", default))?;
    if !entry.params.is_empty() {
        return Err(err("entry function must have no parameters", entry.span));
    }
    let (mut registers, mut code, mut nodes, mut strings, mut operands) = (0, 0, 0, 0, 0);
    if module.layouts.len() > MAX_LAYOUTS {
        return Err(err(
            format!("layout table exceeds limit {MAX_LAYOUTS}"),
            default,
        ));
    }
    for definition in &module.layouts {
        validate_layout_definition(definition, &mut nodes, default)?;
    }
    // Validate ALL types first, including signatures used by earlier functions.
    for f in &module.functions {
        if f.span.start > f.span.end {
            return Err(err("invalid function span", f.span));
        }
        if f.registers.len() > MAX_REGISTERS {
            return Err(err("register count exceeds limit 16384", f.span));
        }
        if f.code.len() > MAX_CODE {
            return Err(err("instruction count exceeds limit 262144", f.span));
        }
        bound(
            &mut registers,
            f.registers.len(),
            MAX_TOTAL,
            "total registers",
            f.span,
        )?;
        bound(
            &mut code,
            f.code.len(),
            MAX_TOTAL,
            "total instructions",
            f.span,
        )?;
        bound(
            &mut strings,
            f.name.len(),
            isize::MAX as usize,
            "string bytes",
            f.span,
        )?;
        if f.params.len() > f.registers.len() {
            return Err(err("parameter count exceeds register count", f.span));
        }
        if is_method(f)
            && !f.params.first().is_some_and(|p| {
                p.mutable
                    && matches!(
                        &p.ty,
                        ValueType::Place(inner) if inner.is_struct()
                    )
            })
        {
            return Err(err("method requires a concrete receiver signature", f.span));
        }
        if f.preserve.len() > f.registers.len() {
            return Err(err("preserve metadata exceeds register count", f.span));
        }
        let mut preserved = vec![false; f.registers.len()];
        for &r in &f.preserve {
            let seen = preserved
                .get_mut(r as usize)
                .ok_or_else(|| err(format!("preserve register {r} out of bounds"), f.span))?;
            if *seen {
                return Err(err("duplicate register in preserve metadata", f.span));
            }
            *seen = true;
        }
        validate_type(&f.return_type, f.span, &mut nodes, false)?;
        for t in &f.registers {
            validate_type(t, f.span, &mut nodes, true)?;
        }
        for (i, p) in f.params.iter().enumerate() {
            validate_type(&p.ty, f.span, &mut nodes, true)?;
            let receiver_param = i == 0 && is_method(f);
            if p.mutable {
                if receiver_param {
                    if !matches!(
                        &p.ty,
                        ValueType::Place(inner) if inner.is_struct()
                    ) {
                        return Err(err(
                            "method receiver parameter must be a struct place",
                            f.span,
                        ));
                    }
                } else if !matches!(
                    &p.ty,
                    ValueType::Place(inner)
                        if !matches!(inner.as_ref(), ValueType::Place(_))
                ) {
                    return Err(err(
                        "mutable parameters require a place reference type",
                        f.span,
                    ));
                }
            } else if matches!(p.ty, ValueType::Place(_)) {
                return Err(err("place parameters must be mutable", f.span));
            }
            if p.ty != f.registers[i] {
                return Err(err("parameter/register type mismatch", f.span));
            }
        }
    }
    let mut nominal: std::collections::BTreeMap<(u32, &[ValueType]), NominalShape<'_>> =
        std::collections::BTreeMap::new();
    let mut layout_ids: std::collections::BTreeMap<(u32, &[ValueType]), usize> =
        std::collections::BTreeMap::new();
    for (index, definition) in module.layouts.iter().enumerate() {
        let (symbol, arguments) = match definition {
            LayoutDefinition::Struct {
                symbol, arguments, ..
            }
            | LayoutDefinition::Enum {
                symbol, arguments, ..
            } => (*symbol, arguments.as_slice()),
        };
        if layout_ids.insert((symbol, arguments), index).is_some() {
            return Err(err("duplicate nominal layout table entry", default));
        }
    }
    for definition in &module.layouts {
        let (shape, arguments) = match definition {
            LayoutDefinition::Struct {
                symbol: _,
                name,
                arguments,
                fields,
            } => (
                NominalShape::Struct {
                    name: name.as_str(),
                    fields: fields.as_slice(),
                },
                arguments.as_slice(),
            ),
            LayoutDefinition::Enum {
                symbol: _,
                name,
                arguments,
                variants,
            } => (
                NominalShape::Enum {
                    name: name.as_str(),
                    variants: variants.as_slice(),
                },
                arguments.as_slice(),
            ),
        };
        let symbol = match definition {
            LayoutDefinition::Struct { symbol, .. } | LayoutDefinition::Enum { symbol, .. } => {
                *symbol
            }
        };
        let key = (symbol, arguments);
        if let Some(previous) = nominal.insert(key, shape)
            && !same_shape(previous, shape)
        {
            return Err(err(
                format!("inconsistent nominal {} layout", shape_label(shape)),
                default,
            ));
        }
    }
    let mut todo: Vec<&ValueType> = Vec::new();
    for definition in &module.layouts {
        match definition {
            LayoutDefinition::Struct {
                arguments, fields, ..
            } => {
                todo.extend(arguments);
                todo.extend(fields.iter().map(|field| &field.ty));
            }
            LayoutDefinition::Enum {
                arguments,
                variants,
                ..
            } => {
                todo.extend(arguments);
                todo.extend(variants.iter().flat_map(|variant| variant.payload.iter()));
            }
        }
    }
    for f in &module.functions {
        todo.push(&f.return_type);
        todo.extend(f.registers.iter());
        todo.extend(f.params.iter().map(|p| &p.ty));
    }
    while let Some(ty) = todo.pop() {
        match ty {
            ValueType::Struct {
                symbol,
                arguments,
                name,
                fields,
            } => {
                let key = (*symbol, arguments.as_slice());
                if layout_ids.contains_key(&key) {
                    return Err(err("inconsistent nominal struct layout", default));
                }
                let shape = NominalShape::Struct {
                    name: name.as_str(),
                    fields: fields.as_slice(),
                };
                if let Some(previous) = nominal.insert(key, shape)
                    && !same_shape(previous, shape)
                {
                    return Err(err("inconsistent nominal struct layout", default));
                }
                todo.extend(arguments.iter());
                todo.extend(fields.iter().map(|field| &field.ty));
            }
            ValueType::StructRef {
                id,
                symbol,
                name,
                arguments,
            } => {
                let valid = matches!(
                    module.layouts.get(*id as usize),
                    Some(LayoutDefinition::Struct {
                        symbol: entry_symbol,
                        name: entry_name,
                        arguments: entry_arguments,
                        ..
                    }) if entry_symbol == symbol
                        && entry_name == name
                        && entry_arguments == arguments
                );
                if !valid {
                    return Err(err("invalid struct layout reference", default));
                }
                let key = (*symbol, arguments.as_slice());
                let shape = match nominal.get(&key) {
                    Some(shape) => *shape,
                    None => return Err(err("dangling struct layout reference", default)),
                };
                if !matches!(shape, NominalShape::Struct { .. }) {
                    return Err(err("inconsistent nominal struct layout", default));
                }
                todo.extend(arguments.iter());
            }
            ValueType::Enum {
                symbol,
                arguments,
                name,
                variants,
            } => {
                let key = (*symbol, arguments.as_slice());
                if layout_ids.contains_key(&key) {
                    return Err(err("inconsistent nominal enum layout", default));
                }
                let shape = NominalShape::Enum {
                    name: name.as_str(),
                    variants: variants.as_slice(),
                };
                if let Some(previous) = nominal.insert(key, shape)
                    && !same_shape(previous, shape)
                {
                    return Err(err("inconsistent nominal enum layout", default));
                }
                todo.extend(arguments.iter());
                todo.extend(variants.iter().flat_map(|variant| variant.payload.iter()));
            }
            ValueType::EnumRef {
                id,
                symbol,
                name,
                arguments,
            } => {
                let valid = matches!(
                    module.layouts.get(*id as usize),
                    Some(LayoutDefinition::Enum {
                        symbol: entry_symbol,
                        name: entry_name,
                        arguments: entry_arguments,
                        ..
                    }) if entry_symbol == symbol
                        && entry_name == name
                        && entry_arguments == arguments
                );
                if !valid {
                    return Err(err("invalid enum layout reference", default));
                }
                let key = (*symbol, arguments.as_slice());
                let shape = match nominal.get(&key) {
                    Some(shape) => *shape,
                    None => return Err(err("dangling enum layout reference", default)),
                };
                if !matches!(shape, NominalShape::Enum { .. }) {
                    return Err(err("inconsistent nominal enum layout", default));
                }
                todo.extend(arguments.iter());
            }
            ValueType::Interface {
                symbol,
                arguments,
                name,
            } => {
                let key = (*symbol, arguments.as_slice());
                let shape = NominalShape::Interface {
                    name: name.as_str(),
                };
                if let Some(previous) = nominal.insert(key, shape)
                    && !same_shape(previous, shape)
                {
                    return Err(err("inconsistent nominal interface layout", default));
                }
                todo.extend(arguments.iter());
            }
            ValueType::Nullable(t)
            | ValueType::Array { element: t, .. }
            | ValueType::List { element: t }
            | ValueType::Slice { element: t }
            | ValueType::Weak { target: t }
            | ValueType::Task { result: t, .. }
            | ValueType::Place(t) => todo.push(t),
            ValueType::Function(callable) => {
                for parameter in &callable.params {
                    todo.push(&parameter.ty);
                }
                todo.push(callable.return_type.as_ref());
            }
            _ => {}
        }
    }
    // A nominal value layout may only recurse through managed/indirect storage.
    // Build the direct by-value containment graph and reject any cycle.
    let keys: Vec<(u32, &[ValueType])> = nominal.keys().copied().collect();
    let mut index_of: std::collections::BTreeMap<(u32, &[ValueType]), usize> =
        std::collections::BTreeMap::new();
    for (index, key) in keys.iter().copied().enumerate() {
        index_of.insert(key, index);
    }
    let mut adjacency: Vec<Vec<usize>> = vec![Vec::new(); keys.len()];
    for (index, key) in keys.iter().copied().enumerate() {
        let Some(shape) = nominal.get(&key) else {
            continue;
        };
        let mut roots: Vec<&ValueType> = Vec::new();
        match *shape {
            NominalShape::Struct { fields, .. } => {
                roots.extend(fields.iter().map(|field| &field.ty));
            }
            NominalShape::Enum { .. } | NominalShape::Interface { .. } => {}
        }
        while let Some(ty) = roots.pop() {
            match ty {
                ValueType::Struct {
                    symbol, arguments, ..
                }
                | ValueType::StructRef {
                    symbol, arguments, ..
                } => {
                    if let Some(&dependency) = index_of.get(&(*symbol, arguments.as_slice()))
                        && matches!(
                            nominal.get(&keys[dependency]).copied(),
                            Some(NominalShape::Struct { .. })
                        )
                    {
                        adjacency[index].push(dependency);
                    }
                }
                _ => {}
            }
        }
    }
    let mut indegree = vec![0usize; keys.len()];
    for edges in &adjacency {
        for &target in edges {
            indegree[target] = indegree[target].saturating_add(1);
        }
    }
    let mut queue: VecDeque<usize> = indegree
        .iter()
        .enumerate()
        .filter_map(|(index, &degree)| (degree == 0).then_some(index))
        .collect();
    let mut processed = 0usize;
    while let Some(index) = queue.pop_front() {
        processed += 1;
        for &target in &adjacency[index] {
            indegree[target] -= 1;
            if indegree[target] == 0 {
                queue.push_back(target);
            }
        }
    }
    if processed != keys.len() {
        return Err(err(
            "cyclic by-value aggregate layout in layout table",
            default,
        ));
    }
    let mut cfg_work = 0;
    for f in &module.functions {
        for instruction in &f.code {
            if instruction.span.start > instruction.span.end {
                return Err(err("invalid instruction span", instruction.span));
            }
            match &instruction.op {
                Op::Call { args, .. }
                | Op::CallValue { args, .. }
                | Op::MakeClosure { captures: args, .. }
                | Op::MethodCall { args, .. }
                | Op::Builtin { args, .. }
                | Op::HostCall { args, .. } => bound(
                    &mut operands,
                    args.len(),
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::InterfaceCall { args, .. } => bound(
                    &mut operands,
                    args.len().saturating_add(2),
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::BindInterfaceMethod { .. } => bound(
                    &mut operands,
                    1,
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::CollectionMap { .. } | Op::CollectionFilter { .. } => bound(
                    &mut operands,
                    2,
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::ScopeEnter { owned: values, .. }
                | Op::Defer {
                    captures: values, ..
                }
                | Op::Array { values, .. }
                | Op::Struct { values, .. }
                | Op::Enum { values, .. }
                | Op::List { values, .. } => bound(
                    &mut operands,
                    values.len(),
                    MAX_TOTAL,
                    "operand count",
                    instruction.span,
                )?,
                Op::Constant {
                    value: Constant::String(s),
                    ..
                } => bound(
                    &mut strings,
                    s.len(),
                    isize::MAX as usize,
                    "string bytes",
                    instruction.span,
                )?,
                Op::Trap { message } => bound(
                    &mut strings,
                    message.len(),
                    isize::MAX as usize,
                    "string bytes",
                    instruction.span,
                )?,
                _ => {}
            }
            validate_instruction(module, f, instruction)?;
        }
        let flow = super::control::analyze_edges(module, f)?;
        initialization(f, &flow, &mut cfg_work)?;
    }
    Ok(())
}

fn validate_instruction(module: &Module, f: &Function, i: &Instruction) -> Result<(), Diagnostic> {
    use BinaryOp as B;
    use ValueType as T;
    let span = i.span;
    let ty = |r: Register| {
        f.registers
            .get(r as usize)
            .ok_or_else(|| err(format!("register {r} out of bounds"), span))
    };
    let same = |a: &T, b: &T| -> Result<(), Diagnostic> {
        if a == b {
            Ok(())
        } else {
            Err(err("operand/destination type mismatch", span))
        }
    };
    let require = |ok: bool, message: &str| -> Result<(), Diagnostic> {
        if ok { Ok(()) } else { Err(err(message, span)) }
    };
    let target = |t: u32| require((t as usize) < f.code.len(), "branch target out of bounds");
    if let Some(dst) = destination(&i.op) {
        if is_method(f) && dst == 0 {
            return Err(err("method cannot rebind this", span));
        }
        if let Some(param) = f.params.get(dst as usize)
            && matches!(param.ty, T::Place(_))
        {
            return Err(err("cannot rebind ref parameter", span));
        }
    }
    match &i.op {
        Op::Method => require(
            f.params.first().is_some_and(|p| {
                p.mutable
                    && matches!(
                        &p.ty,
                        T::Place(inner) if inner.is_struct()
                    )
            }),
            "Method requires a concrete mutable receiver parameter",
        ),
        Op::Closure { captures } => {
            require(
                closure_captures(f) == Some(*captures),
                "Closure marker must appear at function entry after Throws",
            )?;
            let count = *captures as usize;
            require(
                count <= f.params.len(),
                "closure capture count exceeds parameters",
            )?;
            for param in &f.params[f.params.len() - count..] {
                require(
                    param.mutable && matches!(&param.ty, T::Place(_)),
                    "closure capture parameter must be a mutable place",
                )?;
            }
            Ok(())
        }
        Op::MakeFunction { dst, function } => {
            let T::Function(signature) = ty(*dst)? else {
                return Err(err("function value destination must be callable", span));
            };
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("function value function ID out of bounds", span))?;
            require(
                closure_captures(callee).is_none(),
                "function value cannot reference a closure body",
            )?;
            require(
                callee.params.len() == signature.params.len(),
                "function value parameter count mismatch",
            )?;
            for (param, expected) in callee.params.iter().zip(&signature.params) {
                same(&param.ty, &parameter_type(expected))?;
            }
            same(&callee.return_type, signature.return_type.as_ref())?;
            require(
                is_fallible(callee) == signature.throws,
                "function value throws effect mismatch",
            )
        }
        Op::BindMethod {
            dst,
            function,
            receiver,
            place,
        } => {
            let T::Function(signature) = ty(*dst)? else {
                return Err(err("bound method destination must be callable", span));
            };
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("bound method function ID out of bounds", span))?;
            require(is_method(callee), "bound method requires receiver ABI")?;
            require(
                closure_captures(callee).is_none(),
                "bound method cannot reference a closure body",
            )?;
            let T::Place(inner) = &callee.params[0].ty else {
                return Err(err("bound method receiver must be a place", span));
            };
            require(
                inner.is_struct(),
                "bound method receiver must reference a struct",
            )?;
            require(
                callee.params.len().checked_sub(1) == Some(signature.params.len()),
                "bound method parameter count mismatch",
            )?;
            for (param, expected) in callee.params[1..].iter().zip(&signature.params) {
                same(&param.ty, &parameter_type(expected))?;
            }
            same(&callee.return_type, signature.return_type.as_ref())?;
            require(
                is_fallible(callee) == signature.throws,
                "bound method throws effect mismatch",
            )?;
            if *place {
                same(ty(*receiver)?, &callee.params[0].ty)
            } else {
                same(ty(*receiver)?, inner.as_ref())
            }
        }
        Op::MakeClosure {
            dst,
            function,
            captures,
            kinds,
        } => {
            let T::Function(signature) = ty(*dst)? else {
                return Err(err("closure destination must be callable", span));
            };
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("closure function ID out of bounds", span))?;
            let marker = closure_captures(callee)
                .ok_or_else(|| err("closure target must start with Closure marker", span))?
                as usize;
            require(
                captures.len() == marker && kinds.len() == marker,
                "closure capture count mismatch",
            )?;
            require(
                callee.params.len() == signature.params.len() + marker,
                "closure function parameter count mismatch",
            )?;
            for (param, expected) in callee
                .params
                .iter()
                .take(signature.params.len())
                .zip(&signature.params)
            {
                same(&param.ty, &parameter_type(expected))?;
            }
            same(&callee.return_type, signature.return_type.as_ref())?;
            require(
                is_fallible(callee) == signature.throws,
                "closure throws effect mismatch",
            )?;
            for (index, (&source, kind)) in captures.iter().zip(kinds).enumerate() {
                let param = &callee.params[signature.params.len() + index];
                let T::Place(inner) = &param.ty else {
                    return Err(err("closure capture parameter must be a place", span));
                };
                match *kind {
                    CaptureKind::Copy => same(ty(source)?, inner.as_ref())?,
                    CaptureKind::SharedCell | CaptureKind::Borrowed => {
                        same(ty(source)?, &param.ty)?
                    }
                }
            }
            Ok(())
        }
        Op::CoerceCallable { dst, src } => {
            let (T::Function(target), T::Function(source)) = (ty(*dst)?, ty(*src)?) else {
                return Err(err("callable coercion requires callable values", span));
            };
            require(
                super::ir::callable_compatible(source, target),
                "callable coercion signature mismatch",
            )
        }
        Op::CoerceInterface { dst, src } => {
            let (source, target) = (ty(*src)?, ty(*dst)?);
            require(
                super::ir::interface_coercible(source, target)
                    && error_target_contract(module, source, target),
                "interface coercion type mismatch",
            )
        }
        Op::CoerceInterfaceCollection { dst, src } => {
            let valid = match (ty(*src)?, ty(*dst)?) {
                (T::List { element: source }, T::List { element: target })
                | (T::Slice { element: source }, T::Slice { element: target }) => {
                    super::ir::interface_coercible(source, target)
                        && error_target_contract(module, source, target)
                }
                (
                    T::Array {
                        element: source,
                        len: source_len,
                    },
                    T::Array {
                        element: target,
                        len: target_len,
                    },
                ) => {
                    source_len == target_len
                        && super::ir::interface_coercible(source, target)
                        && error_target_contract(module, source, target)
                }
                _ => false,
            };
            require(valid, "interface collection coercion type mismatch")
        }
        Op::CallValue { dst, callee, args } => {
            let T::Function(signature) = ty(*callee)? else {
                return Err(err("indirect call source must be callable", span));
            };
            require(
                args.len() == signature.params.len(),
                "callable argument count mismatch",
            )?;
            for (source, expected) in args.iter().zip(&signature.params) {
                same(ty(*source)?, &parameter_type(expected))?;
            }
            same(ty(*dst)?, signature.return_type.as_ref())
        }
        Op::MethodCall {
            dst,
            function,
            receiver,
            args,
        } => {
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("method function ID out of bounds", span))?;
            require(is_method(callee), "method call requires receiver ABI")?;
            require(
                args.len().checked_add(1) == Some(callee.params.len()),
                "method argument count mismatch",
            )?;
            same(ty(*receiver)?, &callee.params[0].ty)?;
            same(ty(*dst)?, &callee.return_type)?;
            for (src, param) in args.iter().zip(&callee.params[1..]) {
                same(ty(*src)?, &param.ty)?;
            }
            Ok(())
        }
        Op::InterfaceCall {
            dst,
            receiver,
            dispatch,
            args,
            candidates,
        } => {
            let T::Place(inner) = ty(*receiver)? else {
                return Err(err("interface call receiver must be a location", span));
            };
            let T::Interface { .. } = inner.as_ref() else {
                return Err(err(
                    "interface call receiver must reference an interface",
                    span,
                ));
            };
            same(ty(*dispatch)?, inner.as_ref())?;
            ty(*dst)?;
            require(
                !candidates.is_empty(),
                "interface call requires at least one implementation",
            )?;
            let mut seen = std::collections::BTreeSet::new();
            for candidate in candidates {
                require(
                    candidate.concrete.is_struct(),
                    "interface implementation must be a concrete struct",
                )?;
                require(
                    seen.insert(candidate.concrete.clone()),
                    "duplicate interface implementation candidate",
                )?;
                let callee = module
                    .functions
                    .get(candidate.function as usize)
                    .ok_or_else(|| err("interface target function ID out of bounds", span))?;
                require(is_method(callee), "interface target must use receiver ABI")?;
                require(
                    closure_captures(callee).is_none(),
                    "interface target cannot reference a closure body",
                )?;
                let Some(T::Place(actual_receiver)) = callee.params.first().map(|param| &param.ty)
                else {
                    return Err(err("interface target must use a receiver parameter", span));
                };
                require(
                    actual_receiver.is_struct(),
                    "interface target receiver must reference a struct",
                )?;
                same(actual_receiver.as_ref(), &candidate.concrete)?;
                require(
                    args.len().checked_add(1) == Some(callee.params.len()),
                    "interface call argument count mismatch",
                )?;
                for (src, param) in args.iter().zip(&callee.params[1..]) {
                    same(ty(*src)?, &param.ty)?;
                }
                require(
                    super::ir::callable_return_compatible(ty(*dst)?, &callee.return_type),
                    "interface call return type mismatch",
                )?;
            }
            Ok(())
        }
        Op::BindInterfaceMethod {
            dst,
            receiver,
            place,
            candidates,
        } => {
            let T::Function(signature) = ty(*dst)? else {
                return Err(err(
                    "bound interface method destination must be callable",
                    span,
                ));
            };
            let receiver_ty = if *place {
                let T::Place(inner) = ty(*receiver)? else {
                    return Err(err(
                        "bound interface method place receiver must be a location",
                        span,
                    ));
                };
                inner.as_ref()
            } else {
                ty(*receiver)?
            };
            let receiver_is_interface = matches!(receiver_ty, T::Interface { .. });
            let receiver_is_struct = receiver_ty.is_struct();
            require(
                receiver_is_interface || receiver_is_struct,
                "bound interface method receiver type mismatch",
            )?;
            require(
                !candidates.is_empty(),
                "bound interface method requires at least one implementation",
            )?;
            if receiver_is_struct {
                require(
                    candidates.len() == 1 && &candidates[0].concrete == receiver_ty,
                    "bound interface method receiver/implementation mismatch",
                )?;
            }
            let mut seen = std::collections::BTreeSet::new();
            for candidate in candidates {
                require(
                    candidate.concrete.is_struct(),
                    "interface implementation must be a concrete struct",
                )?;
                require(
                    seen.insert(candidate.concrete.clone()),
                    "duplicate interface implementation candidate",
                )?;
                let callee = module
                    .functions
                    .get(candidate.function as usize)
                    .ok_or_else(|| err("interface target function ID out of bounds", span))?;
                require(is_method(callee), "interface target must use receiver ABI")?;
                require(
                    closure_captures(callee).is_none(),
                    "interface target cannot reference a closure body",
                )?;
                let Some(T::Place(actual_receiver)) = callee.params.first().map(|param| &param.ty)
                else {
                    return Err(err("interface target must use a receiver parameter", span));
                };
                require(
                    actual_receiver.is_struct(),
                    "interface target receiver must reference a struct",
                )?;
                same(actual_receiver.as_ref(), &candidate.concrete)?;
                require(
                    callee.params.len().checked_sub(1) == Some(signature.params.len()),
                    "bound interface method parameter count mismatch",
                )?;
                for (param, expected) in callee.params[1..].iter().zip(&signature.params) {
                    same(&param.ty, &parameter_type(expected))?;
                }
                require(
                    super::ir::callable_return_compatible(
                        signature.return_type.as_ref(),
                        &callee.return_type,
                    ),
                    "bound interface method return type mismatch",
                )?;
                require(
                    !is_fallible(callee) || signature.throws,
                    "bound interface method throws effect mismatch",
                )?;
            }
            Ok(())
        }
        Op::TaskSpawn {
            dst,
            function,
            captures,
            kinds,
        } => {
            let T::Task { result, throws } = ty(*dst)? else {
                return Err(err("task spawn destination must be Task", span));
            };
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("task function ID out of bounds", span))?;
            let marker = closure_captures(callee)
                .ok_or_else(|| err("task target must start with Closure marker", span))?
                as usize;
            require(
                captures.len() == marker && kinds.len() == marker,
                "task capture count mismatch",
            )?;
            require(
                callee.params.len() == marker,
                "task function has explicit parameters",
            )?;
            require(
                is_fallible(callee) == *throws,
                "task throws effect mismatch",
            )?;
            same(&callee.return_type, result.as_ref())?;
            for (index, (&source, kind)) in captures.iter().zip(kinds).enumerate() {
                let param = &callee.params[index];
                let T::Place(inner) = &param.ty else {
                    return Err(err("task capture parameter must be a place", span));
                };
                match *kind {
                    CaptureKind::Copy => same(ty(source)?, inner.as_ref())?,
                    CaptureKind::SharedCell | CaptureKind::Borrowed => {
                        same(ty(source)?, &param.ty)?
                    }
                }
            }
            Ok(())
        }
        Op::TaskWait { dst, task } => {
            let T::Task { result, .. } = ty(*task)? else {
                return Err(err("task wait source must be Task", span));
            };
            same(ty(*dst)?, result.as_ref())
        }
        Op::TaskOwnerEnter { end } | Op::TaskGroupEnter { end } => target(*end),
        Op::TaskOwnerExit | Op::TaskGroupExit { .. } => Ok(()),
        Op::Throws | Op::ScopeExit | Op::HandlerExit | Op::CleanupEnd => Ok(()),
        Op::Panic { src } => {
            ty(*src)?;
            Ok(())
        }
        Op::ErrorNew { dst, message } => {
            same(ty(*message)?, &T::String)?;
            same(ty(*dst)?, &T::Error)
        }
        Op::ErrorMessage { dst, src } => {
            require(
                has_error_contract(module, ty(*src)?),
                "message source must be an Error or custom Error struct",
            )?;
            same(ty(*dst)?, &T::String)
        }
        Op::ErrorMessageUpdate { dst, old, message } => {
            same(ty(*message)?, &T::String)?;
            require(
                has_error_contract(module, ty(*old)?),
                "message update source must be an Error or custom Error struct",
            )?;
            same(ty(*dst)?, &T::Error)
        }
        Op::Throw { src } => require(
            has_error_contract(module, ty(*src)?),
            "throw requires an Error or custom Error struct",
        ),
        Op::ReadText { dst, key, .. } => {
            same(ty(*key)?, &T::String)?;
            same(ty(*dst)?, &T::String)
        }
        Op::ScopeEnter { end, owned } => {
            target(*end)?;
            for r in owned {
                ty(*r)?;
            }
            Ok(())
        }
        Op::HandlerEnter {
            end,
            target: catch,
            error,
        } => {
            target(*end)?;
            target(*catch)?;
            require(
                has_error_contract(module, ty(*error)?),
                "catch binding must be an Error or custom Error struct",
            )
        }
        Op::Defer { end, captures } => {
            target(*end)?;
            for r in captures {
                ty(*r)?;
            }
            Ok(())
        }
        Op::Transfer { target: t } => target(*t),
        // Drop is idempotent: it checks bounds, but never reads the slot.
        Op::Drop { src } => {
            ty(*src)?;
            Ok(())
        }
        Op::Constant { dst, value } => require(
            matches!(
                (ty(*dst)?, value),
                (T::Unit, Constant::Unit)
                    | (T::Nullable(_), Constant::Null)
                    | (T::Bool, Constant::Bool(_))
                    | (T::Char, Constant::Char(_))
                    | (T::Int { .. }, Constant::Int(_))
                    | (T::Float { .. }, Constant::Float(_))
                    | (T::String, Constant::String(_))
            ),
            "constant type mismatch",
        ),
        Op::Alias { dst, src } => {
            require(ty(*src)?.is_reference(), "alias requires reference payload")?;
            same(ty(*dst)?, ty(*src)?)
        }
        Op::Copy { dst, src } => same(ty(*dst)?, ty(*src)?),
        Op::Wrap { dst, src } => {
            let T::Nullable(inner) = ty(*dst)? else {
                return Err(err("wrap destination must be nullable", span));
            };
            same(inner, ty(*src)?)
        }
        Op::Unwrap { dst, src } => {
            let T::Nullable(inner) = ty(*src)? else {
                return Err(err("unwrap source must be nullable", span));
            };
            same(ty(*dst)?, inner)
        }
        Op::UnwrapAlias { dst, src } => {
            let T::Nullable(inner) = ty(*src)? else {
                return Err(err("borrowed unwrap source must be nullable", span));
            };
            require(
                inner.is_reference(),
                "borrowed unwrap requires reference payload",
            )?;
            same(ty(*dst)?, inner)
        }
        Op::IsNull { dst, src } => {
            require(
                matches!(ty(*src)?, T::Nullable(_)),
                "isNull source must be nullable",
            )?;
            same(ty(*dst)?, &T::Bool)
        }
        Op::Pop { dst, base } => {
            let T::List { element } = ty(*base)? else {
                return Err(err("pop base must be List", span));
            };
            same(ty(*dst)?, &T::Nullable(element.clone()))
        }
        Op::Get { dst, base, index } => {
            let element = if *ty(*base)? == T::String {
                &T::Char
            } else {
                ty(*base)?
                    .element()
                    .ok_or_else(|| err("get base must be collection or string", span))?
            };
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "get index must be integer",
            )?;
            same(ty(*dst)?, &T::Nullable(Box::new(element.clone())))
        }
        Op::Unary { dst, op, src } => {
            let t = ty(*src)?;
            require(
                match op {
                    UnaryOp::Neg => t.is_numeric(),
                    UnaryOp::Not => matches!(t, T::Bool | T::Int { .. }),
                },
                "invalid unary operand type",
            )?;
            same(ty(*dst)?, t)
        }
        Op::Binary {
            dst,
            op,
            left,
            right,
        } => {
            let t = ty(*left)?;
            same(t, ty(*right)?)?;
            let comparison = matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge);
            let valid = match op {
                B::Eq | B::Ne => true,
                B::Lt | B::Le | B::Gt | B::Ge => t.is_numeric() || matches!(t, T::String | T::Char),
                B::Add => t.is_numeric() || *t == T::String,
                B::Sub | B::Mul | B::Div | B::Rem => t.is_numeric(),
                B::And | B::Or => *t == T::Bool,
                B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr => matches!(t, T::Int { .. }),
            };
            require(valid, "invalid binary operand type")?;
            same(ty(*dst)?, if comparison { &T::Bool } else { t })
        }
        Op::Cast { dst, src } => {
            let (d, s) = (ty(*dst)?, ty(*src)?);
            let collection_interface = |source: &ValueType, target: &ValueType| {
                super::ir::interface_coercible(source, target)
                    && error_target_contract(module, source, target)
            };
            require(
                d == s
                    || (d.is_numeric() && s.is_numeric())
                    || matches!((s, d), (T::Char, T::Int { .. }) | (T::Int { .. }, T::Char))
                    || matches!((s, d),
                (T::Array { element: a, .. } | T::List { element: a }, T::Slice { element: b })
                    if a == b || collection_interface(a, b)),
                "unsupported cast/type mismatch",
            )
        }
        Op::Jump { target: t } => target(*t),
        Op::Branch {
            condition,
            if_true,
            if_false,
        } => {
            same(ty(*condition)?, &T::Bool)?;
            target(*if_true)?;
            target(*if_false)
        }
        Op::Call {
            dst,
            function,
            args,
        } => {
            let callee = module
                .functions
                .get(*function as usize)
                .ok_or_else(|| err("call function ID out of bounds", span))?;
            require(
                !is_method(callee),
                "ordinary call cannot copy a method receiver",
            )?;
            require(
                closure_captures(callee).is_none(),
                "ordinary call cannot target a closure body",
            )?;
            require(
                args.len() == callee.params.len(),
                "call argument count mismatch",
            )?;
            same(ty(*dst)?, &callee.return_type)?;
            for (r, p) in args.iter().zip(&callee.params) {
                same(ty(*r)?, &p.ty)?;
            }
            Ok(())
        }
        Op::Return { src } => same(ty(*src)?, &f.return_type),
        Op::Trap { .. } => Ok(()),
        Op::Enum { dst, tag, values } => {
            let variants = enum_variants(module, ty(*dst)?)
                .ok_or_else(|| err("enum destination must have an enum type", span))?;
            let variant = variants
                .get(*tag as usize)
                .ok_or_else(|| err("enum tag out of bounds", span))?;
            require(
                variant.payload.len() == values.len(),
                "enum payload count mismatch",
            )?;
            for (ty_expected, src) in variant.payload.iter().zip(values) {
                same(ty(*src)?, ty_expected)?;
            }
            Ok(())
        }
        Op::EnumTag { dst, src } => {
            require(ty(*src)?.is_enum(), "enum tag source must be enum")?;
            same(ty(*dst)?, &T::int())
        }
        Op::EnumPayload {
            dst,
            src,
            tag,
            index,
        } => {
            let variants = enum_variants(module, ty(*src)?)
                .ok_or_else(|| err("enum payload source must be enum", span))?;
            let variant = variants
                .get(*tag as usize)
                .ok_or_else(|| err("enum tag out of bounds", span))?;
            let payload = variant
                .payload
                .get(*index as usize)
                .ok_or_else(|| err("enum payload index out of bounds", span))?;
            same(ty(*dst)?, payload)
        }
        Op::Struct { dst, values } => {
            let fields = struct_fields(module, ty(*dst)?)
                .ok_or_else(|| err("struct destination must have a struct type", span))?;
            require(fields.len() == values.len(), "struct field count mismatch")?;
            for (field, src) in fields.iter().zip(values) {
                same(ty(*src)?, &field.ty)?;
            }
            Ok(())
        }
        Op::Field { dst, base, field } | Op::ProjectField { dst, base, field } => {
            let fields = struct_fields(module, ty(*base)?)
                .ok_or_else(|| err("field base must have a struct type", span))?;
            let field = fields
                .get(*field as usize)
                .ok_or_else(|| err("struct field index out of bounds", span))?;
            same(ty(*dst)?, &field.ty)
        }
        Op::StoreField { base, field, value } => {
            let fields = struct_fields(module, ty(*base)?)
                .ok_or_else(|| err("store field base must have a struct type", span))?;
            let field = fields
                .get(*field as usize)
                .ok_or_else(|| err("struct field index out of bounds", span))?;
            same(ty(*value)?, &field.ty)
        }
        Op::PlaceNew { dst, src } => {
            let source = ty(*src)?;
            require(
                !matches!(source, T::Place(_)),
                "place source cannot be a place",
            )?;
            let expected = T::Place(Box::new(source.clone()));
            same(ty(*dst)?, &expected)
        }
        Op::LoadPlace { dst, place } => {
            let T::Place(inner) = ty(*place)? else {
                return Err(err("load place source must be a place", span));
            };
            same(ty(*dst)?, inner.as_ref())
        }
        Op::StorePlace { place, src } => {
            let T::Place(inner) = ty(*place)? else {
                return Err(err("store place target must be a place", span));
            };
            same(ty(*src)?, inner.as_ref())
        }
        Op::PlaceField { dst, base, field } => {
            let T::Place(inner) = ty(*base)? else {
                return Err(err("place field base must be a place", span));
            };
            let fields = struct_fields(module, inner.as_ref())
                .ok_or_else(|| err("place field base must reference a struct", span))?;
            let field = fields
                .get(*field as usize)
                .ok_or_else(|| err("struct field index out of bounds", span))?;
            same(ty(*dst)?, &T::Place(Box::new(field.ty.clone())))
        }
        Op::PlaceIndex { dst, base, index } => {
            let T::Place(inner) = ty(*base)? else {
                return Err(err("place index base must be a place", span));
            };
            let element = match inner.as_ref() {
                T::Array { element, .. } | T::List { element } | T::Slice { element } => element,
                _ => {
                    return Err(err(
                        "place index base must reference an array, List or slice",
                        span,
                    ));
                }
            };
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "place index must be integer",
            )?;
            same(ty(*dst)?, &T::Place(element.clone()))
        }
        Op::ProjectIndex { dst, base, index } => {
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("projected index base must be a collection", span))?;
            require(
                matches!(element, T::Array { .. }) || element.is_struct(),
                "projected index requires an aggregate element",
            )?;
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "projected index must be integer",
            )?;
            same(ty(*dst)?, element)
        }
        Op::Array { dst, values } => {
            let T::Array { element, len } = ty(*dst)? else {
                return Err(err("array destination must be array", span));
            };
            require(values.len() == *len, "array element count mismatch")?;
            for r in values {
                same(ty(*r)?, element)?;
            }
            Ok(())
        }
        Op::List { dst, values } => {
            let T::List { element } = ty(*dst)? else {
                return Err(err("list destination must be List", span));
            };

            for r in values {
                same(ty(*r)?, element)?;
            }
            Ok(())
        }
        Op::Push { dst, base, value } => {
            let T::List { element } = ty(*base)? else {
                return Err(err("push base must be List", span));
            };
            same(ty(*value)?, element)?;
            same(ty(*dst)?, &T::Unit)
        }
        Op::Clone { dst, src } => {
            require(
                ty(*src)?.element().is_some()
                    || matches!(ty(*src)?, T::Interface { .. } | T::Error)
                    || ty(*src)?.is_aggregate(),
                "clone requires a collection or interface",
            )?;
            same(ty(*dst)?, ty(*src)?)
        }
        Op::WeakNew { dst, src } => {
            let source = ty(*src)?;
            require(
                matches!(source, T::List { .. } | T::Slice { .. } | T::Function(_)),
                "weak source must be List, View or callable",
            )?;
            let T::Weak { target } = ty(*dst)? else {
                return Err(err("weak destination must be Weak", span));
            };
            require(target.as_ref() == source, "weak target type mismatch")?;
            Ok(())
        }
        Op::WeakGet { dst, src } => {
            let T::Weak { target } = ty(*src)? else {
                return Err(err("weak get source must be Weak", span));
            };
            same(ty(*dst)?, &T::Nullable(Box::new((**target).clone())))
        }
        Op::Snapshot { dst, src } => {
            let element = ty(*src)?
                .element()
                .ok_or_else(|| err("snapshot requires a collection", span))?;
            same(
                ty(*dst)?,
                &T::Slice {
                    element: Box::new(element.clone()),
                },
            )
        }
        Op::Index { dst, base, index } => {
            let element = if *ty(*base)? == T::String {
                &T::Char
            } else {
                ty(*base)?
                    .element()
                    .ok_or_else(|| err("index base must be array, slice or string", span))?
            };
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "index must be integer",
            )?;
            same(ty(*dst)?, element)
        }
        Op::StoreIndex { base, index, value } => {
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("store base must be array or slice", span))?;
            require(
                matches!(ty(*index)?, T::Int { .. }),
                "index must be integer",
            )?;
            same(ty(*value)?, element)
        }
        Op::Slice {
            dst,
            base,
            start,
            end,
            inclusive,
        } => {
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("slice base must be array or slice", span))?;
            require(
                matches!(ty(*dst)?, T::Slice { element: e } if e.as_ref() == element),
                "slice destination element type mismatch",
            )?;
            for r in start.iter().chain(end.iter()) {
                require(
                    matches!(ty(*r)?, T::Int { .. }),
                    "slice bounds must be integer",
                )?;
            }
            require(
                !*inclusive || end.is_some(),
                "inclusive slice requires an end",
            )
        }
        Op::Len { dst, base } => {
            require(
                ty(*base)?.element().is_some() || *ty(*base)? == T::String,
                "len base must be array, slice or string",
            )?;
            same(ty(*dst)?, &T::int())
        }
        Op::HostCall { dst, call, args } => {
            require(
                args.len() == call.contract().arity(),
                "host argument count mismatch",
            )?;
            let args = args
                .iter()
                .map(|r| ty(*r).cloned())
                .collect::<Result<Vec<_>, _>>()?;
            super::host::validate(*call, &args, ty(*dst)?).map_err(|message| err(message, span))
        }
        Op::CollectionMap {
            dst,
            base,
            callback,
        } => {
            let T::List { element: expected } = ty(*dst)? else {
                return Err(err("map destination must be List", span));
            };
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("map base must be a collection", span))?;
            let T::Function(signature) = ty(*callback)? else {
                return Err(err("map callback must be callable", span));
            };
            require(
                signature.params.len() == 1
                    && !signature.params[0].mutable
                    && &signature.params[0].ty == element,
                "map callback parameter type/ref mode must match element type",
            )?;
            same(expected.as_ref(), signature.return_type.as_ref())
        }
        Op::CollectionFilter {
            dst,
            base,
            callback,
        } => {
            let T::List { element: expected } = ty(*dst)? else {
                return Err(err("filter destination must be List", span));
            };
            let element = ty(*base)?
                .element()
                .ok_or_else(|| err("filter base must be a collection", span))?;
            let T::Function(signature) = ty(*callback)? else {
                return Err(err("filter callback must be callable", span));
            };
            require(
                signature.params.len() == 1
                    && !signature.params[0].mutable
                    && &signature.params[0].ty == element,
                "filter callback parameter type/ref mode must match element type",
            )?;
            require(
                signature.return_type.as_ref() == &T::Bool,
                "filter callback must return bool",
            )?;
            same(expected.as_ref(), element)
        }
        Op::Builtin { dst, builtin, args } => {
            // Validate bounds even for operands of wrong-arity builtins.
            for r in args {
                ty(*r)?;
            }
            let d = ty(*dst)?;
            let types = args
                .iter()
                .map(|r| ty(*r).cloned())
                .collect::<Result<Vec<_>, _>>()?;
            let result = builtin
                .result_type(&types)
                .map_err(|message| err(message, span))?;
            same(d, &result)
        }
    }
}

pub(crate) fn destination(op: &Op) -> Option<Register> {
    match op {
        Op::ErrorNew { dst, .. }
        | Op::ErrorMessage { dst, .. }
        | Op::ErrorMessageUpdate { dst, .. }
        | Op::ReadText { dst, .. }
        | Op::HostCall { dst, .. }
        | Op::MakeFunction { dst, .. }
        | Op::BindMethod { dst, .. }
        | Op::MakeClosure { dst, .. }
        | Op::TaskSpawn { dst, .. }
        | Op::TaskWait { dst, .. }
        | Op::CoerceCallable { dst, .. }
        | Op::CoerceInterface { dst, .. }
        | Op::CoerceInterfaceCollection { dst, .. }
        | Op::CallValue { dst, .. }
        | Op::CollectionMap { dst, .. }
        | Op::CollectionFilter { dst, .. }
        | Op::Constant { dst, .. }
        | Op::Copy { dst, .. }
        | Op::Alias { dst, .. }
        | Op::Wrap { dst, .. }
        | Op::Unwrap { dst, .. }
        | Op::UnwrapAlias { dst, .. }
        | Op::IsNull { dst, .. }
        | Op::Pop { dst, .. }
        | Op::Get { dst, .. }
        | Op::Unary { dst, .. }
        | Op::Binary { dst, .. }
        | Op::Cast { dst, .. }
        | Op::Call { dst, .. }
        | Op::MethodCall { dst, .. }
        | Op::InterfaceCall { dst, .. }
        | Op::BindInterfaceMethod { dst, .. }
        | Op::Array { dst, .. }
        | Op::Struct { dst, .. }
        | Op::Enum { dst, .. }
        | Op::EnumTag { dst, .. }
        | Op::EnumPayload { dst, .. }
        | Op::Field { dst, .. }
        | Op::ProjectField { dst, .. }
        | Op::ProjectIndex { dst, .. }
        | Op::PlaceNew { dst, .. }
        | Op::LoadPlace { dst, .. }
        | Op::PlaceField { dst, .. }
        | Op::PlaceIndex { dst, .. }
        | Op::List { dst, .. }
        | Op::Push { dst, .. }
        | Op::Clone { dst, .. }
        | Op::WeakNew { dst, .. }
        | Op::WeakGet { dst, .. }
        | Op::Snapshot { dst, .. }
        | Op::Index { dst, .. }
        | Op::Slice { dst, .. }
        | Op::Len { dst, .. }
        | Op::Builtin { dst, .. } => Some(*dst),
        _ => None,
    }
}
pub(crate) fn reads(op: &Op, mut visit: impl FnMut(Register)) {
    match op {
        Op::ErrorMessageUpdate { old, message, .. } => {
            visit(*old);
            visit(*message);
        }
        Op::ErrorNew { message: src, .. }
        | Op::ErrorMessage { src, .. }
        | Op::EnumTag { src, .. }
        | Op::EnumPayload { src, .. }
        | Op::ReadText { key: src, .. }
        | Op::Throw { src }
        | Op::Panic { src }
        | Op::CoerceCallable { src, .. }
        | Op::CoerceInterface { src, .. }
        | Op::CoerceInterfaceCollection { src, .. }
        | Op::Copy { src, .. }
        | Op::Alias { src, .. }
        | Op::Wrap { src, .. }
        | Op::Unwrap { src, .. }
        | Op::UnwrapAlias { src, .. }
        | Op::IsNull { src, .. }
        | Op::Unary { src, .. }
        | Op::Cast { src, .. }
        | Op::Return { src }
        | Op::Clone { src, .. }
        | Op::WeakNew { src, .. }
        | Op::WeakGet { src, .. }
        | Op::Snapshot { src, .. } => visit(*src),
        Op::TaskWait { task, .. } => visit(*task),
        Op::TaskSpawn { captures, .. } => {
            for r in captures {
                visit(*r);
            }
        }
        Op::BindMethod { receiver, .. } | Op::BindInterfaceMethod { receiver, .. } => {
            visit(*receiver)
        }
        Op::Binary { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        Op::Branch { condition, .. } => visit(*condition),
        Op::MethodCall { receiver, args, .. } => {
            visit(*receiver);
            for src in args {
                visit(*src);
            }
        }
        Op::InterfaceCall {
            receiver,
            dispatch,
            args,
            ..
        } => {
            visit(*receiver);
            visit(*dispatch);
            for src in args {
                visit(*src);
            }
        }
        Op::CallValue { callee, args, .. } => {
            visit(*callee);
            for src in args {
                visit(*src);
            }
        }
        Op::CollectionMap { base, callback, .. } | Op::CollectionFilter { base, callback, .. } => {
            visit(*base);
            visit(*callback);
        }
        Op::MakeClosure { captures: args, .. }
        | Op::Defer { captures: args, .. }
        | Op::Call { args, .. }
        | Op::Builtin { args, .. }
        | Op::HostCall { args, .. } => {
            for r in args {
                visit(*r);
            }
        }
        Op::Array { values, .. }
        | Op::List { values, .. }
        | Op::Struct { values, .. }
        | Op::Enum { values, .. } => {
            for r in values {
                visit(*r);
            }
        }
        Op::Push { base, value, .. } => {
            visit(*base);
            visit(*value);
        }
        Op::Index { base, index, .. }
        | Op::Get { base, index, .. }
        | Op::ProjectIndex { base, index, .. } => {
            visit(*base);
            visit(*index);
        }
        Op::Field { base, .. } | Op::ProjectField { base, .. } => visit(*base),
        Op::StoreField { base, value, .. } => {
            visit(*base);
            visit(*value);
        }
        Op::PlaceNew { src, .. } => visit(*src),
        Op::LoadPlace { place, .. } => visit(*place),
        Op::StorePlace { place, src } => {
            visit(*place);
            visit(*src);
        }
        Op::PlaceField { base, .. } => visit(*base),
        Op::PlaceIndex { base, index, .. } => {
            visit(*base);
            visit(*index);
        }
        Op::StoreIndex { base, index, value } => {
            visit(*base);
            visit(*index);
            visit(*value);
        }
        Op::Slice {
            base, start, end, ..
        } => {
            visit(*base);
            for r in start.iter().chain(end.iter()) {
                visit(*r);
            }
        }
        Op::Len { base, .. } | Op::Pop { base, .. } => visit(*base),
        _ => {}
    }
}
fn initialization(
    f: &Function,
    flow: &[Vec<super::control::Edge>],
    work: &mut usize,
) -> Result<(), Diagnostic> {
    if f.code.is_empty() {
        return Err(err("reachable function falls off empty code", f.span));
    }
    let words = f.registers.len().div_ceil(64);
    let matrix = words
        .checked_mul(f.code.len())
        .ok_or_else(|| err("CFG size overflow", f.span))?;
    if matrix > MAX_CFG_WORDS {
        return Err(err(
            "CFG initialization matrix exceeds 32 MiB limit",
            f.span,
        ));
    }
    let mut input: Vec<Option<Vec<u64>>> = vec![None; f.code.len()];
    let mut entry = vec![0u64; words];
    for r in 0..f.params.len() {
        entry[r / 64] |= 1u64 << (r % 64);
    }
    input[0] = Some(entry);
    let mut queue = VecDeque::from([0usize]);
    let mut queued = vec![false; f.code.len()];
    queued[0] = true;
    while let Some(pc) = queue.pop_front() {
        queued[pc] = false;
        bound(
            work,
            words.max(1),
            MAX_CFG_WORK,
            "CFG analysis work",
            f.span,
        )?;
        // Every queued instruction has an incoming state.
        let Some(state) = input[pc].clone() else {
            return Err(err("invalid CFG state", f.span));
        };
        let mut output = state.clone();
        if let Some(r) = destination(&f.code[pc].op) {
            output[r as usize / 64] |= 1u64 << (r % 64);
        }
        if let Op::Drop { src } = f.code[pc].op {
            output[src as usize / 64] &= !(1u64 << (src % 64));
        }
        for edge in &flow[pc] {
            let successor = edge.target;
            let mut output = if edge.error.is_some() {
                state.clone()
            } else {
                output.clone()
            };
            for &scope in &edge.clear {
                if let Op::ScopeEnter { owned, .. } = &f.code[scope].op {
                    bound(work, owned.len(), MAX_CFG_WORK, "CFG owner work", f.span)?;
                    for &r in owned {
                        output[r as usize / 64] &= !(1u64 << (r % 64));
                    }
                }
            }
            if let Some(r) = edge.error {
                output[r as usize / 64] |= 1u64 << (r % 64);
            }
            if successor >= f.code.len() {
                return Err(err(
                    "reachable code falls off end without return",
                    f.code[pc].span,
                ));
            }
            let slot = &mut input[successor];
            let changed = if slot.is_none() {
                *slot = Some(output);
                true
            } else {
                let old = slot.as_mut().expect("initialized CFG state");
                let mut changed = false;
                for (a, b) in old.iter_mut().zip(&output) {
                    let next = *a & *b;
                    changed |= next != *a;
                    *a = next;
                }
                changed
            };
            if changed && !queued[successor] {
                queued[successor] = true;
                queue.push_back(successor);
            }
        }
    }
    for (pc, state) in input.iter().enumerate() {
        if let Some(state) = state {
            let mut missing = None;
            reads(&f.code[pc].op, |r| {
                if state[r as usize / 64] & (1u64 << (r % 64)) == 0 {
                    missing = Some(r);
                }
            });
            if let Some(r) = missing {
                return Err(err(
                    format!("register {r} read before initialization at instruction {pc}"),
                    f.code[pc].span,
                ));
            }
        }
    }
    Ok(())
}
