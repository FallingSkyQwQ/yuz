//! Lower the reachable first-order subset to typed register bytecode.
//! Unsupported is safe for fallback; Invalid identifies malformed compiler state.
use super::ir::{
    self, Builtin, Constant, Instruction, InterfaceCandidate, LowerError, Op, Register, ValueType,
};
use crate::ast::{self, BinaryOp, Expr, ExprKind, Span, Stmt, StmtKind, Type, UnaryOp};
use crate::hir::{BindingId, BindingMode, CaptureMode, Resolution, SymbolId};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;
use std::rc::Rc;
type Result<T> = std::result::Result<T, LowerError>;

pub fn lower(program: &ast::Program, entry: &str) -> Result<ir::Module> {
    let checked = crate::check::checked(program.clone()).map_err(LowerError::Invalid)?;
    lower_checked(&checked, entry)
}
/// Consume the checker's immutable semantic snapshot instead of checking again.
pub fn lower_checked(checked: &crate::hir::CheckedProgram, entry: &str) -> Result<ir::Module> {
    lower_inner(checked.program(), checked.semantics(), true, entry)
}
/// Low-level compiler regression hook for trusted AST fixtures that deliberately
/// bypass conservative frontend flow checks. Never used by CLI/package execution.
#[doc(hidden)]
pub fn lower_unchecked(program: &ast::Program, entry: &str) -> Result<ir::Module> {
    let mut program = program.clone();
    crate::hir::identify(&mut program).map_err(LowerError::Invalid)?;
    let semantics =
        crate::hir::SemanticModel::declarations(&program).map_err(LowerError::Invalid)?;
    lower_inner(&program, &semantics, false, entry)
}
fn lower_inner<'a>(
    program: &'a ast::Program,
    semantics: &'a crate::hir::SemanticModel,
    checked: bool,
    entry: &str,
) -> Result<ir::Module> {
    let mut captured_place_bindings = BTreeSet::new();
    for closure in semantics.closures.values() {
        for capture in &closure.captures {
            if matches!(
                capture.mode,
                CaptureMode::SharedCell | CaptureMode::Borrowed
            ) {
                captured_place_bindings.insert(capture.binding);
            }
        }
    }
    let mut cx = Context {
        semantics,
        checked,
        active_symbol: None,
        instance_symbols: Vec::new(),
        active_bindings: BTreeMap::new(),
        instance_bindings: Vec::new(),
        declarations: BTreeMap::new(),
        unsupported_names: BTreeSet::new(),
        aliases: BTreeMap::new(),
        ids: BTreeMap::new(),
        pending: Vec::new(),
        signatures: Vec::new(),
        instance_closures: Vec::new(),
        closure_ids: BTreeMap::new(),
        captured_place_bindings,
        interfaces: BTreeMap::new(),
        implementation_templates: Vec::new(),
        interface_concrete: BTreeMap::new(),
        interface_fixups: Vec::new(),
        active_function: 0,
        layout_lowering: RefCell::new(LayoutLowering::default()),
    };
    for item in &program.items {
        match item {
            ast::Item::Function(f) => {
                if cx
                    .declarations
                    .insert(f.name.clone(), Declaration::Borrowed(f))
                    .is_some()
                {
                    return Err(LowerError::invalid(
                        format!("duplicate function `{}`", f.name),
                        f.span,
                    ));
                }
            }
            ast::Item::Use(u) => {
                let last = u
                    .path
                    .last()
                    .ok_or_else(|| LowerError::invalid("empty import", u.span))?;
                let alias = u.alias.as_ref().unwrap_or(last);
                if cx.aliases.insert(alias.clone(), u.path.clone()).is_some() {
                    return Err(LowerError::invalid(
                        format!("duplicate import `{alias}`"),
                        u.span,
                    ));
                }
            }
            ast::Item::Struct(s) => {
                cx.unsupported_names.insert(s.name.clone());
            }
            ast::Item::Enum(e) => {
                cx.unsupported_names.insert(e.name.clone());
            }
            ast::Item::Interface(i) => {
                cx.unsupported_names.insert(i.name.clone());
                cx.interfaces.insert(i.name.clone(), i);
            }
            ast::Item::Impl(owner) => {
                let Type::Named(name, _) = &owner.target else {
                    continue;
                };
                if let Some(interface) = &owner.interface {
                    cx.implementation_templates.push(ImplementationTemplate {
                        target: owner.target.clone(),
                        interface: interface.clone(),
                        generics: owner.generics.clone(),
                    });
                }
                for source in &owner.methods {
                    let mut method = source.clone();
                    method.name = format!("{name}::{}", source.name);
                    method.generics.splice(0..0, owner.generics.clone());
                    if method.params.first().is_some_and(|p| p.name == "this") {
                        method.params[0].ty = owner.target.clone();
                    }
                    cx.declarations
                        .insert(method.name.clone(), Declaration::Owned(Rc::new(method)));
                }
            }
        }
    }
    let entry_id = cx.function(entry, Span::default())?;
    if !cx.signatures[entry_id as usize].params.is_empty() {
        let span = cx.pending[entry_id as usize]
            .as_ref()
            .map(|f| f.span)
            .unwrap_or_default();
        return Err(LowerError::invalid(
            "bytecode entry must have no parameters",
            span,
        ));
    }
    let mut functions = Vec::new();
    loop {
        while functions.len() < cx.pending.len() {
            let id = functions.len();
            let source = cx.pending[id]
                .take()
                .ok_or_else(|| LowerError::invalid("missing pending function", Span::default()))?;
            let signature = cx.signatures[id].clone();
            let closure = cx.instance_closures[id].take();
            cx.active_bindings = std::mem::take(&mut cx.instance_bindings[id]);
            cx.active_symbol = cx.instance_symbols[id];
            cx.active_function = ir::FunctionId::try_from(id)
                .map_err(|_| LowerError::invalid("function ID overflow", Span::default()))?;
            functions.push(Builder::new(&mut cx, &source, signature, closure)?.build(&source)?);
        }
        let before_pending = cx.pending.len();
        let fixups = cx.interface_fixups.clone();
        let mut patches = BTreeMap::new();
        for fixup in &fixups {
            let candidates = cx.resolve_interface_fixup(fixup)?;
            patches.insert((fixup.function, fixup.instruction), candidates);
        }
        if cx.pending.len() > before_pending {
            continue;
        }
        for ((function, instruction), candidates) in patches {
            let function = functions.get_mut(function as usize).ok_or_else(|| {
                LowerError::invalid("interface fixup function out of bounds", Span::default())
            })?;
            let instruction = function.code.get_mut(instruction).ok_or_else(|| {
                LowerError::invalid("interface fixup instruction out of bounds", function.span)
            })?;
            match &mut instruction.op {
                Op::InterfaceCall {
                    candidates: slot, ..
                }
                | Op::BindInterfaceMethod {
                    candidates: slot, ..
                } => *slot = candidates,
                _ => {
                    return Err(LowerError::invalid(
                        "interface fixup target mismatch",
                        instruction.span,
                    ));
                }
            }
        }
        break;
    }
    let layouts = cx
        .layout_lowering
        .borrow()
        .definitions
        .iter()
        .map(|definition| {
            definition
                .as_ref()
                .map(|definition| (**definition).clone())
                .ok_or_else(|| {
                    LowerError::invalid(
                        "incomplete recursive aggregate layout table",
                        Span::default(),
                    )
                })
        })
        .collect::<Result<Vec<_>>>()?;
    let mut module = ir::Module {
        version: ir::FORMAT_VERSION,
        entry: entry_id,
        functions,
        layouts,
    };
    super::lifetime::optimize(&mut module).map_err(LowerError::Invalid)?;
    Ok(module)
}
#[derive(Clone)]
struct Signature {
    receiver: bool,
    params: Vec<ValueType>,
    ret: ValueType,
}
#[derive(Clone)]
struct ClosureCaptureInfo {
    binding: BindingId,
    payload: ValueType,
    mutable: bool,
}
#[derive(Clone)]
struct ClosureInfo {
    params: Vec<BindingId>,
    captures: Vec<ClosureCaptureInfo>,
}
#[derive(Clone)]
enum Declaration<'a> {
    Borrowed(&'a ast::Function),
    Owned(Rc<ast::Function>),
}
impl Deref for Declaration<'_> {
    type Target = ast::Function;
    fn deref(&self) -> &ast::Function {
        match self {
            Self::Borrowed(function) => *function,
            Self::Owned(function) => &**function,
        }
    }
}
enum PendingFunction<'a> {
    Borrowed(&'a ast::Function),
    Owned(ast::Function),
}
impl Deref for PendingFunction<'_> {
    type Target = ast::Function;
    fn deref(&self) -> &ast::Function {
        match self {
            Self::Borrowed(function) => *function,
            Self::Owned(function) => function,
        }
    }
}
#[derive(Clone)]
struct ImplementationTemplate {
    target: Type,
    interface: Type,
    generics: Vec<ast::GenericParam>,
}
#[derive(Clone)]
enum InterfaceFixupKind {
    Call {
        interface_ty: ValueType,
        method_name: String,
        method_args: Vec<Type>,
    },
    Bind {
        receiver_ty: ValueType,
        method_name: String,
        expected_function: ValueType,
    },
}
#[derive(Clone)]
struct InterfaceFixup {
    function: ir::FunctionId,
    instruction: usize,
    kind: InterfaceFixupKind,
    span: Span,
}
type NominalKey = (u32, Vec<ValueType>);
const MAX_LAYOUT_DEFINITIONS: usize = 16_384;
struct ConvertingLayout {
    key: NominalKey,
    /// Whether this nominal frame is a struct (enums act as indirect tagged
    /// payload tables for recursion-size purposes).
    is_struct: bool,
    /// Whether the edge entering this nominal frame crosses managed/indirect
    /// storage relative to its parent frame.
    indirect: bool,
}
enum NominalBody {
    Struct(Vec<ir::StructField>),
    Enum(Vec<ir::EnumVariant>),
}
#[derive(Default)]
struct LayoutLowering {
    stack: Vec<ConvertingLayout>,
    cyclic: BTreeSet<NominalKey>,
    ids: BTreeMap<NominalKey, u32>,
    definitions: Vec<Option<Rc<ir::LayoutDefinition>>>,
    cache: BTreeMap<NominalKey, ValueType>,
}
struct Context<'a> {
    checked: bool,
    active_symbol: Option<SymbolId>,
    instance_symbols: Vec<Option<SymbolId>>,
    semantics: &'a crate::hir::SemanticModel,
    active_bindings: BTreeMap<String, Type>,
    instance_bindings: Vec<BTreeMap<String, Type>>,
    declarations: BTreeMap<String, Declaration<'a>>,
    unsupported_names: BTreeSet<String>,
    aliases: BTreeMap<String, Vec<String>>,
    ids: BTreeMap<(crate::hir::SymbolId, Vec<Type>), ir::FunctionId>,
    pending: Vec<Option<PendingFunction<'a>>>,
    signatures: Vec<Signature>,
    instance_closures: Vec<Option<ClosureInfo>>,
    closure_ids: BTreeMap<(u32, Vec<(String, Type)>), ir::FunctionId>,
    captured_place_bindings: BTreeSet<BindingId>,
    interfaces: BTreeMap<String, &'a ast::InterfaceDef>,
    implementation_templates: Vec<ImplementationTemplate>,
    interface_concrete: BTreeMap<ValueType, BTreeSet<ValueType>>,
    interface_fixups: Vec<InterfaceFixup>,
    active_function: ir::FunctionId,
    layout_lowering: RefCell<LayoutLowering>,
}
impl<'a> Context<'a> {
    fn function(&mut self, name: &str, span: Span) -> Result<ir::FunctionId> {
        self.instance(name, &BTreeMap::new(), span)
    }
    fn instance(
        &mut self,
        name: &str,
        bindings: &BTreeMap<String, Type>,
        span: Span,
    ) -> Result<ir::FunctionId> {
        let key = if bindings.is_empty() {
            name.to_owned()
        } else {
            format!("{name}${bindings:?}")
        };
        let declaration = self
            .declarations
            .get(name)
            .ok_or_else(|| LowerError::invalid(format!("unknown function `{name}`"), span))?;
        if declaration
            .generics
            .iter()
            .any(|g| !bindings.contains_key(&g.name))
        {
            return Err(LowerError::unsupported(
                "generic function needs concrete type arguments for bytecode",
                declaration.span,
            ));
        }
        let symbol = self
            .semantics
            .symbol(name)
            .ok_or_else(|| LowerError::invalid("function has no checked symbol", span))?;
        let identity = (
            symbol,
            declaration
                .generics
                .iter()
                .map(|g| bindings[&g.name].clone())
                .collect(),
        );
        if let Some(id) = self.ids.get(&identity) {
            return Ok(*id);
        }
        let method = self.semantics.methods.get(&symbol);
        let receiver = method.is_some_and(|m| m.receiver);
        let mut specialized = bindings.clone();
        if let Some(method) = method {
            specialized.insert(
                "Self".into(),
                super::specialize::ty(&method.target, bindings),
            );
        }
        // Non-generic free functions need no rewrite; borrow the checked AST
        // straight through instead of cloning the whole body per instance.
        let borrowed =
            if bindings.is_empty() && method.is_none() && declaration.name.as_str() == name {
                match declaration {
                    Declaration::Borrowed(function) => Some(*function),
                    Declaration::Owned(_) => None,
                }
            } else {
                None
            };
        let mut owned = if borrowed.is_some() {
            None
        } else {
            let mut function = super::specialize::function(declaration, &specialized);
            function.name = key.clone();
            Some(function)
        };
        let function = borrowed
            .as_ref()
            .copied()
            .or_else(|| owned.as_ref())
            .expect("pending function source");
        let mut params = Vec::new();
        for (index, p) in function.params.iter().enumerate() {
            let ty = self.value_type(&p.ty, p.span)?;
            if (receiver && index == 0) || p.mutable {
                params.push(ValueType::Place(Box::new(ty)));
            } else {
                params.push(ty);
            }
        }
        let ret = self.value_type(&function.return_type, function.span)?;
        let id = ir::FunctionId::try_from(self.pending.len())
            .map_err(|_| LowerError::invalid("function ID overflow", span))?;
        let source = match borrowed {
            Some(function) => PendingFunction::Borrowed(function),
            None => PendingFunction::Owned(owned.take().expect("owned pending function")),
        };
        self.ids.insert(identity, id);
        self.instance_symbols.push(Some(symbol));
        self.instance_bindings.push(specialized);
        self.pending.push(Some(source));
        self.signatures.push(Signature {
            receiver,
            params,
            ret,
        });
        self.instance_closures.push(None);
        Ok(id)
    }
    fn closure_instance(
        &mut self,
        node: ast::NodeId,
        params: Vec<ast::Parameter>,
        body: Vec<ast::Stmt>,
        span: Span,
        callable: &ir::CallableType,
        closure_params: Vec<BindingId>,
        captures: Vec<ClosureCaptureInfo>,
    ) -> Result<ir::FunctionId> {
        let key = (
            node.0,
            self.active_bindings
                .iter()
                .map(|(name, ty)| (name.clone(), ty.clone()))
                .collect::<Vec<_>>(),
        );
        if let Some(id) = self.closure_ids.get(&key) {
            return Ok(*id);
        }
        let id = ir::FunctionId::try_from(self.pending.len())
            .map_err(|_| LowerError::invalid("function ID overflow", span))?;
        if params.len() != callable.params.len() {
            return Err(LowerError::invalid(
                "closure parameter count mismatch",
                span,
            ));
        }
        let mut synthetic_params = Vec::with_capacity(params.len());
        for (parameter, signature) in params.into_iter().zip(&callable.params) {
            if parameter.mutable != signature.mutable {
                return Err(LowerError::invalid(
                    "closure parameter ref mode mismatch",
                    parameter.span,
                ));
            }
            synthetic_params.push(ast::Parameter {
                name: parameter.name,
                ty: source_type(&signature.ty),
                mutable: parameter.mutable,
                span: parameter.span,
            });
        }
        let mut signature_params = Vec::new();
        for parameter in &callable.params {
            signature_params.push(if parameter.mutable {
                ValueType::Place(Box::new(parameter.ty.clone()))
            } else {
                parameter.ty.clone()
            });
        }
        for capture in &captures {
            signature_params.push(ValueType::Place(Box::new(capture.payload.clone())));
        }
        let name = format!("<closure@{}:{}>", node.0, id);
        let synthetic = ast::Function {
            name,
            public: false,
            generics: Vec::new(),
            params: synthetic_params,
            return_type: source_type(callable.return_type.as_ref()),
            throws: callable.throws,
            body,
            span,
        };
        let ret = callable.return_type.as_ref().clone();
        self.pending.push(Some(PendingFunction::Owned(synthetic)));
        self.signatures.push(Signature {
            receiver: false,
            params: signature_params,
            ret,
        });
        self.instance_closures.push(Some(ClosureInfo {
            params: closure_params,
            captures,
        }));
        self.instance_bindings.push(self.active_bindings.clone());
        self.instance_symbols.push(None);
        self.closure_ids.insert(key, id);
        Ok(id)
    }
    fn value_type(&self, ty: &Type, span: Span) -> Result<ValueType> {
        self.convert_type(ty, span, 0, false, false)
    }
    fn mark_cyclic_layouts(&self, start: usize, end: usize, span: Span) -> Result<()> {
        let keys: Vec<NominalKey> = {
            let state = self.layout_lowering.borrow();
            state.stack[start..end]
                .iter()
                .map(|frame| frame.key.clone())
                .collect()
        };
        let mut state = self.layout_lowering.borrow_mut();
        for key in keys {
            state.cyclic.insert(key.clone());
            if !state.ids.contains_key(&key) {
                if state.definitions.len() >= MAX_LAYOUT_DEFINITIONS {
                    return Err(LowerError::unsupported(
                        "recursive aggregate layout table exceeds limit",
                        span,
                    ));
                }
                let id = u32::try_from(state.definitions.len())
                    .map_err(|_| LowerError::unsupported("layout ID overflow", span))?;
                state.ids.insert(key, id);
                state.definitions.push(None);
            }
        }
        Ok(())
    }
    fn layout_ref(
        &self,
        key: &NominalKey,
        symbol: u32,
        name: &str,
        arguments: Vec<ValueType>,
        is_struct: bool,
        span: Span,
    ) -> Result<ValueType> {
        let state = self.layout_lowering.borrow();
        let id = *state
            .ids
            .get(key)
            .ok_or_else(|| LowerError::invalid("cyclic aggregate has no layout ID", span))?;
        Ok(if is_struct {
            ValueType::StructRef {
                id,
                symbol,
                name: name.to_owned(),
                arguments,
            }
        } else {
            ValueType::EnumRef {
                id,
                symbol,
                name: name.to_owned(),
                arguments,
            }
        })
    }
    fn convert_type(
        &self,
        ty: &Type,
        span: Span,
        depth: usize,
        indirect: bool,
        type_argument: bool,
    ) -> Result<ValueType> {
        // Reuse the existing verifier's host-recursive type safety boundary.
        if depth > super::verify::MAX_TYPE_DEPTH {
            return Err(LowerError::unsupported(
                "VM structural type safety depth exceeded",
                span,
            ));
        }
        Ok(match ty {
            Type::Nullable(t) => ValueType::Nullable(Box::new(self.convert_type(
                t,
                span,
                depth + 1,
                true,
                type_argument,
            )?)),
            Type::Function(function) => ValueType::Function(ir::CallableType {
                params: function
                    .params
                    .iter()
                    .map(|parameter| {
                        Ok(ir::CallableParameter {
                            ty: self.convert_type(
                                &parameter.ty,
                                span,
                                depth + 1,
                                true,
                                type_argument,
                            )?,
                            mutable: parameter.mutable,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?,
                return_type: Box::new(self.convert_type(
                    &function.return_type,
                    span,
                    depth + 1,
                    true,
                    type_argument,
                )?),
                throws: function.throws,
            }),
            Type::Slice(t) => ValueType::Slice {
                element: Box::new(self.convert_type(t, span, depth + 1, true, type_argument)?),
            },
            Type::Array(t, len) => ValueType::Array {
                element: Box::new(self.convert_type(t, span, depth + 1, true, type_argument)?),
                len: *len,
            },
            Type::Named(n, args) if n == "List" && args.len() == 1 => ValueType::List {
                element: Box::new(self.convert_type(
                    &args[0],
                    span,
                    depth + 1,
                    true,
                    type_argument,
                )?),
            },
            Type::Named(n, args) if n == "Task" || n == "__taskThrows" => {
                if args.len() != 1 {
                    return Err(LowerError::invalid(
                        "Task requires exactly one type argument",
                        span,
                    ));
                }
                ValueType::Task {
                    result: Box::new(self.convert_type(
                        &args[0],
                        span,
                        depth + 1,
                        true,
                        type_argument,
                    )?),
                    throws: n == "__taskThrows",
                }
            }
            Type::Named(n, args) if n == "Weak" => {
                if args.len() != 1 {
                    return Err(LowerError::invalid(
                        "Weak requires exactly one type argument",
                        span,
                    ));
                }
                let target = match &args[0] {
                    Type::Function(_) => {
                        self.convert_type(&args[0], span, depth + 1, true, type_argument)?
                    }
                    Type::Slice(_) => {
                        self.convert_type(&args[0], span, depth + 1, true, type_argument)?
                    }
                    Type::Named(name, _) if name == "List" => {
                        self.convert_type(&args[0], span, depth + 1, true, type_argument)?
                    }
                    _ => {
                        return Err(LowerError::unsupported(
                            "Weak target requires List, View or Closure in bytecode",
                            span,
                        ));
                    }
                };
                ValueType::Weak {
                    target: Box::new(target),
                }
            }
            Type::Named(n, args) if self.resolve_interface_name(n).is_some() => {
                let interface_name = self
                    .resolve_interface_name(n)
                    .expect("checked interface name");
                let declaration = self
                    .interfaces
                    .get(&interface_name)
                    .copied()
                    .ok_or_else(|| LowerError::unsupported("type has no VM layout", span))?;
                if args.len() != declaration.generics.len() {
                    return Err(LowerError::invalid(
                        "checked interface type argument count mismatch",
                        span,
                    ));
                }
                let symbol = self
                    .semantics
                    .type_symbol(&interface_name)
                    .or_else(|| self.semantics.type_symbol(n))
                    .ok_or_else(|| {
                        LowerError::unsupported("interface has no checked symbol", span)
                    })?;
                let arguments = args
                    .iter()
                    .map(|arg| self.convert_type(arg, span, depth + 1, indirect, true))
                    .collect::<Result<Vec<_>>>()?;
                ValueType::Interface {
                    symbol: symbol.0,
                    name: interface_name,
                    arguments,
                }
            }
            Type::Named(n, args) if value_type(ty, span).is_err() => {
                let symbol = self
                    .semantics
                    .type_symbol(n)
                    .ok_or_else(|| LowerError::unsupported("type has no VM layout", span))?;
                let structure = self.semantics.structs.get(&symbol);
                let enumeration = self.semantics.enums.get(&symbol);
                let (name, generics) = if let Some(declaration) = structure {
                    (&declaration.name, &declaration.generics)
                } else if let Some(declaration) = enumeration {
                    (&declaration.name, &declaration.generics)
                } else {
                    return Err(LowerError::unsupported(
                        "type has no aggregate VM layout",
                        span,
                    ));
                };
                if args.len() != generics.len() {
                    return Err(LowerError::invalid(
                        "checked aggregate type argument count mismatch",
                        span,
                    ));
                }
                let is_struct = structure.is_some();
                let arguments = args
                    .iter()
                    .map(|arg| self.convert_type(arg, span, depth + 1, indirect, true))
                    .collect::<Result<Vec<_>>>()?;
                let key: NominalKey = (symbol.0, arguments.clone());
                if let Some(cached) = self.layout_lowering.borrow().cache.get(&key).cloned() {
                    return Ok(cached);
                }
                let position = self
                    .layout_lowering
                    .borrow()
                    .stack
                    .iter()
                    .position(|frame| frame.key == key);
                if let Some(index) = position {
                    if type_argument {
                        self.mark_cyclic_layouts(index, index + 1, span)?;
                    } else {
                        let has_indirect = {
                            let state = self.layout_lowering.borrow();
                            let path_indirect =
                                state.stack[index + 1..].iter().any(|frame| frame.indirect);
                            let enum_in_cycle = !is_struct
                                || state.stack[index..].iter().any(|frame| !frame.is_struct);
                            indirect || path_indirect || enum_in_cycle
                        };
                        if !has_indirect {
                            return Err(LowerError::unsupported(
                                "recursive aggregate layout embeds itself by value without indirection",
                                span,
                            ));
                        }
                        let end = self.layout_lowering.borrow().stack.len();
                        self.mark_cyclic_layouts(index, end, span)?;
                    }
                    return self.layout_ref(&key, symbol.0, name, arguments, is_struct, span);
                }
                {
                    let mut state = self.layout_lowering.borrow_mut();
                    if state.definitions.len() >= MAX_LAYOUT_DEFINITIONS {
                        return Err(LowerError::unsupported(
                            "recursive aggregate layout table exceeds limit",
                            span,
                        ));
                    }
                    state.stack.push(ConvertingLayout {
                        key: key.clone(),
                        is_struct,
                        indirect,
                    });
                }
                let body = (|| -> Result<NominalBody> {
                    let mut bindings: BTreeMap<_, _> = generics
                        .iter()
                        .cloned()
                        .zip(arguments.iter().map(source_type))
                        .collect();
                    bindings.insert("Self".into(), ty.clone());
                    if let Some(declaration) = structure {
                        let fields = declaration
                            .fields
                            .iter()
                            .map(|field| {
                                Ok(ir::StructField {
                                    name: field.name.clone(),
                                    ty: self.convert_type(
                                        &super::specialize::ty(&field.ty, &bindings),
                                        span,
                                        depth + 1,
                                        false,
                                        false,
                                    )?,
                                })
                            })
                            .collect::<Result<Vec<_>>>()?;
                        Ok(NominalBody::Struct(fields))
                    } else {
                        let declaration = enumeration.expect("selected enum declaration");
                        let variants = declaration
                            .variants
                            .iter()
                            .map(|variant| {
                                let payload = variant
                                    .payload
                                    .iter()
                                    .map(|ty| {
                                        self.convert_type(
                                            &super::specialize::ty(ty, &bindings),
                                            span,
                                            depth + 1,
                                            false,
                                            false,
                                        )
                                    })
                                    .collect::<Result<Vec<_>>>()?;
                                Ok(ir::EnumVariant {
                                    name: variant.name.clone(),
                                    payload,
                                })
                            })
                            .collect::<Result<Vec<_>>>()?;
                        Ok(NominalBody::Enum(variants))
                    }
                })();
                let popped = self.layout_lowering.borrow_mut().stack.pop();
                debug_assert!(
                    popped.as_ref().is_some_and(|frame| frame.key == key),
                    "layout conversion stack mismatch"
                );
                let body = body?;
                let cyclic = self.layout_lowering.borrow().cyclic.contains(&key);
                if cyclic {
                    let layout = match body {
                        NominalBody::Struct(fields) => ir::LayoutDefinition::Struct {
                            symbol: symbol.0,
                            name: name.clone(),
                            arguments: arguments.clone(),
                            fields,
                        },
                        NominalBody::Enum(variants) => ir::LayoutDefinition::Enum {
                            symbol: symbol.0,
                            name: name.clone(),
                            arguments: arguments.clone(),
                            variants,
                        },
                    };
                    let reference =
                        self.layout_ref(&key, symbol.0, name, arguments, is_struct, span)?;
                    let id;
                    {
                        let mut state = self.layout_lowering.borrow_mut();
                        id = *state.ids.get(&key).ok_or_else(|| {
                            LowerError::invalid("cyclic aggregate has no layout ID", span)
                        })?;
                        if state.definitions[id as usize].is_none() {
                            state.definitions[id as usize] = Some(Rc::new(layout));
                        }
                        state.cache.insert(key, reference.clone());
                    }
                    let _ = id;
                    reference
                } else {
                    let inline = match body {
                        NominalBody::Struct(fields) => ValueType::Struct {
                            symbol: symbol.0,
                            name: name.clone(),
                            arguments,
                            fields,
                        },
                        NominalBody::Enum(variants) => ValueType::Enum {
                            symbol: symbol.0,
                            name: name.clone(),
                            arguments,
                            variants,
                        },
                    };
                    self.layout_lowering
                        .borrow_mut()
                        .cache
                        .insert(key, inline.clone());
                    inline
                }
            }
            _ => value_type(ty, span)?,
        })
    }
    fn lowered_layout(&self, id: u32) -> Option<Rc<ir::LayoutDefinition>> {
        self.layout_lowering
            .borrow()
            .definitions
            .get(id as usize)
            .and_then(Option::as_ref)
            .cloned()
    }
    fn struct_definition(&self, ty: &ValueType) -> Option<(u32, Vec<ir::StructField>)> {
        match ty {
            ValueType::Struct { symbol, fields, .. } => Some((*symbol, fields.to_vec())),
            ValueType::StructRef { id, symbol, .. } => {
                let definition = self.lowered_layout(*id)?;
                match &*definition {
                    ir::LayoutDefinition::Struct {
                        symbol: table_symbol,
                        fields,
                        ..
                    } if table_symbol == symbol => Some((*symbol, fields.to_vec())),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn enum_definition(&self, ty: &ValueType) -> Option<(u32, Vec<ir::EnumVariant>)> {
        match ty {
            ValueType::Enum {
                symbol, variants, ..
            } => Some((*symbol, variants.to_vec())),
            ValueType::EnumRef { id, symbol, .. } => {
                let definition = self.lowered_layout(*id)?;
                match &*definition {
                    ir::LayoutDefinition::Enum {
                        symbol: table_symbol,
                        variants,
                        ..
                    } if table_symbol == symbol => Some((*symbol, variants.to_vec())),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn struct_field_type(&self, ty: &ValueType, index: usize) -> Option<ValueType> {
        match ty {
            ValueType::Struct { fields, .. } => fields.get(index).map(|field| field.ty.clone()),
            ValueType::StructRef { id, symbol, .. } => {
                let definition = self.lowered_layout(*id)?;
                match &*definition {
                    ir::LayoutDefinition::Struct {
                        symbol: table_symbol,
                        fields,
                        ..
                    } if table_symbol == symbol => fields.get(index).map(|field| field.ty.clone()),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn canonical(&self, path: &[String]) -> String {
        let mut expanded = path.to_vec();
        if let Some(alias) = path.first().and_then(|first| self.aliases.get(first)) {
            expanded = alias
                .iter()
                .cloned()
                .chain(path.iter().skip(1).cloned())
                .collect();
        }
        let name = expanded.join("::");
        name.strip_prefix("std::").unwrap_or(&name).to_owned()
    }
    fn resolve_interface_name(&self, name: &str) -> Option<String> {
        if self.interfaces.contains_key(name) {
            return Some(name.to_owned());
        }
        let path: Vec<String> = name.split("::").map(str::to_owned).collect();
        let canonical = self.canonical(&path);
        self.interfaces
            .contains_key(&canonical)
            .then_some(canonical)
    }
    fn interface_ref(&self, name: &str) -> Option<&'a ast::InterfaceDef> {
        let key = self.resolve_interface_name(name)?;
        self.interfaces.get(&key).copied()
    }
    fn record_interface_coercion(&mut self, source: &ValueType, target: &ValueType) {
        match (source, target) {
            (ValueType::Nullable(source), ValueType::Nullable(target)) => {
                self.record_interface_coercion(source, target)
            }
            (source, ValueType::Interface { .. }) if source.is_aggregate() => {
                self.interface_concrete
                    .entry(target.clone())
                    .or_default()
                    .insert(source.clone());
            }
            _ => {}
        }
    }
    fn concrete_types_for_interface(
        &self,
        iface: &ValueType,
        span: Span,
    ) -> Result<BTreeSet<ValueType>> {
        let ValueType::Interface { .. } = iface else {
            return Err(LowerError::invalid(
                "interface implementation lookup requires interface type",
                span,
            ));
        };
        let mut types = self
            .interface_concrete
            .get(iface)
            .cloned()
            .unwrap_or_default();
        let iface_ast = source_type(iface);
        for template in &self.implementation_templates {
            let names: BTreeSet<String> = template
                .generics
                .iter()
                .map(|g| normalize_type_name(&g.name).to_owned())
                .collect();
            let mut bindings = BTreeMap::new();
            if !match_implementation_type(&template.interface, &iface_ast, &names, &mut bindings) {
                continue;
            }
            let concrete_ast = substitute_type_pattern(&template.target, &bindings, 0);
            if type_has_bound_generic(&concrete_ast, &names) {
                continue;
            }
            let bounds_ok = template.generics.iter().all(|generic| {
                let Some(actual) = bindings.get(normalize_type_name(&generic.name)) else {
                    return false;
                };
                generic.bounds.iter().all(|bound| {
                    let bound = substitute_type_pattern(bound, &bindings, 0);
                    self.type_satisfies(actual, &bound, 0)
                })
            });
            if !bounds_ok {
                continue;
            }
            if let Ok(concrete) = self.value_type(&concrete_ast, span)
                && concrete.is_aggregate()
            {
                types.insert(concrete);
            }
        }
        Ok(types)
    }
    fn type_satisfies(&self, actual: &Type, interface: &Type, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        if ast_type_same(actual, interface) {
            return true;
        }
        self.implementation_templates.iter().any(|template| {
            let names: BTreeSet<String> = template
                .generics
                .iter()
                .map(|g| normalize_type_name(&g.name).to_owned())
                .collect();
            let mut bindings = BTreeMap::new();
            if !match_implementation_type(&template.target, actual, &names, &mut bindings) {
                return false;
            }
            let implemented = substitute_type_pattern(&template.interface, &bindings, 0);
            if !ast_type_same(&implemented, interface) {
                return false;
            }
            template.generics.iter().all(|generic| {
                let Some(bound_actual) = bindings.get(normalize_type_name(&generic.name)) else {
                    return false;
                };
                generic.bounds.iter().all(|bound| {
                    let bound = substitute_type_pattern(bound, &bindings, 0);
                    self.type_satisfies(bound_actual, &bound, depth + 1)
                })
            })
        })
    }
    fn method_owner_bindings(
        &self,
        concrete: &ValueType,
        declaration: &ast::Function,
        owner_count: usize,
        method_args: &[Type],
        span: Span,
    ) -> Result<BTreeMap<String, Type>> {
        let (ValueType::Struct { arguments, .. } | ValueType::StructRef { arguments, .. }) =
            concrete
        else {
            return Err(LowerError::unsupported(
                "interface implementor needs a concrete struct layout",
                span,
            ));
        };
        if arguments.len() != owner_count {
            return Err(LowerError::unsupported(
                "generic interface implementor specialization mismatch",
                span,
            ));
        }
        let mut bindings = BTreeMap::new();
        for (generic, argument) in declaration.generics.iter().take(owner_count).zip(arguments) {
            bindings.insert(generic.name.clone(), source_type(argument));
        }
        let local = declaration.generics.len().saturating_sub(owner_count);
        if local != method_args.len() {
            return Err(LowerError::invalid(
                "interface method generic argument count mismatch",
                span,
            ));
        }
        for (generic, argument) in declaration
            .generics
            .iter()
            .skip(owner_count)
            .zip(method_args)
        {
            bindings.insert(generic.name.clone(), argument.clone());
        }
        Ok(bindings)
    }
    fn concrete_method_parts(
        &self,
        concrete: &ValueType,
        method_name: &str,
        span: Span,
    ) -> Result<(String, Declaration<'a>, usize)> {
        let (ValueType::Struct { name, .. } | ValueType::StructRef { name, .. }) = concrete else {
            return Err(LowerError::unsupported(
                "interface method dispatch requires a concrete struct",
                span,
            ));
        };
        let key = format!("{name}::{method_name}");
        let declaration = self.declarations.get(&key).cloned().ok_or_else(|| {
            LowerError::unsupported(
                format!("interface method `{key}` is not supported by bytecode"),
                span,
            )
        })?;
        let symbol = self
            .semantics
            .symbol(&key)
            .ok_or_else(|| LowerError::invalid("interface method has no checked symbol", span))?;
        let method =
            self.semantics.methods.get(&symbol).ok_or_else(|| {
                LowerError::invalid("interface method has no checked metadata", span)
            })?;
        Ok((key, declaration, method.owner_generics.len()))
    }
    fn instantiate_concrete_method(
        &mut self,
        concrete: &ValueType,
        method_name: &str,
        method_args: &[Type],
        span: Span,
    ) -> Result<InterfaceCandidate> {
        let (key, declaration, owner_count) =
            self.concrete_method_parts(concrete, method_name, span)?;
        let bindings =
            self.method_owner_bindings(concrete, &declaration, owner_count, method_args, span)?;
        let function = self.instance(&key, &bindings, span)?;
        Ok(InterfaceCandidate {
            concrete: concrete.clone(),
            function,
        })
    }
    fn ensure_error_coercion(
        &mut self,
        source: &ValueType,
        target: &ValueType,
        span: Span,
    ) -> Result<()> {
        match (source, target) {
            (ValueType::Nullable(source), ValueType::Nullable(target)) => {
                self.ensure_error_coercion(source, target, span)
            }
            (source, ValueType::Error) if source.is_struct() => {
                self.ensure_error_message(source, span)?;
                Ok(())
            }
            _ => Ok(()),
        }
    }
    fn ensure_error_message(&mut self, concrete: &ValueType, span: Span) -> Result<ir::FunctionId> {
        if !concrete.is_struct() {
            return Err(LowerError::invalid(
                "custom Error requires a concrete struct layout",
                span,
            ));
        }
        let candidate = self.instantiate_concrete_method(concrete, "message", &[], span)?;
        Ok(candidate.function)
    }
    fn infer_type_pattern_ctx(
        &self,
        pattern: &Type,
        actual: &Type,
        names: &BTreeSet<String>,
        bindings: &mut BTreeMap<String, Type>,
        span: Span,
    ) -> Result<()> {
        let canonical = |actual: &Type| -> Result<Type> {
            let concrete = self.value_type(actual, span).map_err(|_| {
                LowerError::unsupported(
                    "generic function value needs a concrete function type context",
                    span,
                )
            })?;
            Ok(source_type(&concrete))
        };
        match (pattern, actual) {
            (Type::Named(name, args), actual) if args.is_empty() && names.contains(name) => {
                if matches!(actual, Type::Infer) {
                    return Err(LowerError::unsupported(
                        "generic function value needs a concrete function type context",
                        span,
                    ));
                }
                let actual = canonical(actual)?;
                if let Some(existing) = bindings.get(name) {
                    let existing = canonical(existing)?;
                    if existing != actual {
                        return Err(LowerError::invalid(
                            "conflicting generic instance types",
                            span,
                        ));
                    }
                } else {
                    bindings.insert(name.clone(), actual);
                }
            }
            (Type::Named(pattern_name, pattern_args), Type::Named(actual_name, actual_args))
                if pattern_name == actual_name && pattern_args.len() == actual_args.len() =>
            {
                for (pattern, actual) in pattern_args.iter().zip(actual_args) {
                    self.infer_type_pattern_ctx(pattern, actual, names, bindings, span)?;
                }
            }
            (Type::Function(pattern), Type::Function(actual))
                if pattern.params.len() == actual.params.len() =>
            {
                for (pattern, actual) in pattern.params.iter().zip(&actual.params) {
                    self.infer_type_pattern_ctx(&pattern.ty, &actual.ty, names, bindings, span)?;
                }
                self.infer_type_pattern_ctx(
                    &pattern.return_type,
                    &actual.return_type,
                    names,
                    bindings,
                    span,
                )?;
            }
            (Type::Nullable(pattern), Type::Nullable(actual)) => {
                self.infer_type_pattern_ctx(pattern, actual, names, bindings, span)?
            }
            (Type::Nullable(pattern), actual) if !matches!(actual, Type::Infer) => {
                self.infer_type_pattern_ctx(pattern, actual, names, bindings, span)?
            }
            (Type::Slice(pattern), Type::Slice(actual) | Type::Array(actual, _))
            | (Type::Array(pattern, _), Type::Array(actual, _)) => {
                self.infer_type_pattern_ctx(pattern, actual, names, bindings, span)?
            }
            (Type::Slice(pattern), Type::Named(name, args))
                if name == "List" && args.len() == 1 =>
            {
                self.infer_type_pattern_ctx(pattern, &args[0], names, bindings, span)?
            }
            _ => {}
        }
        Ok(())
    }
    fn infer_concrete_method_args(
        &self,
        concrete: &ValueType,
        method_name: &str,
        expected_function: &ValueType,
        span: Span,
    ) -> Result<Vec<Type>> {
        let ValueType::Function(callable) = expected_function else {
            return Err(LowerError::invalid(
                "bound interface method destination is not callable",
                span,
            ));
        };
        let (_, declaration, owner_count) =
            self.concrete_method_parts(concrete, method_name, span)?;
        let skip = usize::from(
            declaration
                .params
                .first()
                .is_some_and(|parameter| parameter.name == "this"),
        );
        if declaration.params.len().saturating_sub(skip) != callable.params.len() {
            return Err(LowerError::invalid(
                "bound interface method parameter count mismatch",
                span,
            ));
        }
        let local_generics: Vec<_> = declaration.generics.iter().skip(owner_count).collect();
        if local_generics.is_empty() {
            return Ok(Vec::new());
        }
        let (ValueType::Struct { arguments, .. } | ValueType::StructRef { arguments, .. }) =
            concrete
        else {
            return Err(LowerError::unsupported(
                "interface implementor needs a concrete struct layout",
                span,
            ));
        };
        if arguments.len() != owner_count {
            return Err(LowerError::unsupported(
                "generic interface implementor specialization mismatch",
                span,
            ));
        }
        let mut pattern_bindings = BTreeMap::new();
        for (generic, argument) in declaration.generics.iter().take(owner_count).zip(arguments) {
            pattern_bindings.insert(generic.name.clone(), source_type(argument));
        }
        pattern_bindings.insert("Self".into(), source_type(concrete));
        let names: BTreeSet<String> = local_generics
            .iter()
            .map(|generic| generic.name.clone())
            .collect();
        let mut bindings = BTreeMap::new();
        for (parameter, expected) in declaration.params[skip..].iter().zip(&callable.params) {
            if parameter.mutable != expected.mutable {
                return Err(LowerError::invalid(
                    "bound interface method parameter ref mode mismatch",
                    span,
                ));
            }
            let pattern = super::specialize::ty(&parameter.ty, &pattern_bindings);
            let actual = source_type(&expected.ty);
            self.infer_type_pattern_ctx(&pattern, &actual, &names, &mut bindings, span)?;
        }
        let pattern = super::specialize::ty(&declaration.return_type, &pattern_bindings);
        let actual = source_type(callable.return_type.as_ref());
        self.infer_type_pattern_ctx(&pattern, &actual, &names, &mut bindings, span)?;
        let mut result = Vec::new();
        for generic in local_generics {
            let actual = bindings.get(&generic.name).ok_or_else(|| {
                LowerError::unsupported(
                    "generic function value requires a concrete function type context",
                    span,
                )
            })?;
            result.push(source_type(&self.value_type(actual, span)?));
        }
        Ok(result)
    }
    fn resolve_interface_fixup(
        &mut self,
        fixup: &InterfaceFixup,
    ) -> Result<Vec<InterfaceCandidate>> {
        match &fixup.kind {
            InterfaceFixupKind::Call {
                interface_ty,
                method_name,
                method_args,
            } => {
                let concretes = self.concrete_types_for_interface(interface_ty, fixup.span)?;
                if concretes.is_empty() {
                    return Err(LowerError::unsupported(
                        format!("interface method `{method_name}` has no bytecode implementors"),
                        fixup.span,
                    ));
                }
                let mut candidates = Vec::with_capacity(concretes.len());
                for concrete in concretes {
                    candidates.push(self.instantiate_concrete_method(
                        &concrete,
                        method_name,
                        method_args,
                        fixup.span,
                    )?);
                }
                Ok(candidates)
            }
            InterfaceFixupKind::Bind {
                receiver_ty,
                method_name,
                expected_function,
            } => {
                let concretes: Vec<ValueType> = match receiver_ty {
                    ValueType::Interface { .. } => self
                        .concrete_types_for_interface(receiver_ty, fixup.span)?
                        .into_iter()
                        .collect(),
                    receiver if receiver.is_struct() => vec![(*receiver_ty).clone()],
                    _ => {
                        return Err(LowerError::unsupported(
                            "bound interface method receiver needs a concrete or interface value",
                            fixup.span,
                        ));
                    }
                };
                if concretes.is_empty() {
                    return Err(LowerError::unsupported(
                        format!("interface method `{method_name}` has no bytecode implementors"),
                        fixup.span,
                    ));
                }
                let mut candidates = Vec::with_capacity(concretes.len());
                for concrete in concretes {
                    let method_args = self.infer_concrete_method_args(
                        &concrete,
                        method_name,
                        expected_function,
                        fixup.span,
                    )?;
                    candidates.push(self.instantiate_concrete_method(
                        &concrete,
                        method_name,
                        &method_args,
                        fixup.span,
                    )?);
                }
                Ok(candidates)
            }
        }
    }
}
fn normalize_type_name(name: &str) -> &str {
    match name {
        "int" | "int64" => "i64",
        "int8" => "i8",
        "int16" => "i16",
        "int32" => "i32",
        "uint8" => "u8",
        "uint16" => "u16",
        "uint32" => "u32",
        "uint64" => "u64",
        "float32" => "f32",
        "float64" | "float" => "f64",
        _ => name,
    }
}
fn ast_type_same(left: &Type, right: &Type) -> bool {
    match (left, right) {
        (Type::Named(a, aa), Type::Named(b, bb)) => {
            normalize_type_name(a) == normalize_type_name(b)
                && aa.len() == bb.len()
                && aa.iter().zip(bb).all(|(a, b)| ast_type_same(a, b))
        }
        (Type::Nullable(a), Type::Nullable(b)) | (Type::Slice(a), Type::Slice(b)) => {
            ast_type_same(a, b)
        }
        (Type::Array(a, n), Type::Array(b, m)) => n == m && ast_type_same(a, b),
        (Type::Function(a), Type::Function(b)) => {
            a.throws == b.throws
                && a.params.len() == b.params.len()
                && a.params
                    .iter()
                    .zip(&b.params)
                    .all(|(a, b)| a.mutable == b.mutable && ast_type_same(&a.ty, &b.ty))
                && ast_type_same(&a.return_type, &b.return_type)
        }
        (Type::Unit, Type::Unit) | (Type::Infer, Type::Infer) => true,
        (Type::Dyn(a), Type::Dyn(b)) => a == b,
        _ => false,
    }
}
fn match_implementation_type(
    pattern: &Type,
    actual: &Type,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
) -> bool {
    match (pattern, actual) {
        (Type::Named(name, args), actual)
            if args.is_empty() && names.contains(normalize_type_name(name)) =>
        {
            let key = normalize_type_name(name);
            if let Some(existing) = bindings.get(key) {
                ast_type_same(existing, actual)
            } else {
                bindings.insert(key.to_owned(), actual.clone());
                true
            }
        }
        (Type::Named(a, aa), Type::Named(b, bb)) => {
            normalize_type_name(a) == normalize_type_name(b)
                && aa.len() == bb.len()
                && aa
                    .iter()
                    .zip(bb)
                    .all(|(a, b)| match_implementation_type(a, b, names, bindings))
        }
        (Type::Nullable(a), Type::Nullable(b)) | (Type::Slice(a), Type::Slice(b)) => {
            match_implementation_type(a, b, names, bindings)
        }
        (Type::Array(a, n), Type::Array(b, m)) => {
            n == m && match_implementation_type(a, b, names, bindings)
        }
        (Type::Function(a), Type::Function(b)) => {
            a.throws == b.throws
                && a.params.len() == b.params.len()
                && a.params.iter().zip(&b.params).all(|(a, b)| {
                    a.mutable == b.mutable
                        && match_implementation_type(&a.ty, &b.ty, names, bindings)
                })
                && match_implementation_type(&a.return_type, &b.return_type, names, bindings)
        }
        _ => ast_type_same(pattern, actual),
    }
}
fn substitute_type_pattern(ty: &Type, bindings: &BTreeMap<String, Type>, depth: usize) -> Type {
    if depth > 32 {
        return Type::Infer;
    }
    match ty {
        Type::Named(name, args) if args.is_empty() => bindings
            .get(normalize_type_name(name))
            .cloned()
            .unwrap_or_else(|| ty.clone()),
        Type::Named(name, args) => Type::Named(
            name.clone(),
            args.iter()
                .map(|arg| substitute_type_pattern(arg, bindings, depth + 1))
                .collect(),
        ),
        Type::Nullable(inner) => Type::Nullable(Box::new(substitute_type_pattern(
            inner,
            bindings,
            depth + 1,
        ))),
        Type::Slice(inner) => Type::Slice(Box::new(substitute_type_pattern(
            inner,
            bindings,
            depth + 1,
        ))),
        Type::Array(inner, len) => Type::Array(
            Box::new(substitute_type_pattern(inner, bindings, depth + 1)),
            *len,
        ),
        Type::Function(function) => Type::Function(
            function.map_types(|arg| substitute_type_pattern(arg, bindings, depth + 1)),
        ),
        other => other.clone(),
    }
}
fn type_has_bound_generic(ty: &Type, names: &BTreeSet<String>) -> bool {
    match ty {
        Type::Named(name, args) if args.is_empty() => names.contains(normalize_type_name(name)),
        Type::Named(_, args) => args.iter().any(|arg| type_has_bound_generic(arg, names)),
        Type::Nullable(inner) | Type::Slice(inner) | Type::Array(inner, _) => {
            type_has_bound_generic(inner, names)
        }
        Type::Function(function) => {
            function
                .params
                .iter()
                .any(|parameter| type_has_bound_generic(&parameter.ty, names))
                || type_has_bound_generic(&function.return_type, names)
        }
        _ => false,
    }
}
fn is_builtin_type_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "float"
            | "float32"
            | "float64"
            | "bool"
            | "char"
            | "string"
            | "List"
            | "Weak"
            | "Error"
            | "Task"
            | "__taskThrows"
            | "__null"
            | "Range"
            | "View"
            | "Array"
    )
}
fn is_generic_receiver_type(ty: &Type, semantics: &crate::hir::SemanticModel) -> bool {
    let mut ty = ty;
    while let Type::Nullable(inner) = ty {
        ty = inner;
    }
    matches!(
        ty,
        Type::Named(name, args)
            if args.is_empty()
                && semantics.type_symbol(name).is_none()
                && !is_builtin_type_name(name)
    )
}
fn source_type(ty: &ValueType) -> Type {
    match ty {
        ValueType::Unit => Type::Unit,
        ValueType::Nullable(inner) => Type::Nullable(Box::new(source_type(inner))),
        ValueType::Bool => Type::named("bool"),
        ValueType::Char => Type::named("char"),
        ValueType::String => Type::named("string"),
        ValueType::Error => Type::named("Error"),
        ValueType::Int { bits, signed } => {
            Type::named(format!("{}{bits}", if *signed { "int" } else { "uint" }))
        }
        ValueType::Float { bits } => Type::named(format!("float{bits}")),
        ValueType::List { element } => Type::Named("List".into(), vec![source_type(element)]),
        ValueType::Array { element, len } => Type::Array(Box::new(source_type(element)), *len),
        ValueType::Slice { element } => Type::Slice(Box::new(source_type(element))),
        ValueType::Weak { target } => Type::Named("Weak".into(), vec![source_type(target)]),
        ValueType::Task { result, throws } => Type::Named(
            if *throws { "__taskThrows" } else { "Task" }.into(),
            vec![source_type(result)],
        ),
        ValueType::Function(function) => Type::Function(ast::FunctionType {
            params: function
                .params
                .iter()
                .map(|parameter| ast::FunctionParameter {
                    ty: source_type(&parameter.ty),
                    mutable: parameter.mutable,
                })
                .collect(),
            return_type: Box::new(source_type(&function.return_type)),
            throws: function.throws,
        }),
        ValueType::Struct {
            name, arguments, ..
        }
        | ValueType::StructRef {
            name, arguments, ..
        }
        | ValueType::Enum {
            name, arguments, ..
        }
        | ValueType::EnumRef {
            name, arguments, ..
        }
        | ValueType::Interface {
            name, arguments, ..
        } => Type::Named(name.clone(), arguments.iter().map(source_type).collect()),
        ValueType::Place(inner) => source_type(inner),
    }
}
fn infer_instance(
    pattern: &Type,
    actual: &ValueType,
    names: &BTreeSet<String>,
    bindings: &mut BTreeMap<String, Type>,
    span: Span,
) -> Result<()> {
    match (pattern, actual) {
        (Type::Named(name, args), _) if args.is_empty() && names.contains(name) => {
            if let Some(existing) = bindings.get(name) {
                let same = match value_type(existing, span) {
                    Ok(ty) => ty == *actual,
                    Err(_) => source_type(actual) == *existing,
                };
                if !same {
                    return Err(LowerError::invalid(
                        "conflicting generic instance types",
                        span,
                    ));
                }
            } else {
                bindings.insert(name.clone(), source_type(actual));
            }
        }
        (Type::Nullable(inner), ValueType::Nullable(actual)) => {
            infer_instance(inner, actual, names, bindings, span)?
        }
        (Type::Nullable(inner), actual) => infer_instance(inner, actual, names, bindings, span)?,
        (
            Type::Named(name, args),
            ValueType::Interface {
                name: actual,
                arguments,
                ..
            },
        ) if normalize_type_name(name) == normalize_type_name(actual)
            && args.len() == arguments.len() =>
        {
            for (pattern, actual) in args.iter().zip(arguments) {
                infer_instance(pattern, actual, names, bindings, span)?;
            }
        }
        (Type::Named(name, args), ValueType::List { element })
            if name == "List" && args.len() == 1 =>
        {
            infer_instance(&args[0], element, names, bindings, span)?
        }
        (Type::Named(name, args), ValueType::Weak { target })
            if name == "Weak" && args.len() == 1 =>
        {
            infer_instance(&args[0], target, names, bindings, span)?
        }
        (Type::Named(name, args), ValueType::Task { result, .. })
            if matches!(name.as_str(), "Task" | "__taskThrows") && args.len() == 1 =>
        {
            infer_instance(&args[0], result, names, bindings, span)?
        }
        (Type::Array(t, n), ValueType::Array { element, len }) if n == len => {
            infer_instance(t, element, names, bindings, span)?
        }
        (
            Type::Slice(t),
            ValueType::Slice { element }
            | ValueType::Array { element, .. }
            | ValueType::List { element },
        ) => infer_instance(t, element, names, bindings, span)?,
        (Type::Function(pattern), ValueType::Function(actual))
            if pattern.params.len() == actual.params.len() =>
        {
            for (parameter, actual) in pattern.params.iter().zip(&actual.params) {
                infer_instance(&parameter.ty, &actual.ty, names, bindings, span)?;
            }
            infer_instance(
                &pattern.return_type,
                &actual.return_type,
                names,
                bindings,
                span,
            )?;
        }
        _ => {}
    }
    Ok(())
}
fn valid_scalar_cast(source: &ValueType, target: &ValueType) -> bool {
    (source.is_numeric() && target.is_numeric())
        || matches!(
            (source, target),
            (ValueType::Char, ValueType::Int { .. })
                | (ValueType::Int { .. }, ValueType::Char)
                | (ValueType::Char, ValueType::Char)
        )
}
fn value_type(ty: &Type, span: Span) -> Result<ValueType> {
    Ok(match ty {
        Type::Unit => ValueType::Unit,
        Type::Nullable(inner) => ValueType::Nullable(Box::new(value_type(inner, span)?)),
        Type::Function(function) => ValueType::Function(ir::CallableType {
            params: function
                .params
                .iter()
                .map(|parameter| {
                    Ok(ir::CallableParameter {
                        ty: value_type(&parameter.ty, span)?,
                        mutable: parameter.mutable,
                    })
                })
                .collect::<Result<Vec<_>>>()?,
            return_type: Box::new(value_type(&function.return_type, span)?),
            throws: function.throws,
        }),
        Type::Slice(t) => ValueType::Slice {
            element: Box::new(value_type(t, span)?),
        },
        Type::Array(t, len) => ValueType::Array {
            element: Box::new(value_type(t, span)?),
            len: *len,
        },
        Type::Named(n, args) if n == "List" && args.len() == 1 => ValueType::List {
            element: Box::new(value_type(&args[0], span)?),
        },
        Type::Named(n, args) if n == "Task" || n == "__taskThrows" => {
            if args.len() != 1 {
                return Err(LowerError::invalid(
                    "Task requires exactly one type argument",
                    span,
                ));
            }
            ValueType::Task {
                result: Box::new(value_type(&args[0], span)?),
                throws: n == "__taskThrows",
            }
        }
        Type::Named(n, args) if n == "Weak" => {
            if args.len() != 1 {
                return Err(LowerError::invalid(
                    "Weak requires exactly one type argument",
                    span,
                ));
            }
            let target = value_type(&args[0], span)?;
            if !matches!(
                target,
                ValueType::List { .. } | ValueType::Slice { .. } | ValueType::Function(_)
            ) {
                return Err(LowerError::unsupported(
                    "Weak target requires List, View or Closure in bytecode",
                    span,
                ));
            }
            ValueType::Weak {
                target: Box::new(target),
            }
        }
        Type::Named(n, args) if args.is_empty() => match n.as_str() {
            "int" | "int64" => ValueType::int(),
            "int8" => ValueType::Int {
                bits: 8,
                signed: true,
            },
            "int16" => ValueType::Int {
                bits: 16,
                signed: true,
            },
            "int32" => ValueType::Int {
                bits: 32,
                signed: true,
            },
            "uint8" => ValueType::Int {
                bits: 8,
                signed: false,
            },
            "uint16" => ValueType::Int {
                bits: 16,
                signed: false,
            },
            "uint32" => ValueType::Int {
                bits: 32,
                signed: false,
            },
            "uint64" => ValueType::Int {
                bits: 64,
                signed: false,
            },
            "float" | "float64" => ValueType::float(),
            "float32" => ValueType::Float { bits: 32 },
            "bool" => ValueType::Bool,
            "char" => ValueType::Char,
            "string" => ValueType::String,
            "Error" => ValueType::Error,
            _ => {
                return Err(LowerError::unsupported(
                    format!("type `{n}` is not supported by bytecode"),
                    span,
                ));
            }
        },
        Type::Infer => {
            return Err(LowerError::unsupported(
                "signature/element inference is not supported without a concrete type",
                span,
            ));
        }
        _ => {
            return Err(LowerError::unsupported(
                "generic or dynamic types are not supported by bytecode",
                span,
            ));
        }
    })
}
#[derive(Clone)]
struct Local {
    reg: Register,
    mutable: bool,
    place: bool,
}
#[derive(Default)]
struct Scope {
    entry: Option<usize>,
    locals: BTreeMap<String, Local>,
    by_id: BTreeMap<BindingId, Local>,
    // Includes hidden iterator snapshots as well as named bindings.
    owned: Vec<Register>,
}
#[derive(Default)]
struct Loop {
    scope_depth: usize,
    breaks: Vec<usize>,
    continues: Vec<usize>,
    reachable_break: bool,
}
struct Builder<'a, 'b> {
    structured: bool,
    receiver: bool,
    closure_captures: Option<u32>,
    fixed_params: usize,
    cx: &'b mut Context<'a>,
    registers: Vec<ValueType>,
    code: Vec<Instruction>,
    scopes: Vec<Scope>,
    loops: Vec<Loop>,
    ret: ValueType,
    preserve: BTreeSet<Register>,
    refinements: Vec<BTreeMap<Register, ValueType>>,
    entry_wraps: Vec<(Register, Register, Span)>,
    place_bindings: BTreeSet<BindingId>,
    place_names: BTreeSet<String>,
    /// Whether each open `parallel` group may contain a fallible task.
    task_groups: Vec<bool>,
}
fn ast_root_name(e: &Expr) -> Option<&str> {
    match &e.kind {
        ExprKind::Path(path) if path.len() == 1 => Some(&path[0]),
        ExprKind::Field { base, .. }
        | ExprKind::SafeField { base, .. }
        | ExprKind::Index { base, .. } => ast_root_name(base),
        _ => None,
    }
}
fn checked_root_binding(e: &Expr, semantics: &crate::hir::SemanticModel) -> Option<BindingId> {
    if let Some(root) = semantics
        .expressions
        .get(&e.id)
        .and_then(|checked| checked.place.as_ref())
        .map(|place| place.root)
    {
        return Some(root);
    }
    match &e.kind {
        ExprKind::Path(_) => match semantics
            .expressions
            .get(&e.id)
            .and_then(|checked| checked.resolution.as_ref())
        {
            Some(Resolution::Binding(id)) => Some(*id),
            _ => None,
        },
        ExprKind::Field { base, .. }
        | ExprKind::SafeField { base, .. }
        | ExprKind::Index { base, .. } => checked_root_binding(base, semantics),
        _ => None,
    }
}
fn record_place_root(
    e: &Expr,
    semantics: &crate::hir::SemanticModel,
    checked: bool,
    ids: &mut BTreeSet<BindingId>,
    names: &mut BTreeSet<String>,
) {
    if checked {
        if let Some(root) = checked_root_binding(e, semantics) {
            ids.insert(root);
        }
    } else if let Some(name) = ast_root_name(e) {
        names.insert(name.to_owned());
    }
}
fn scan_place_expr(
    e: &Expr,
    semantics: &crate::hir::SemanticModel,
    checked: bool,
    ids: &mut BTreeSet<BindingId>,
    names: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if !checked
                && let ExprKind::Field { base, .. } = &callee.kind
                && let Some(name) = ast_root_name(base)
            {
                names.insert(name.to_owned());
            }
            for argument in args {
                if argument.mutable {
                    record_place_root(&argument.value, semantics, checked, ids, names);
                }
                scan_place_expr(&argument.value, semantics, checked, ids, names);
            }
            scan_place_expr(callee, semantics, checked, ids, names);
        }
        ExprKind::Field { base, .. } | ExprKind::SafeField { base, .. } => {
            if checked
                && matches!(&e.kind, ExprKind::Field { .. })
                && semantics.expressions.contains_key(&base.id)
            {
                let method_receiver = semantics.expressions.get(&e.id).is_some_and(|checked| {
                    match &checked.resolution {
                        Some(Resolution::Symbol(symbol)) => semantics
                            .symbols
                            .get(symbol.0 as usize)
                            .is_some_and(|symbol| symbol.kind == crate::hir::SymbolKind::Method),
                        Some(Resolution::InterfaceMethod { .. }) => true,
                        _ => false,
                    }
                });
                let generic_receiver = semantics
                    .expressions
                    .get(&base.id)
                    .is_some_and(|checked| is_generic_receiver_type(&checked.ty, semantics));
                if method_receiver || generic_receiver {
                    record_place_root(base.as_ref(), semantics, checked, ids, names);
                }
            }
            scan_place_expr(base, semantics, checked, ids, names);
        }
        ExprKind::Index { base, index } => {
            scan_place_expr(base, semantics, checked, ids, names);
            scan_place_expr(index, semantics, checked, ids, names);
        }
        ExprKind::Array(values) | ExprKind::Vec(values) => {
            for value in values {
                scan_place_expr(value, semantics, checked, ids, names);
            }
        }
        ExprKind::Struct { fields, .. } => {
            for (_, value) in fields {
                scan_place_expr(value, semantics, checked, ids, names);
            }
        }
        ExprKind::Unary { expr, .. } | ExprKind::Try(expr) | ExprKind::Cast { expr, .. } => {
            scan_place_expr(expr, semantics, checked, ids, names);
        }
        ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
            scan_place_expr(left, semantics, checked, ids, names);
            scan_place_expr(right, semantics, checked, ids, names);
        }
        ExprKind::Range { start, end, .. } => {
            for value in start.iter().chain(end) {
                scan_place_expr(value, semantics, checked, ids, names);
            }
        }
        ExprKind::Closure { body, .. } | ExprKind::Spawn(body) => {
            for stmt in body {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        _ => {}
    }
}
fn scan_place_stmt(
    s: &Stmt,
    semantics: &crate::hir::SemanticModel,
    checked: bool,
    ids: &mut BTreeSet<BindingId>,
    names: &mut BTreeSet<String>,
) {
    match &s.kind {
        StmtKind::Let { value, .. } => {
            scan_place_expr(value, semantics, checked, ids, names);
        }
        StmtKind::Assign { target, value, .. } => {
            if matches!(target.kind, ExprKind::Field { .. } | ExprKind::Index { .. }) {
                record_place_root(target, semantics, checked, ids, names);
            }
            scan_place_expr(target, semantics, checked, ids, names);
            scan_place_expr(value, semantics, checked, ids, names);
        }
        StmtKind::Expr(e) | StmtKind::Throw(e) => {
            scan_place_expr(e, semantics, checked, ids, names);
        }
        StmtKind::Return(Some(e)) => {
            scan_place_expr(e, semantics, checked, ids, names);
        }
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
        StmtKind::TryCatch {
            body, catch_body, ..
        } => {
            for stmt in body.iter().chain(catch_body) {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::If {
            condition,
            then_body,
            else_body,
        } => {
            scan_place_expr(condition, semantics, checked, ids, names);
            for stmt in then_body.iter().chain(else_body) {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::While { condition, body } => {
            scan_place_expr(condition, semantics, checked, ids, names);
            for stmt in body {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::For { iterable, body, .. } => {
            scan_place_expr(iterable, semantics, checked, ids, names);
            for stmt in body {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::CFor {
            init,
            condition,
            step,
            body,
        } => {
            if let Some(init) = init {
                scan_place_stmt(init, semantics, checked, ids, names);
            }
            if let Some(condition) = condition {
                scan_place_expr(condition, semantics, checked, ids, names);
            }
            if let Some(step) = step {
                scan_place_stmt(step, semantics, checked, ids, names);
            }
            for stmt in body {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::Loop(body)
        | StmtKind::Block(body)
        | StmtKind::Scope(body)
        | StmtKind::Defer(body) => {
            for stmt in body {
                scan_place_stmt(stmt, semantics, checked, ids, names);
            }
        }
        StmtKind::Match { value, arms } => {
            scan_place_expr(value, semantics, checked, ids, names);
            for arm in arms {
                for stmt in &arm.body {
                    scan_place_stmt(stmt, semantics, checked, ids, names);
                }
            }
        }
    }
}
fn analyze_place_targets(
    semantics: &crate::hir::SemanticModel,
    f: &ast::Function,
    checked: bool,
    receiver: bool,
    checked_params: Option<&[BindingId]>,
) -> (BTreeSet<BindingId>, BTreeSet<String>) {
    let mut ids = BTreeSet::new();
    let mut names = BTreeSet::new();
    if checked {
        if let Some(params) = checked_params {
            for &id in params {
                if semantics
                    .bindings
                    .get(id.0 as usize)
                    .is_some_and(|binding| binding.mode != BindingMode::Value)
                {
                    ids.insert(id);
                }
            }
        }
        for call in semantics.method_calls.values() {
            if let Some(node) = call.receiver
                && let Some(root) = semantics
                    .expressions
                    .get(&node)
                    .and_then(|checked| checked.place.as_ref())
                    .map(|place| place.root)
            {
                ids.insert(root);
            }
        }
    }
    for (index, p) in f.params.iter().enumerate() {
        if p.mutable || (receiver && index == 0) {
            if !checked {
                names.insert(p.name.clone());
            } else if let Some(params) = checked_params {
                ids.insert(params[index]);
            }
        }
    }
    for stmt in &f.body {
        scan_place_stmt(stmt, semantics, checked, &mut ids, &mut names);
    }
    (ids, names)
}
impl<'a, 'b> Builder<'a, 'b> {
    fn new(
        cx: &'b mut Context<'a>,
        f: &ast::Function,
        sig: Signature,
        closure: Option<ClosureInfo>,
    ) -> Result<Self> {
        let mut scope = BTreeMap::new();
        let mut by_id = BTreeMap::new();
        let checked_params: Option<Vec<BindingId>> = if let Some(info) = &closure {
            Some(info.params.clone())
        } else if cx.checked {
            let symbol = cx
                .active_symbol
                .ok_or_else(|| LowerError::invalid("missing active function symbol", f.span))?;
            let function = cx.semantics.functions.get(&symbol).ok_or_else(|| {
                LowerError::invalid("missing checked function parameters", f.span)
            })?;
            if function.params.len() != f.params.len() {
                return Err(LowerError::invalid(
                    "checked parameter count mismatch",
                    f.span,
                ));
            }
            Some(function.params.clone())
        } else {
            None
        };
        let checked_mutables: Vec<bool> = checked_params
            .as_ref()
            .map(|params| {
                params
                    .iter()
                    .map(|id| cx.semantics.bindings[id.0 as usize].mutable)
                    .collect()
            })
            .unwrap_or_default();
        let (place_bindings, place_names) = analyze_place_targets(
            cx.semantics,
            f,
            cx.checked,
            sig.receiver,
            checked_params.as_deref(),
        );
        let fixed_params = sig.params.len();
        let closure_count = if let Some(info) = &closure {
            if sig.params.len() != f.params.len() + info.captures.len() {
                return Err(LowerError::invalid(
                    "closure signature/capture count mismatch",
                    f.span,
                ));
            }
            u32::try_from(info.captures.len())
                .map_err(|_| LowerError::invalid("closure capture count overflow", f.span))?
        } else {
            0
        };
        let mut param_place = Vec::with_capacity(f.params.len());
        for (i, p) in f.params.iter().enumerate() {
            let reg = i as Register;
            let place = matches!(sig.params.get(i), Some(ValueType::Place(_)));
            param_place.push(place);
            if let Some(params) = &checked_params {
                by_id.insert(
                    params[i],
                    Local {
                        reg,
                        mutable: checked_mutables[i],
                        place,
                    },
                );
            }
            if scope
                .insert(
                    p.name.clone(),
                    Local {
                        reg,
                        // Ordinary parameters may reassign their own value.
                        // Parameter.mutable describes ref mode, not this local.
                        mutable: p.name != "this",
                        place,
                    },
                )
                .is_some()
            {
                return Err(LowerError::invalid("duplicate parameter", p.span));
            }
        }
        if let Some(info) = &closure {
            for (index, capture) in info.captures.iter().enumerate() {
                let reg = (f.params.len() + index) as Register;
                if reg as usize >= fixed_params {
                    return Err(LowerError::invalid(
                        "closure capture register out of bounds",
                        f.span,
                    ));
                }
                scope.insert(
                    format!("$capture{index}"),
                    Local {
                        reg,
                        mutable: capture.mutable,
                        place: true,
                    },
                );
                if by_id
                    .insert(
                        capture.binding,
                        Local {
                            reg,
                            mutable: capture.mutable,
                            place: true,
                        },
                    )
                    .is_some()
                {
                    return Err(LowerError::invalid(
                        "duplicate closure capture binding",
                        f.span,
                    ));
                }
            }
        }
        let mut builder = Self {
            structured: f.throws || control_body(&f.body),
            receiver: sig.receiver,
            closure_captures: closure.as_ref().map(|_| closure_count),
            fixed_params,
            cx,
            registers: sig.params,
            code: Vec::new(),
            scopes: vec![Scope {
                entry: None,
                owned: scope.values().map(|local| local.reg).collect(),
                locals: scope,
                by_id,
            }],
            loops: Vec::new(),
            ret: sig.ret,
            refinements: Vec::new(),
            preserve: (0..fixed_params as Register).collect(),
            entry_wraps: Vec::new(),
            place_bindings,
            place_names,
            task_groups: Vec::new(),
        };
        // Ordinary value parameters that are addressed get a fresh root cell at
        // entry; the parameter slot itself keeps its original by-value ABI.
        for (i, p) in f.params.iter().enumerate() {
            if param_place[i] {
                continue;
            }
            let identity = checked_params.as_ref().map(|params| params[i]);
            if !builder.addressed(identity, &p.name) {
                continue;
            }
            let reg = i as Register;
            let ty = builder.ty(reg).clone();
            let place_reg = builder.alloc(ValueType::Place(Box::new(ty)), p.span)?;
            if let Some(local) = builder.scopes[0].locals.get_mut(&p.name) {
                local.reg = place_reg;
                local.place = true;
            }
            if let Some(id) = identity
                && let Some(local) = builder.scopes[0].by_id.get_mut(&id)
            {
                local.reg = place_reg;
                local.place = true;
            }
            builder.preserve.insert(place_reg);
            builder.entry_wraps.push((place_reg, reg, p.span));
        }
        let owned: Vec<Register> = builder.scopes[0]
            .locals
            .values()
            .map(|local| local.reg)
            .collect();
        builder.scopes[0].owned = owned;
        Ok(builder)
    }
    fn build(mut self, f: &ast::Function) -> Result<ir::Function> {
        if f.throws {
            self.emit(Op::Throws, f.span);
        }
        if self.receiver {
            self.emit(Op::Method, f.span);
        }
        if let Some(captures) = self.closure_captures {
            self.emit(Op::Closure { captures }, f.span);
        }
        for (dst, src, span) in std::mem::take(&mut self.entry_wraps) {
            self.emit(Op::PlaceNew { dst, src }, span);
        }
        let task_work = has_task_work(&f.body);
        if task_work {
            self.push_scope(
                Scope::default(),
                f.body.first().map(|s| s.span).unwrap_or(f.span),
            );
            let owner_entry = self.emit(Op::TaskOwnerEnter { end: 0 }, f.span);
            let mut falls = true;
            for stmt in &f.body {
                let next = self.stmt(stmt, falls)?;
                falls &= next;
            }
            let owner_end = self.emit(Op::TaskOwnerExit, f.span) as u32;
            self.code[owner_entry].op = Op::TaskOwnerEnter { end: owner_end };
            if falls {
                self.release_scopes(self.scopes.len() - 1, None, f.span);
            }
            self.pop_scope(f.span);
            if self.ret == ValueType::Unit {
                let src = self.constant(ValueType::Unit, Constant::Unit, f.span)?;
                self.release_scopes(0, Some(src), f.span);
                self.emit(Op::Return { src }, f.span);
            } else if falls {
                return Err(LowerError::invalid(
                    format!(
                        "nonunit function `{}` may fall through without return",
                        f.name
                    ),
                    f.span,
                ));
            } else {
                let target = self.pc();
                self.emit(Op::Jump { target }, f.span);
            }
            return Ok(ir::Function {
                name: f.name.clone(),
                params: self.registers[..self.fixed_params]
                    .iter()
                    .cloned()
                    .map(|ty| {
                        let mutable = matches!(ty, ValueType::Place(_));
                        ir::Parameter { ty, mutable }
                    })
                    .collect(),
                return_type: self.ret,
                registers: self.registers,
                code: self.code,
                span: f.span,
                preserve: self.preserve.into_iter().collect(),
            });
        }
        let falls = self.block(&f.body, true)?;
        if self.ret == ValueType::Unit {
            // Also gives every exit jump a real instruction target.
            let src = self.constant(ValueType::Unit, Constant::Unit, f.span)?;
            self.release_scopes(0, Some(src), f.span);
            self.emit(Op::Return { src }, f.span);
        } else if falls {
            return Err(LowerError::invalid(
                format!(
                    "nonunit function `{}` may fall through without return",
                    f.name
                ),
                f.span,
            ));
        } else {
            // A closed unreachable sentinel keeps dead exit/short-circuit targets
            // structurally valid without inventing a nonunit return value.
            let target = self.pc();
            self.emit(Op::Jump { target }, f.span);
        }
        Ok(ir::Function {
            name: f.name.clone(),
            params: self.registers[..self.fixed_params]
                .iter()
                .cloned()
                .map(|ty| {
                    let mutable = matches!(ty, ValueType::Place(_));
                    ir::Parameter { ty, mutable }
                })
                .collect(),
            return_type: self.ret,
            registers: self.registers,
            code: self.code,
            span: f.span,
            preserve: self.preserve.into_iter().collect(),
        })
    }
    fn alloc(&mut self, ty: ValueType, span: Span) -> Result<Register> {
        let reg = u32::try_from(self.registers.len())
            .map_err(|_| LowerError::invalid("too many registers", span))?;
        self.registers.push(ty);
        if self.structured {
            self.scopes
                .last_mut()
                .expect("allocation scope")
                .owned
                .push(reg);
        }
        Ok(reg)
    }
    fn ty(&self, reg: Register) -> &ValueType {
        &self.registers[reg as usize]
    }
    fn emit(&mut self, op: Op, span: Span) -> usize {
        let pc = self.code.len();
        self.code.push(Instruction { op, span });
        pc
    }
    fn pc(&self) -> u32 {
        self.code.len() as u32
    }
    fn jump(&mut self, span: Span) -> usize {
        self.emit(Op::Jump { target: 0 }, span)
    }
    fn patch_jump(&mut self, at: usize, target: u32) {
        self.code[at].op = if matches!(self.code[at].op, Op::Transfer { .. }) {
            Op::Transfer { target }
        } else {
            Op::Jump { target }
        };
    }
    fn branch(&mut self, condition: Register, span: Span) -> usize {
        self.emit(
            Op::Branch {
                condition,
                if_true: 0,
                if_false: 0,
            },
            span,
        )
    }
    fn patch_branch(&mut self, at: usize, if_true: u32, if_false: u32) {
        let Op::Branch { condition, .. } = self.code[at].op else {
            unreachable!("owned branch patch")
        };
        self.code[at].op = Op::Branch {
            condition,
            if_true,
            if_false,
        };
    }
    fn constant(&mut self, ty: ValueType, value: Constant, span: Span) -> Result<Register> {
        let dst = self.alloc(ty, span)?;
        self.emit(Op::Constant { dst, value }, span);
        Ok(dst)
    }
    fn copy(&mut self, src: Register, span: Span) -> Result<Register> {
        let dst = self.alloc(self.ty(src).clone(), span)?;
        self.emit(Op::Copy { dst, src }, span);
        Ok(dst)
    }
    fn lookup(&self, name: &str) -> Option<Local> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.locals.get(name))
            .cloned()
    }
    fn lookup_expr(&self, e: &Expr) -> Result<Option<Local>> {
        // Call resolution may name a callable binding, but its returned value
        // is not that binding's cell. Only source paths read local storage.
        if !matches!(e.kind, ExprKind::Path(_)) {
            return Ok(None);
        }
        if let Some(Resolution::Binding(id)) = self
            .cx
            .semantics
            .expressions
            .get(&e.id)
            .and_then(|e| e.resolution.as_ref())
        {
            return self
                .scopes
                .iter()
                .rev()
                .find_map(|s| s.by_id.get(id))
                .cloned()
                .map(Some)
                .ok_or_else(|| {
                    LowerError::invalid(
                        "checked binding is not in the active lexical scope",
                        e.span,
                    )
                });
        }
        if !self.cx.checked
            && let ExprKind::Path(path) = &e.kind
            && let [name] = path.as_slice()
        {
            return Ok(self.lookup(name));
        }
        Ok(None)
    }
    fn statement_binding(&self, node: ast::NodeId, span: Span) -> Result<Option<BindingId>> {
        if !self.cx.checked {
            return Ok(None);
        }
        let ids = self
            .cx
            .semantics
            .statement_bindings
            .get(&node)
            .ok_or_else(|| LowerError::invalid("statement has no checked binding", span))?;
        if ids.len() != 1 {
            return Err(LowerError::invalid(
                "statement binding count mismatch",
                span,
            ));
        }
        Ok(Some(ids[0]))
    }
    fn addressed(&self, identity: Option<BindingId>, name: &str) -> bool {
        if self.cx.checked {
            identity.is_some_and(|id| {
                self.place_bindings.contains(&id) || self.cx.captured_place_bindings.contains(&id)
            })
        } else {
            self.place_names.contains(name)
        }
    }
    fn bind(
        &mut self,
        name: &str,
        reg: Register,
        mutable: bool,
        identity: Option<BindingId>,
        place: bool,
        span: Span,
    ) -> Result<()> {
        if self
            .scopes
            .last()
            .expect("function scope")
            .locals
            .contains_key(name)
        {
            return Err(LowerError::invalid(
                format!("duplicate local `{name}`"),
                span,
            ));
        }
        // Catch bindings may be allocated before their handler; their lifetime
        // belongs to the catch, not the surrounding scope. All other bindings
        // already have the allocation's lexical owner in structured functions.
        for scope in &mut self.scopes {
            scope.owned.retain(|&r| r != reg);
        }
        let scope = self.scopes.last_mut().expect("function scope");
        if let Some(id) = identity {
            if scope
                .by_id
                .insert(
                    id,
                    Local {
                        reg,
                        mutable,
                        place,
                    },
                )
                .is_some()
            {
                return Err(LowerError::invalid(
                    "duplicate checked binding identity",
                    span,
                ));
            }
        }
        scope.locals.insert(
            name.to_owned(),
            Local {
                reg,
                mutable,
                place,
            },
        );
        scope.owned.push(reg);
        self.preserve.insert(reg);
        Ok(())
    }
    // Bind a freshly materialized value. Addressed bindings own a root location
    // cell instead of storing their value directly in the binding register.
    fn bind_value(
        &mut self,
        name: &str,
        value: Register,
        mutable: bool,
        identity: Option<BindingId>,
        span: Span,
    ) -> Result<()> {
        if !self.addressed(identity, name) {
            return self.bind(name, value, mutable, identity, false, span);
        }
        let ty = self.ty(value).clone();
        if matches!(ty, ValueType::Place(_)) {
            return Err(LowerError::invalid(
                "binding value cannot already be a location",
                span,
            ));
        }
        let place = self.alloc(ValueType::Place(Box::new(ty)), span)?;
        self.emit(
            Op::PlaceNew {
                dst: place,
                src: value,
            },
            span,
        );
        self.bind(name, place, mutable, identity, true, span)
    }
    fn coerce(
        &mut self,
        src: Register,
        expected: Option<&ValueType>,
        span: Span,
    ) -> Result<Register> {
        let Some(expected) = expected else {
            return Ok(src);
        };
        if self.ty(src) == expected {
            return Ok(src);
        }
        let source_ty = self.ty(src).clone();
        if ir::interface_coercible(&source_ty, expected) {
            self.cx.ensure_error_coercion(&source_ty, expected, span)?;
            self.cx.record_interface_coercion(&source_ty, expected);
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::CoerceInterface { dst, src }, span);
            return Ok(dst);
        }
        if let (ValueType::List { element: a }, ValueType::List { element: b }) =
            (&source_ty, expected)
            && ir::interface_coercible(a, b)
        {
            self.cx.ensure_error_coercion(a, b, span)?;
            self.cx.record_interface_coercion(a, b);
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::CoerceInterfaceCollection { dst, src }, span);
            return Ok(dst);
        }
        if let (
            ValueType::Array {
                element: a,
                len: an,
            },
            ValueType::Array {
                element: b,
                len: bn,
            },
        ) = (&source_ty, expected)
            && an == bn
            && ir::interface_coercible(a, b)
        {
            self.cx.ensure_error_coercion(a, b, span)?;
            self.cx.record_interface_coercion(a, b);
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::CoerceInterfaceCollection { dst, src }, span);
            return Ok(dst);
        }
        if let (ValueType::Slice { element: a }, ValueType::Slice { element: b }) =
            (&source_ty, expected)
            && ir::interface_coercible(a, b)
        {
            self.cx.ensure_error_coercion(a, b, span)?;
            self.cx.record_interface_coercion(a, b);
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::CoerceInterfaceCollection { dst, src }, span);
            return Ok(dst);
        }
        if let ValueType::Nullable(inner) = expected {
            let src = self.coerce(src, Some(inner), span)?;
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::Wrap { dst, src }, span);
            return Ok(dst);
        }
        if let (
            ValueType::Array { element: a, .. } | ValueType::List { element: a },
            ValueType::Slice { element: b },
        ) = (&source_ty, expected)
            && (a == b || ir::interface_coercible(a, b))
        {
            if a != b {
                self.cx.ensure_error_coercion(a, b, span)?;
                self.cx.record_interface_coercion(a, b);
            }
            let dst = self.alloc(expected.clone(), span)?;
            self.emit(Op::Cast { dst, src }, span);
            return Ok(dst);
        }
        if let (ValueType::Nullable(source), ValueType::Nullable(target)) = (self.ty(src), expected)
            && let (
                ValueType::Array { element: a, .. } | ValueType::List { element: a },
                ValueType::Slice { element: b },
            ) = (source.as_ref(), target.as_ref())
            && a == b
        {
            return Err(LowerError::unsupported(
                "nullable collection-to-View conversion needs a lifted storage projection",
                span,
            ));
        }
        if let (ValueType::Function(source), ValueType::Function(target)) = (self.ty(src), expected)
        {
            if ir::callable_compatible(source, target) {
                let dst = self.alloc(expected.clone(), span)?;
                self.emit(Op::CoerceCallable { dst, src }, span);
                return Ok(dst);
            }
            return Err(LowerError::invalid(
                format!(
                    "type mismatch: expected {expected:?}, found {:?}",
                    self.ty(src)
                ),
                span,
            ));
        }
        Err(LowerError::invalid(
            format!(
                "type mismatch: expected {expected:?}, found {:?}",
                self.ty(src)
            ),
            span,
        ))
    }
    fn integer(&self, reg: Register, span: Span) -> Result<()> {
        if matches!(self.ty(reg), ValueType::Int { .. }) {
            Ok(())
        } else {
            Err(LowerError::invalid("integer operand required", span))
        }
    }
    fn binary(
        &mut self,
        op: BinaryOp,
        left: Register,
        right: Register,
        span: Span,
    ) -> Result<Register> {
        use BinaryOp::*;
        if self.ty(left) != self.ty(right) {
            return Err(LowerError::invalid(
                "binary operands have different types",
                span,
            ));
        }
        let ty = self.ty(left);
        let result = match op {
            Eq | Ne => ValueType::Bool,
            Lt | Le | Gt | Ge
                if ty.is_numeric() || matches!(ty, ValueType::String | ValueType::Char) =>
            {
                ValueType::Bool
            }
            And | Or if *ty == ValueType::Bool => ValueType::Bool,
            Add if *ty == ValueType::String => ty.clone(),
            Add | Sub | Mul | Div | Rem if ty.is_numeric() => ty.clone(),
            BitAnd | BitOr | BitXor | Shl | Shr if matches!(ty, ValueType::Int { .. }) => {
                ty.clone()
            }
            _ => return Err(LowerError::invalid("invalid binary operand type", span)),
        };
        let dst = self.alloc(result, span)?;
        self.emit(
            Op::Binary {
                dst,
                op,
                left,
                right,
            },
            span,
        );
        Ok(dst)
    }
    fn local_storage_type(&self, local: &Local) -> &ValueType {
        let ty = self.ty(local.reg);
        if local.place {
            if let ValueType::Place(inner) = ty {
                inner.as_ref()
            } else {
                ty
            }
        } else {
            ty
        }
    }
    fn local_type(&self, local: &Local) -> &ValueType {
        self.refinements
            .iter()
            .rev()
            .find_map(|frame| frame.get(&local.reg))
            .unwrap_or_else(|| self.local_storage_type(local))
    }
    fn unwrap(&mut self, src: Register, span: Span) -> Result<Register> {
        let ValueType::Nullable(inner) = self.ty(src) else {
            return Err(LowerError::invalid(
                "checked unwrap requires nullable",
                span,
            ));
        };
        let dst = self.alloc(*inner.clone(), span)?;
        self.emit(Op::Unwrap { dst, src }, span);
        Ok(dst)
    }
    fn local_read(&mut self, local: &Local, snapshot: bool, span: Span) -> Result<Register> {
        let target = self.local_type(local).clone();
        let mut reg = if local.place {
            let ValueType::Place(inner) = self.ty(local.reg) else {
                return Err(LowerError::invalid(
                    "place local has a non-place register type",
                    span,
                ));
            };
            let inner = (**inner).clone();
            let dst = self.alloc(inner, span)?;
            self.emit(
                Op::LoadPlace {
                    dst,
                    place: local.reg,
                },
                span,
            );
            dst
        } else {
            local.reg
        };
        while *self.ty(reg) != target {
            let ValueType::Nullable(inner) = self.ty(reg) else {
                return Err(LowerError::invalid("invalid local refinement", span));
            };
            if inner.is_reference() {
                let dst = self.alloc(*inner.clone(), span)?;
                self.emit(Op::UnwrapAlias { dst, src: reg }, span);
                reg = dst;
            } else {
                reg = self.unwrap(reg, span)?;
            }
        }
        if snapshot {
            self.copy(reg, span)
        } else {
            Ok(reg)
        }
    }
    // Refinements belong to binding registers, never spelling. Shadowing cannot
    // borrow a different binding's proof; all reads still use checked unwrap.
    fn refine(&self, e: &Expr, truth: bool) -> BTreeMap<Register, ValueType> {
        let mut out = BTreeMap::new();
        if let ExprKind::Binary { op, left, right } = &e.kind {
            if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && truth == (*op == BinaryOp::Ne) {
                let value = if matches!(right.kind, ExprKind::Null) {
                    Some(left)
                } else if matches!(left.kind, ExprKind::Null) {
                    Some(right)
                } else {
                    None
                };
                if let Some(value) = value
                    && let Some(local) = self.lookup_expr(value).ok().flatten()
                    && let ValueType::Nullable(inner) = self.local_type(&local)
                {
                    out.insert(local.reg, *inner.clone());
                }
            } else if *op == BinaryOp::And && truth {
                out.extend(self.refine(left, true));
                out.extend(self.refine(right, true));
            }
        }
        out
    }
    fn collection_hint(&self, values: &[Expr]) -> Option<ValueType> {
        let ty = values.iter().filter_map(|e| self.operand_hint(e)).next()?;
        Some(
            if values.iter().any(|e| matches!(e.kind, ExprKind::Null))
                && !matches!(ty, ValueType::Nullable(_))
            {
                ValueType::Nullable(Box::new(ty))
            } else {
                ty
            },
        )
    }
    fn operand_hint(&self, e: &Expr) -> Option<ValueType> {
        if let Some(checked) = self.cx.semantics.expressions.get(&e.id)
            && let Ok(ty) = self.cx.value_type(
                &super::specialize::ty(&checked.ty, &self.cx.active_bindings),
                e.span,
            )
        {
            return Some(ty);
        }

        if self.cx.checked {
            return None;
        }
        match &e.kind {
            ExprKind::Vec(values) => Some(ValueType::List {
                element: Box::new(self.collection_hint(values)?),
            }),
            ExprKind::Array(values) => Some(ValueType::Array {
                element: Box::new(self.collection_hint(values)?),
                len: values.len(),
            }),
            ExprKind::Coalesce { left, .. } => {
                let ValueType::Nullable(inner) = self.operand_hint(left)? else {
                    return None;
                };
                Some(*inner)
            }
            ExprKind::Int(_) => Some(ValueType::int()),
            ExprKind::Float(_) => Some(ValueType::float()),
            ExprKind::Bool(_) => Some(ValueType::Bool),
            ExprKind::Char(_) => Some(ValueType::Char),
            ExprKind::String(_) => Some(ValueType::String),
            ExprKind::Path(path) if path.len() == 1 => self
                .lookup(&path[0])
                .map(|local| self.local_type(&local).clone()),
            ExprKind::Cast { ty, .. } => self.cx.value_type(ty, e.span).ok(),
            ExprKind::Unary { expr, .. } => self.operand_hint(expr),
            ExprKind::Binary { op, left, right } => {
                if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge
                        | BinaryOp::And
                        | BinaryOp::Or
                ) {
                    Some(ValueType::Bool)
                } else if crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right)
                } else {
                    self.operand_hint(left)
                }
            }
            ExprKind::Try(inner) => self.operand_hint(inner),
            ExprKind::Field { name, .. } if name == "message" => Some(ValueType::String),
            ExprKind::SafeField { name, .. } if name == "message" => {
                Some(ValueType::Nullable(Box::new(ValueType::String)))
            }
            ExprKind::Struct { name, .. } if self.cx.canonical(name) == "Error" => {
                Some(ValueType::Error)
            }
            ExprKind::Index { base, .. } => self.operand_hint(base)?.element().cloned(),
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                if let ExprKind::Field { base, name } = &callee.kind {
                    let ty = self.operand_hint(base);
                    match name.as_str() {
                        "message" => return Some(ValueType::String),
                        "len" => return Some(ValueType::int()),
                        "clone" => return ty,
                        "push" => return Some(ValueType::Unit),
                        "pop" | "get" => {
                            let ty = ty?;
                            if let ValueType::Weak { target } = ty {
                                if name == "get" {
                                    return Some(ValueType::Nullable(target));
                                }
                                return None;
                            }
                            let element = if ty == ValueType::String {
                                ValueType::Char
                            } else {
                                ty.element()?.clone()
                            };
                            return Some(ValueType::Nullable(Box::new(element)));
                        }
                        _ => {}
                    }
                }
                let path = self.call_path(callee).ok()??;
                let canonical = self.cx.canonical(&path);
                if canonical == "weak" && args.len() == 1 {
                    let target = self.operand_hint(&args[0].value)?;
                    if matches!(
                        target,
                        ValueType::List { .. } | ValueType::Slice { .. } | ValueType::Function(_)
                    ) {
                        return Some(ValueType::Weak {
                            target: Box::new(target),
                        });
                    }
                    return None;
                }
                if canonical == "Error" {
                    return Some(ValueType::Error);
                }
                if matches!(canonical.as_str(), "fs::readText" | "resource::readText") {
                    return Some(ValueType::String);
                }
                if path.len() == 1
                    && let Ok(ty) = self.cx.value_type(&Type::named(&path[0]), e.span)
                    && ty.is_numeric()
                {
                    return Some(ty);
                }
                let declaration = self.cx.declarations.get(&self.cx.canonical(&path))?;
                let names = declaration
                    .generics
                    .iter()
                    .map(|g| g.name.clone())
                    .collect();
                let mut bindings: BTreeMap<_, _> = declaration
                    .generics
                    .iter()
                    .zip(type_args)
                    .map(|(g, ty)| (g.name.clone(), ty.clone()))
                    .collect();
                if let Ok(ty) = self.cx.value_type(
                    &super::specialize::ty(&declaration.return_type, &bindings),
                    e.span,
                ) {
                    return Some(ty);
                }
                for (param, arg) in declaration.params.iter().zip(args) {
                    if let Some(actual) = self.operand_hint(&arg.value) {
                        infer_instance(&param.ty, &actual, &names, &mut bindings, e.span).ok()?;
                    }
                }
                self.cx
                    .value_type(
                        &super::specialize::ty(&declaration.return_type, &bindings),
                        e.span,
                    )
                    .ok()
            }
            _ => None,
        }
    }
    fn lookup_binding_local(&self, id: BindingId) -> Option<Local> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.by_id.get(&id))
            .cloned()
    }
    fn specialized_checked_type(&self, e: &Expr) -> Result<Type> {
        let checked = self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
            LowerError::unsupported("checked expression type is unavailable", e.span)
        })?;
        Ok(super::specialize::ty(&checked.ty, &self.cx.active_bindings))
    }
    fn canonical_actual_type(&self, actual: &Type, span: Span) -> Result<Type> {
        match self.cx.value_type(actual, span) {
            Ok(ty) => Ok(source_type(&ty)),
            Err(_) => Err(LowerError::unsupported(
                "generic function value needs a concrete function type context",
                span,
            )),
        }
    }
    fn infer_type_pattern(
        &self,
        pattern: &Type,
        actual: &Type,
        names: &BTreeSet<String>,
        bindings: &mut BTreeMap<String, Type>,
        span: Span,
    ) -> Result<()> {
        match (pattern, actual) {
            (Type::Named(name, args), actual) if args.is_empty() && names.contains(name) => {
                if matches!(actual, Type::Infer) {
                    return Err(LowerError::unsupported(
                        "generic function value needs a concrete function type context",
                        span,
                    ));
                }
                let actual = self.canonical_actual_type(actual, span)?;
                if let Some(existing) = bindings.get(name) {
                    let existing = self.canonical_actual_type(existing, span)?;
                    if existing != actual {
                        return Err(LowerError::invalid(
                            "conflicting generic instance types",
                            span,
                        ));
                    }
                } else {
                    bindings.insert(name.clone(), actual);
                }
            }
            (Type::Named(pattern_name, pattern_args), Type::Named(actual_name, actual_args))
                if pattern_name == actual_name && pattern_args.len() == actual_args.len() =>
            {
                for (pattern, actual) in pattern_args.iter().zip(actual_args) {
                    self.infer_type_pattern(pattern, actual, names, bindings, span)?;
                }
            }
            (Type::Function(pattern), Type::Function(actual))
                if pattern.params.len() == actual.params.len() =>
            {
                for (pattern, actual) in pattern.params.iter().zip(&actual.params) {
                    self.infer_type_pattern(&pattern.ty, &actual.ty, names, bindings, span)?;
                }
                self.infer_type_pattern(
                    &pattern.return_type,
                    &actual.return_type,
                    names,
                    bindings,
                    span,
                )?;
            }
            (Type::Nullable(pattern), Type::Nullable(actual)) => {
                self.infer_type_pattern(pattern.as_ref(), actual.as_ref(), names, bindings, span)?
            }
            (Type::Nullable(pattern), actual) if !matches!(actual, Type::Infer) => {
                self.infer_type_pattern(pattern.as_ref(), actual, names, bindings, span)?
            }
            (Type::Slice(pattern), Type::Slice(actual) | Type::Array(actual, _))
            | (Type::Array(pattern, _), Type::Array(actual, _)) => {
                self.infer_type_pattern(pattern.as_ref(), actual.as_ref(), names, bindings, span)?
            }
            (Type::Slice(pattern), Type::Named(name, args))
                if name == "List" && args.len() == 1 =>
            {
                self.infer_type_pattern(pattern.as_ref(), &args[0], names, bindings, span)?
            }
            _ => {}
        }
        Ok(())
    }
    fn infer_declaration_bindings(
        &self,
        declaration: &ast::Function,
        signature: &ast::FunctionType,
        receiver: Option<&Type>,
        bound: bool,
        span: Span,
    ) -> Result<BTreeMap<String, Type>> {
        let mut names: BTreeSet<String> = declaration
            .generics
            .iter()
            .map(|generic| generic.name.clone())
            .collect();
        names.insert("Self".into());
        let mut bindings = BTreeMap::new();
        if bound {
            let receiver = receiver.ok_or_else(|| {
                LowerError::invalid("bound method value has no receiver type", span)
            })?;
            if !declaration
                .params
                .first()
                .is_some_and(|parameter| parameter.name == "this")
            {
                return Err(LowerError::unsupported(
                    "receiverless static method values are not supported by bytecode",
                    span,
                ));
            }
            self.infer_type_pattern(
                &declaration.params[0].ty,
                receiver,
                &names,
                &mut bindings,
                span,
            )?;
            if declaration.params.len() - 1 != signature.params.len() {
                return Err(LowerError::invalid(
                    "bound method value parameter count mismatch",
                    span,
                ));
            }
            for (parameter, actual) in declaration.params[1..].iter().zip(&signature.params) {
                self.infer_type_pattern(&parameter.ty, &actual.ty, &names, &mut bindings, span)?;
            }
        } else {
            if declaration.params.len() != signature.params.len() {
                return Err(LowerError::invalid(
                    "function value parameter count mismatch",
                    span,
                ));
            }
            for (parameter, actual) in declaration.params.iter().zip(&signature.params) {
                self.infer_type_pattern(&parameter.ty, &actual.ty, &names, &mut bindings, span)?;
            }
        }
        self.infer_type_pattern(
            &declaration.return_type,
            signature.return_type.as_ref(),
            &names,
            &mut bindings,
            span,
        )?;
        for generic in &declaration.generics {
            if !bindings.contains_key(&generic.name) {
                return Err(LowerError::unsupported(
                    "generic function value requires a concrete function type context",
                    span,
                ));
            }
        }
        Ok(bindings)
    }
    fn is_function_value_expr(&self, e: &Expr) -> bool {
        let Some(checked) = self.cx.semantics.expressions.get(&e.id) else {
            return false;
        };
        if !matches!(e.kind, ExprKind::Path(_) | ExprKind::Field { .. }) {
            return false;
        }
        if let Some(Resolution::Symbol(symbol)) = checked.resolution {
            return self
                .cx
                .semantics
                .symbols
                .get(symbol.0 as usize)
                .is_some_and(|symbol| {
                    matches!(
                        symbol.kind,
                        crate::hir::SymbolKind::Function | crate::hir::SymbolKind::Method
                    )
                });
        }
        if !matches!(&checked.ty, Type::Function(_)) {
            return false;
        }
        if matches!(
            &checked.resolution,
            Some(Resolution::InterfaceMethod { .. })
        ) {
            return true;
        }
        matches!(&e.kind, ExprKind::Field { base, .. }
        if checked.resolution.is_none()
            && self.cx.semantics.expressions.get(&base.id).is_some_and(|base| {
                is_generic_receiver_type(&base.ty, self.cx.semantics)
            }))
    }
    fn function_value_expr(&mut self, e: &Expr) -> Result<Register> {
        let checked = self
            .cx
            .semantics
            .expressions
            .get(&e.id)
            .cloned()
            .ok_or_else(|| {
                LowerError::unsupported("function value has no checked expression", e.span)
            })?;
        let symbol = match checked.resolution.clone() {
            Some(Resolution::Symbol(symbol)) => symbol,
            _ => return self.interface_method_value_expr(e, &checked),
        };
        let symbol_name = self
            .cx
            .semantics
            .symbols
            .get(symbol.0 as usize)
            .ok_or_else(|| LowerError::invalid("invalid function symbol", e.span))?
            .name
            .clone();
        let declaration = self
            .cx
            .declarations
            .get(&symbol_name)
            .cloned()
            .ok_or_else(|| {
                LowerError::unsupported(
                    format!("callable `{symbol_name}` is not supported by bytecode"),
                    e.span,
                )
            })?;
        let specialized = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
        let ValueType::Function(callable) = self.cx.value_type(&specialized, e.span)? else {
            return Err(LowerError::invalid(
                "function value has a non-callable checked type",
                e.span,
            ));
        };
        let Type::Function(signature) = specialized else {
            return Err(LowerError::invalid(
                "function value has a non-callable checked type",
                e.span,
            ));
        };
        let bound = matches!(
            &e.kind,
            ExprKind::Field { base, .. } if self.cx.semantics.expressions.contains_key(&base.id)
        );
        if bound {
            let ExprKind::Field { base, .. } = &e.kind else {
                unreachable!("bound function value is a field")
            };
            self.bound_function_value(
                base.as_ref(),
                &symbol_name,
                &declaration,
                &signature,
                &callable,
                e.span,
            )
        } else {
            self.named_function_value(&symbol_name, &declaration, &signature, &callable, e.span)
        }
    }
    fn interface_method_value_expr(
        &mut self,
        e: &Expr,
        checked: &crate::hir::CheckedExpression,
    ) -> Result<Register> {
        let ExprKind::Field { base, name } = &e.kind else {
            return Err(LowerError::invalid(
                "interface method value requires a field expression",
                e.span,
            ));
        };
        let specialized = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
        let ValueType::Function(callable) = self.cx.value_type(&specialized, e.span)? else {
            return Err(LowerError::invalid(
                "interface method value has a non-callable checked type",
                e.span,
            ));
        };
        let receiver_type = self.specialized_checked_type(base)?;
        let receiver_value_ty = self.cx.value_type(&receiver_type, e.span)?;
        if !matches!(&receiver_value_ty, ValueType::Interface { .. })
            && !receiver_value_ty.is_struct()
        {
            return Err(LowerError::unsupported(
                "bound interface method receiver type is not supported by bytecode",
                e.span,
            ));
        }
        let rooted = self.rooted_storage(base);
        let forbidden = checked_root_binding(base, self.cx.semantics)
            .and_then(|id| self.cx.semantics.bindings.get(id.0 as usize))
            .is_some_and(|binding| binding.mode == BindingMode::Ref);
        let receiver = if rooted {
            self.place(base)?
        } else {
            self.expr(base, None)?
        };
        if rooted {
            let expected = ValueType::Place(Box::new(receiver_value_ty.clone()));
            if self.ty(receiver) != &expected {
                return Err(LowerError::invalid(
                    "bound interface method receiver type mismatch",
                    base.span,
                ));
            }
        } else if self.ty(receiver) != &receiver_value_ty {
            return Err(LowerError::invalid(
                "bound interface method receiver type mismatch",
                base.span,
            ));
        }
        let dst = self.alloc(ValueType::Function(callable.clone()), e.span)?;
        if forbidden {
            self.emit(
                Op::Trap {
                    message: "ref parameter views must not escape into a method value".into(),
                },
                e.span,
            );
            return Ok(dst);
        }
        let expected_function = ValueType::Function(callable);
        let instruction = self.emit(
            Op::BindInterfaceMethod {
                dst,
                receiver,
                place: rooted,
                candidates: Vec::new(),
            },
            e.span,
        );
        self.cx.interface_fixups.push(InterfaceFixup {
            function: self.cx.active_function,
            instruction,
            kind: InterfaceFixupKind::Bind {
                receiver_ty: receiver_value_ty,
                method_name: name.clone(),
                expected_function,
            },
            span: e.span,
        });
        Ok(dst)
    }
    fn named_function_value(
        &mut self,
        name: &str,
        declaration: &ast::Function,
        signature: &ast::FunctionType,
        callable: &ir::CallableType,
        span: Span,
    ) -> Result<Register> {
        let bindings =
            self.infer_declaration_bindings(declaration, signature, None, false, span)?;
        let function = self.cx.instance(name, &bindings, span)?;
        let dst = self.alloc(ValueType::Function(callable.clone()), span)?;
        self.emit(Op::MakeFunction { dst, function }, span);
        Ok(dst)
    }
    fn rooted_storage(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Path(path) if path.len() == 1 => self.lookup_expr(e).ok().flatten().is_some(),
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                self.rooted_storage(base.as_ref())
            }
            _ => false,
        }
    }
    fn bound_function_value(
        &mut self,
        base: &Expr,
        name: &str,
        declaration: &ast::Function,
        signature: &ast::FunctionType,
        callable: &ir::CallableType,
        span: Span,
    ) -> Result<Register> {
        let receiver_type = self.specialized_checked_type(base)?;
        let bindings = self.infer_declaration_bindings(
            declaration,
            signature,
            Some(&receiver_type),
            true,
            span,
        )?;
        let function = self.cx.instance(name, &bindings, span)?;
        let target_signature = self.cx.signatures[function as usize].clone();
        let receiver_parameter =
            target_signature.params.first().cloned().ok_or_else(|| {
                LowerError::invalid("bound method has no receiver parameter", span)
            })?;
        let rooted = self.rooted_storage(base);
        let forbidden = checked_root_binding(base, self.cx.semantics)
            .and_then(|id| self.cx.semantics.bindings.get(id.0 as usize))
            .is_some_and(|binding| binding.mode == BindingMode::Ref);
        let receiver = if rooted {
            self.place(base)?
        } else {
            self.expr(base, None)?
        };
        if rooted {
            if self.ty(receiver) != &receiver_parameter {
                return Err(LowerError::invalid(
                    "bound method receiver type mismatch",
                    base.span,
                ));
            }
        } else {
            let ValueType::Place(inner) = &receiver_parameter else {
                return Err(LowerError::invalid(
                    "bound method receiver parameter is not a place",
                    base.span,
                ));
            };
            if self.ty(receiver) != inner.as_ref() {
                return Err(LowerError::invalid(
                    "bound method receiver type mismatch",
                    base.span,
                ));
            }
        }
        let dst = self.alloc(ValueType::Function(callable.clone()), span)?;
        if forbidden {
            self.emit(
                Op::Trap {
                    message: "ref parameter views must not escape into a method value".into(),
                },
                span,
            );
            return Ok(dst);
        }
        self.emit(
            Op::BindMethod {
                dst,
                function,
                receiver,
                place: rooted,
            },
            span,
        );
        Ok(dst)
    }
    fn closure_value(&mut self, e: &Expr, callable: ir::CallableType) -> Result<Register> {
        if !self.cx.checked {
            return Err(LowerError::unsupported(
                "anonymous closures require checked semantic metadata",
                e.span,
            ));
        }
        let closure = self
            .cx
            .semantics
            .closures
            .get(&e.id)
            .cloned()
            .ok_or_else(|| LowerError::invalid("closure has no checked metadata", e.span))?;
        let (params, body, spawn) = match &e.kind {
            ExprKind::Closure { params, body, .. } => (params.clone(), body.clone(), false),
            ExprKind::Spawn(body) => (Vec::new(), body.clone(), true),
            _ => {
                return Err(LowerError::invalid(
                    "closure metadata on a non-closure expression",
                    e.span,
                ));
            }
        };
        let mut capture_registers = Vec::new();
        let mut capture_kinds = Vec::new();
        let mut capture_infos = Vec::new();
        for capture in &closure.captures {
            let local = self.lookup_binding_local(capture.binding).ok_or_else(|| {
                LowerError::invalid("closure capture binding is not in scope", e.span)
            })?;
            let payload = self.local_storage_type(&local).clone();
            let (binding_mode, binding_mutable) = self
                .cx
                .semantics
                .bindings
                .get(capture.binding.0 as usize)
                .map(|binding| (binding.mode, binding.mutable))
                .ok_or_else(|| LowerError::invalid("invalid checked capture binding", e.span))?;
            let place_type = ValueType::Place(Box::new(payload.clone()));
            let (kind, source) = match capture.mode {
                CaptureMode::Copy => {
                    let source = if local.place {
                        if self.ty(local.reg) != &place_type {
                            return Err(LowerError::invalid(
                                "closure capture storage type mismatch",
                                e.span,
                            ));
                        }
                        let dst = self.alloc(payload.clone(), e.span)?;
                        self.emit(
                            Op::LoadPlace {
                                dst,
                                place: local.reg,
                            },
                            e.span,
                        );
                        dst
                    } else {
                        if self.ty(local.reg) != &payload {
                            return Err(LowerError::invalid(
                                "closure capture storage type mismatch",
                                e.span,
                            ));
                        }
                        local.reg
                    };
                    (ir::CaptureKind::Copy, source)
                }
                CaptureMode::SharedCell => {
                    if !local.place || self.ty(local.reg) != &place_type {
                        return Err(LowerError::invalid(
                            "shared closure capture requires a place binding",
                            e.span,
                        ));
                    }
                    (ir::CaptureKind::SharedCell, local.reg)
                }
                CaptureMode::Borrowed => {
                    if binding_mode == BindingMode::Receiver {
                        let source = if local.place {
                            if self.ty(local.reg) != &place_type {
                                return Err(LowerError::invalid(
                                    "closure capture storage type mismatch",
                                    e.span,
                                ));
                            }
                            let dst = self.alloc(payload.clone(), e.span)?;
                            self.emit(
                                Op::LoadPlace {
                                    dst,
                                    place: local.reg,
                                },
                                e.span,
                            );
                            dst
                        } else {
                            if self.ty(local.reg) != &payload {
                                return Err(LowerError::invalid(
                                    "closure capture storage type mismatch",
                                    e.span,
                                ));
                            }
                            local.reg
                        };
                        (ir::CaptureKind::Copy, source)
                    } else {
                        if !local.place || self.ty(local.reg) != &place_type {
                            return Err(LowerError::invalid(
                                "borrowed closure capture requires a place binding",
                                e.span,
                            ));
                        }
                        (ir::CaptureKind::Borrowed, local.reg)
                    }
                }
            };
            capture_registers.push(source);
            capture_kinds.push(kind);
            capture_infos.push(ClosureCaptureInfo {
                binding: capture.binding,
                payload,
                mutable: binding_mutable,
            });
        }
        let function = self.cx.closure_instance(
            e.id,
            params,
            body,
            e.span,
            &callable,
            closure.params.clone(),
            capture_infos,
        )?;
        if spawn {
            if callable.throws
                && let Some(group) = self.task_groups.last_mut()
            {
                *group = true;
            }
            let dst = self.alloc(
                ValueType::Task {
                    result: Box::new(callable.return_type.as_ref().clone()),
                    throws: callable.throws,
                },
                e.span,
            )?;
            self.emit(
                Op::TaskSpawn {
                    dst,
                    function,
                    captures: capture_registers,
                    kinds: capture_kinds,
                },
                e.span,
            );
            return Ok(dst);
        }
        let dst = self.alloc(ValueType::Function(callable), e.span)?;
        self.emit(
            Op::MakeClosure {
                dst,
                function,
                captures: capture_registers,
                kinds: capture_kinds,
            },
            e.span,
        );
        Ok(dst)
    }
    fn callee_is_callable_value(&self, callee: &Expr) -> bool {
        if let Some(checked) = self.cx.semantics.expressions.get(&callee.id) {
            // Direct standard/builtin calls synthesize a callable type on their
            // callee during checking; they are dispatched by the builtin ABI.
            let direct_builtin = matches!(checked.resolution, Some(Resolution::Builtin(_)));
            if !direct_builtin {
                let ty = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
                if matches!(ty, Type::Function(_)) {
                    return true;
                }
            }
        }
        matches!(callee.kind, ExprKind::Path(_))
            && self
                .lookup_expr(callee)
                .ok()
                .flatten()
                .is_some_and(|local| matches!(self.local_type(&local), ValueType::Function(_)))
    }
    fn indirect_call(
        &mut self,
        callee: &Expr,
        type_args: &[Type],
        args: &[ast::Argument],
        span: Span,
    ) -> Result<Option<Register>> {
        if !self.callee_is_callable_value(callee) {
            return Ok(None);
        }
        if !type_args.is_empty() {
            return Err(LowerError::invalid(
                "function value does not accept generic arguments",
                span,
            ));
        }
        let callee_register = self.expr(callee, None)?;
        let ValueType::Function(signature) = self.ty(callee_register).clone() else {
            return Err(LowerError::invalid(
                "indirect call target is not callable",
                span,
            ));
        };
        if args.len() != signature.params.len() {
            return Err(LowerError::invalid(
                "callable argument count mismatch",
                span,
            ));
        }
        let mut registers = Vec::new();
        for (argument, parameter) in args.iter().zip(&signature.params) {
            let expected = if parameter.mutable {
                ValueType::Place(Box::new(parameter.ty.clone()))
            } else {
                parameter.ty.clone()
            };
            registers.push(self.parameter_argument(argument, &expected)?);
        }
        let dst = self.alloc((*signature.return_type).clone(), span)?;
        self.emit(
            Op::CallValue {
                dst,
                callee: callee_register,
                args: registers,
            },
            span,
        );
        Ok(Some(dst))
    }
    fn expr(&mut self, e: &Expr, expected: Option<&ValueType>) -> Result<Register> {
        let span = e.span;
        if let Some(Resolution::Variant { owner, tag }) = self
            .cx
            .semantics
            .expressions
            .get(&e.id)
            .and_then(|e| e.resolution.clone())
            && matches!(
                e.kind,
                ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Call { .. }
            )
        {
            let value = self.enum_construct(e, owner, tag)?;
            return self.coerce(value, expected, span);
        }
        let checked_hint = if expected.is_none()
            && matches!(
                e.kind,
                ExprKind::Int(_)
                    | ExprKind::UInt(_)
                    | ExprKind::Float(_)
                    | ExprKind::Array(_)
                    | ExprKind::Vec(_)
            ) {
            self.operand_hint(e)
        } else {
            None
        };
        let expected = expected.or(checked_hint.as_ref());
        // A declared View aliases its receiver's backing, not an Array value
        // snapshot. In narrowed nullable receivers this still checks null first.
        if let Some(ty @ ValueType::Slice { element }) = expected
            && self
                .operand_hint(e)
                .is_some_and(|actual| actual.element() == Some(element.as_ref()))
        {
            let src = self.receiver(e)?;
            return self.coerce(src, Some(ty), span);
        }
        // Literal arithmetic executes at payload width, then wraps exactly once
        // per nullable layer. It must not introduce nullable arithmetic ops.
        if let Some(ty @ ValueType::Nullable(_)) = expected
            && (crate::check::numeric_literal_expr(e)
                || matches!(e.kind, ExprKind::Array(_) | ExprKind::Vec(_)))
        {
            let reg = self.expr(e, Some(ty.payload()))?;
            return self.coerce(reg, expected, span);
        }
        if self.is_function_value_expr(e) {
            let reg = self.function_value_expr(e)?;
            return self.coerce(reg, expected, span);
        }
        let reg = match &e.kind {
            ExprKind::Int(n) => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Int { .. }))
                    .cloned()
                    .unwrap_or_else(ValueType::int);
                self.int_literal(*n, ty, span)?
            }
            ExprKind::UInt(n) => {
                let ty = ValueType::Int {
                    bits: 64,
                    signed: false,
                };
                if expected.is_none() {
                    // Checked source may obtain context from a method/callable
                    // that this VM cannot represent yet. Do not misclassify that
                    // feature boundary as an invalid user program.
                    return Err(LowerError::unsupported(
                        "uint64 context depends on an unsupported VM expression",
                        span,
                    ));
                }
                if expected != Some(&ty) {
                    return Err(LowerError::invalid(
                        "large positive integer literal requires an explicit uint64 context",
                        span,
                    ));
                }
                self.constant(ty, Constant::Int(*n), span)?
            }
            ExprKind::Float(n) => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Float { .. }))
                    .cloned()
                    .unwrap_or_else(ValueType::float);
                self.constant(ty, Constant::Float(*n), span)?
            }
            ExprKind::Bool(b) => self.constant(ValueType::Bool, Constant::Bool(*b), span)?,
            ExprKind::Char(c) => self.constant(ValueType::Char, Constant::Char(*c), span)?,
            ExprKind::String(s) => {
                self.constant(ValueType::String, Constant::String(s.clone()), span)?
            }
            ExprKind::Unit => self.constant(ValueType::Unit, Constant::Unit, span)?,
            ExprKind::Null => {
                let ty = expected
                    .filter(|ty| matches!(ty, ValueType::Nullable(_)))
                    .ok_or_else(|| {
                        LowerError::unsupported("null needs a concrete nullable context", span)
                    })?;
                self.constant(ty.clone(), Constant::Null, span)?
            }
            ExprKind::Coalesce { left, right } => {
                let storage_hint = if let Some(local) = self.lookup_expr(left)? {
                    let ty = self.local_storage_type(&local);
                    if matches!(ty, ValueType::Nullable(_)) {
                        Some(ty.clone())
                    } else {
                        None
                    }
                } else {
                    None
                };
                let l = self.expr(left, storage_hint.as_ref())?;
                let ValueType::Nullable(inner) = self.ty(l) else {
                    return Err(LowerError::invalid(
                        "?? requires nullable left operand",
                        span,
                    ));
                };
                let ty = *inner.clone();
                let dst = self.alloc(ty.clone(), span)?;
                let condition = self.alloc(ValueType::Bool, span)?;
                self.emit(
                    Op::IsNull {
                        dst: condition,
                        src: l,
                    },
                    span,
                );
                let branch = self.branch(condition, span);
                let yes = self.pc();
                let r = self.expr(right, Some(&ty))?;
                self.emit(Op::Copy { dst, src: r }, span);
                let skip = self.jump(span);
                let no = self.pc();
                let value = self.unwrap(l, span)?;
                self.emit(Op::Copy { dst, src: value }, span);
                let end = self.pc();
                self.patch_branch(branch, yes, no);
                self.patch_jump(skip, end);
                dst
            }
            ExprKind::Path(path) => {
                if let Some(local) = self.lookup_expr(e)? {
                    // Snapshot value reads before later operands/arguments run.
                    self.local_read(&local, true, span)?
                } else if path
                    .iter()
                    .any(|p| matches!(p.as_str(), "None" | "Some" | "Ok" | "Err"))
                {
                    return Err(LowerError::unsupported(
                        "enum values are not supported by bytecode",
                        span,
                    ));
                } else if path
                    .first()
                    .is_some_and(|n| self.cx.unsupported_names.contains(n))
                {
                    return Err(LowerError::unsupported(
                        "enum/namespace values are not supported by bytecode",
                        span,
                    ));
                } else if matches!(
                    self.cx
                        .semantics
                        .expressions
                        .get(&e.id)
                        .and_then(|checked| checked.resolution.as_ref()),
                    Some(Resolution::Builtin(_))
                ) {
                    return Err(LowerError::unsupported(
                        "first-class standard functions are not supported by bytecode",
                        span,
                    ));
                } else if self.cx.declarations.contains_key(&self.cx.canonical(path)) {
                    return Err(LowerError::unsupported(
                        "first-class functions are not supported by bytecode",
                        span,
                    ));
                } else {
                    return Err(LowerError::invalid(
                        format!("unknown scalar value `{}`", path.join("::")),
                        span,
                    ));
                }
            }
            ExprKind::Array(values) | ExprKind::Vec(values)
                if matches!(e.kind, ExprKind::Array(_))
                    || matches!(expected, Some(ValueType::Array { .. })) =>
            {
                let mut elem = expected
                    .and_then(ValueType::element)
                    .cloned()
                    .or_else(|| self.collection_hint(values));
                let mut regs = Vec::new();
                for value in values {
                    let r = self.expr(value, elem.as_ref())?;
                    if elem.is_none() {
                        elem = Some(self.ty(r).clone());
                    }
                    regs.push(r);
                }
                let elem = elem.ok_or_else(|| {
                    LowerError::unsupported(
                        "empty array needs an element type annotation for bytecode",
                        span,
                    )
                })?;
                let dst = self.alloc(
                    ValueType::Array {
                        element: Box::new(elem),
                        len: values.len(),
                    },
                    span,
                )?;
                self.emit(Op::Array { dst, values: regs }, span);
                dst
            }
            ExprKind::Vec(values) => {
                let mut element = expected
                    .and_then(ValueType::element)
                    .cloned()
                    .or_else(|| self.collection_hint(values));
                let mut registers = Vec::new();
                for value in values {
                    let r = self.expr(value, element.as_ref())?;
                    if element.is_none() {
                        element = Some(self.ty(r).clone());
                    }
                    registers.push(r);
                }
                let element = element.ok_or_else(|| {
                    LowerError::invalid("empty List needs a concrete element type", span)
                })?;
                let dst = self.alloc(
                    ValueType::List {
                        element: Box::new(element),
                    },
                    span,
                )?;
                self.emit(
                    Op::List {
                        dst,
                        values: registers,
                    },
                    span,
                );
                dst
            }
            ExprKind::Unary { op, expr } => {
                if *op == UnaryOp::Neg
                    && let ExprKind::Int(n) = expr.kind
                    && let Some(ty @ ValueType::Int { .. }) = expected
                {
                    let n = n
                        .checked_neg()
                        .ok_or_else(|| LowerError::invalid("negative literal overflow", span))?;
                    return self.int_literal(n, ty.clone(), span);
                }
                let src = self.expr(expr, expected.map(ValueType::payload))?;
                match op {
                    UnaryOp::Neg if self.ty(src).is_numeric() => {}
                    UnaryOp::Not if *self.ty(src) == ValueType::Bool => {}
                    _ => return Err(LowerError::invalid("invalid unary operand type", span)),
                }
                let dst = self.alloc(self.ty(src).clone(), span)?;
                self.emit(Op::Unary { dst, op: *op, src }, span);
                dst
            }
            ExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or),
                left,
                right,
            } => {
                let l = self.expr(left, Some(&ValueType::Bool))?;
                let dst = self.copy(l, span)?;
                let branch = self.branch(l, span);
                let rhs = self.pc();
                self.refinements
                    .push(self.refine(left, *op == BinaryOp::And));
                let r = self.expr(right, Some(&ValueType::Bool))?;
                self.refinements.pop();
                self.emit(Op::Copy { dst, src: r }, span);
                let end = self.pc();
                if *op == BinaryOp::And {
                    self.patch_branch(branch, rhs, end);
                } else {
                    self.patch_branch(branch, end, rhs);
                }
                dst
            }
            ExprKind::Binary { op, left, right }
                if matches!(op, BinaryOp::Eq | BinaryOp::Ne)
                    && (matches!(left.kind, ExprKind::Null)
                        || matches!(right.kind, ExprKind::Null)) =>
            {
                let value = if matches!(left.kind, ExprKind::Null) {
                    right
                } else {
                    left
                };
                let src = if matches!(value.kind, ExprKind::Null) {
                    self.constant(
                        ValueType::Nullable(Box::new(ValueType::Unit)),
                        Constant::Null,
                        span,
                    )?
                } else {
                    self.expr(value, None)?
                };
                let dst = self.alloc(ValueType::Bool, span)?;
                self.emit(Op::IsNull { dst, src }, span);
                if *op == BinaryOp::Ne {
                    let result = self.alloc(ValueType::Bool, span)?;
                    self.emit(
                        Op::Unary {
                            dst: result,
                            op: UnaryOp::Not,
                            src: dst,
                        },
                        span,
                    );
                    result
                } else {
                    dst
                }
            }
            ExprKind::Binary { op, left, right } => {
                let hint = if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::Ne
                        | BinaryOp::Lt
                        | BinaryOp::Le
                        | BinaryOp::Gt
                        | BinaryOp::Ge
                ) {
                    None
                } else {
                    expected.map(ValueType::payload)
                };
                let rhs_hint = if !hint.is_some_and(ValueType::is_numeric)
                    && crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right)
                } else {
                    None
                };
                let l = self.expr(left, rhs_hint.as_ref().or(hint))?;
                let ty = self.ty(l).clone();
                let r = self.expr(right, Some(&ty))?;
                self.binary(*op, l, r, span)?
            }
            ExprKind::Cast { expr, ty } => {
                let ty = self.cx.value_type(ty, span)?;
                let interface_target =
                    matches!(ty.payload(), ValueType::Interface { .. } | ValueType::Error);
                let collection_interface = matches!(
                    &ty,
                    ValueType::List { element }
                        | ValueType::Array { element, .. }
                        | ValueType::Slice { element }
                        if matches!(
                            element.payload(),
                            ValueType::Interface { .. } | ValueType::Error
                        )
                );
                if matches!(
                    ty,
                    ValueType::Array { .. }
                        | ValueType::Function(_)
                        | ValueType::Slice { .. }
                        | ValueType::Struct { .. }
                        | ValueType::StructRef { .. }
                        | ValueType::Enum { .. }
                        | ValueType::EnumRef { .. }
                ) || interface_target
                    || collection_interface
                {
                    self.expr(expr, Some(&ty))?
                } else {
                    let raw = ValueType::Int {
                        bits: 64,
                        signed: false,
                    };
                    let hint = matches!(expr.kind, ExprKind::UInt(_)).then_some(&raw);
                    let src = self.expr(expr, hint)?;
                    if !valid_scalar_cast(self.ty(src), &ty) {
                        return Err(LowerError::invalid("unsupported scalar conversion", span));
                    }
                    let dst = self.alloc(ty, span)?;
                    self.emit(Op::Cast { dst, src }, span);
                    dst
                }
            }
            ExprKind::Index { base, index } => self.index(base, index, span)?,
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                let direct_candidate =
                    matches!(callee.kind, ExprKind::Path(_) | ExprKind::Field { .. });
                if let Some(reg) = self.checked_method_call(e, callee, args)? {
                    reg
                } else if direct_candidate && let Some(reg) = self.checked_call(e, args)? {
                    reg
                } else if let Some(reg) = self.interface_method_call(e, callee, args)? {
                    reg
                } else if let Some(reg) = self.indirect_call(callee, type_args, args, span)? {
                    reg
                } else {
                    self.call(callee, type_args, args, span, expected)?
                }
            }
            ExprKind::Struct { fields, .. }
                if self.cx.semantics.struct_constructions.contains_key(&e.id) =>
            {
                let checked = self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
                    LowerError::invalid("missing checked struct expression", span)
                })?;
                let ty = self.cx.value_type(
                    &super::specialize::ty(&checked.ty, &self.cx.active_bindings),
                    span,
                )?;
                let Some((symbol, layout)) = self.cx.struct_definition(&ty) else {
                    return Err(LowerError::unsupported(
                        "struct constructor collides with a builtin type",
                        span,
                    ));
                };
                let construction = self.cx.semantics.struct_constructions[&e.id].clone();
                if construction.owner.0 != symbol || construction.fields.len() != layout.len() {
                    return Err(LowerError::invalid(
                        "checked struct constructor layout mismatch",
                        span,
                    ));
                }
                let mut values = vec![None; layout.len()];
                for ((_, expression), (index, node)) in fields.iter().zip(&construction.fields) {
                    if expression.id != *node {
                        return Err(LowerError::invalid(
                            "checked struct field identity mismatch",
                            span,
                        ));
                    }
                    let field = layout.get(*index).ok_or_else(|| {
                        LowerError::invalid("checked struct field index out of bounds", span)
                    })?;
                    let value = self.expr(expression, Some(&field.ty))?;
                    if values[*index].replace(value).is_some() {
                        return Err(LowerError::invalid("duplicate checked struct field", span));
                    }
                }
                let values = values
                    .into_iter()
                    .map(|v| {
                        v.ok_or_else(|| LowerError::invalid("missing checked struct field", span))
                    })
                    .collect::<Result<Vec<_>>>()?;
                let dst = self.alloc(ty, span)?;
                self.emit(Op::Struct { dst, values }, span);
                dst
            }
            ExprKind::Field { base, .. }
                if matches!(
                    self.cx
                        .semantics
                        .expressions
                        .get(&e.id)
                        .and_then(|e| e.resolution.as_ref()),
                    Some(Resolution::Field { .. })
                ) =>
            {
                let base = self.receiver(base)?;
                let (field, ty) = self.struct_field(e, base)?;
                let dst = self.alloc(ty, span)?;
                self.emit(Op::Field { dst, base, field }, span);
                dst
            }
            ExprKind::Struct { name, fields } if self.cx.canonical(name) == "Error" => {
                if fields.len() != 1 || fields[0].0 != "message" {
                    return Err(LowerError::invalid(
                        "standard Error requires message string",
                        span,
                    ));
                }
                let message = self.expr(&fields[0].1, Some(&ValueType::String))?;
                let dst = self.alloc(ValueType::Error, span)?;
                self.emit(Op::ErrorNew { dst, message }, span);
                dst
            }
            ExprKind::SafeField { base, .. }
                if matches!(
                    self.cx
                        .semantics
                        .expressions
                        .get(&e.id)
                        .and_then(|e| e.resolution.as_ref()),
                    Some(Resolution::Field { .. })
                ) =>
            {
                let src = self.expr(base, None)?;
                let result = self.cx.value_type(
                    &super::specialize::ty(
                        &self.cx.semantics.expressions[&e.id].ty,
                        &self.cx.active_bindings,
                    ),
                    span,
                )?;
                if let ValueType::Nullable(inner) = self.ty(src) {
                    let inner = *inner.clone();
                    let dst = self.alloc(result.clone(), span)?;
                    let null = self.alloc(ValueType::Bool, span)?;
                    self.emit(Op::IsNull { dst: null, src }, span);
                    let branch = self.branch(null, span);
                    let yes = self.pc();
                    self.emit(
                        Op::Constant {
                            dst,
                            value: Constant::Null,
                        },
                        span,
                    );
                    let skip = self.jump(span);
                    let no = self.pc();
                    let payload = self.alloc(inner, span)?;
                    self.emit(Op::UnwrapAlias { dst: payload, src }, span);
                    let (field, ty) = self.struct_field(e, payload)?;
                    let value = self.alloc(ty, span)?;
                    self.emit(
                        Op::Field {
                            dst: value,
                            base: payload,
                            field,
                        },
                        span,
                    );
                    let value = self.coerce(value, Some(&result), span)?;
                    self.emit(Op::Copy { dst, src: value }, span);
                    let end = self.pc();
                    self.patch_branch(branch, yes, no);
                    self.patch_jump(skip, end);
                    dst
                } else {
                    let (field, ty) = self.struct_field(e, src)?;
                    let value = self.alloc(ty, span)?;
                    self.emit(
                        Op::Field {
                            dst: value,
                            base: src,
                            field,
                        },
                        span,
                    );
                    self.coerce(value, Some(&result), span)?
                }
            }
            ExprKind::SafeField { base, name } if name == "message" => {
                let src = self.expr(base, None)?;
                let dst = self.alloc(ValueType::Nullable(Box::new(ValueType::String)), span)?;
                if let ValueType::Nullable(inner) = self.ty(src).clone() {
                    let null = self.alloc(ValueType::Bool, span)?;
                    self.emit(Op::IsNull { dst: null, src }, span);
                    let branch = self.branch(null, span);
                    let yes = self.pc();
                    self.emit(
                        Op::Constant {
                            dst,
                            value: Constant::Null,
                        },
                        span,
                    );
                    let skip = self.jump(span);
                    let no = self.pc();
                    let payload = self.alloc(*inner, span)?;
                    self.emit(Op::Unwrap { dst: payload, src }, span);
                    let message = self.alloc(ValueType::String, span)?;
                    self.emit(
                        Op::ErrorMessage {
                            dst: message,
                            src: payload,
                        },
                        span,
                    );
                    self.emit(Op::Wrap { dst, src: message }, span);
                    let end = self.pc();
                    self.patch_branch(branch, yes, no);
                    self.patch_jump(skip, end);
                } else {
                    let message = self.alloc(ValueType::String, span)?;
                    self.emit(Op::ErrorMessage { dst: message, src }, span);
                    self.emit(Op::Wrap { dst, src: message }, span);
                }
                dst
            }
            ExprKind::Closure { .. } => {
                let checked = self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
                    LowerError::unsupported("closure has no checked expression type", span)
                })?;
                let specialized = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
                let ValueType::Function(callable) = self.cx.value_type(&specialized, span)? else {
                    return Err(LowerError::invalid(
                        "closure has a non-callable checked type",
                        span,
                    ));
                };
                self.closure_value(e, callable)?
            }
            ExprKind::Spawn(_) => {
                let checked =
                    self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
                        LowerError::unsupported("spawn has no checked type", span)
                    })?;
                let specialized = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
                let ValueType::Task { result, throws } = self.cx.value_type(&specialized, span)?
                else {
                    return Err(LowerError::invalid(
                        "spawn has a non-task checked type",
                        span,
                    ));
                };
                self.closure_value(
                    e,
                    ir::CallableType {
                        params: Vec::new(),
                        return_type: result,
                        throws,
                    },
                )?
            }
            ExprKind::Try(inner) => self.expr(inner, expected)?,
            ExprKind::Field { base, name } if name == "message" => {
                let src = self.expr(base, Some(&ValueType::Error))?;
                let dst = self.alloc(ValueType::String, span)?;
                self.emit(Op::ErrorMessage { dst, src }, span);
                dst
            }
            ExprKind::Array(_)
            | ExprKind::Struct { .. }
            | ExprKind::SafeField { .. }
            | ExprKind::Field { .. }
            | ExprKind::Range { .. } => {
                return Err(LowerError::unsupported(
                    "expression feature is not supported by bytecode",
                    span,
                ));
            }
        };
        self.coerce(reg, expected, span)
    }
    fn enum_construct(&mut self, e: &Expr, owner: SymbolId, tag: usize) -> Result<Register> {
        let checked =
            self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
                LowerError::invalid("enum constructor has no checked type", e.span)
            })?;
        let ty = self.cx.value_type(
            &super::specialize::ty(&checked.ty, &self.cx.active_bindings),
            e.span,
        )?;
        let Some((symbol, variants)) = self.cx.enum_definition(&ty) else {
            return Err(LowerError::invalid(
                "enum constructor must have an enum type",
                e.span,
            ));
        };
        if symbol != owner.0 {
            return Err(LowerError::invalid(
                "checked enum constructor owner mismatch",
                e.span,
            ));
        }
        let variant = variants
            .get(tag)
            .ok_or_else(|| LowerError::invalid("checked enum tag out of bounds", e.span))?;
        let args: &[ast::Argument] = match &e.kind {
            ExprKind::Call { args, .. } => args,
            ExprKind::Path(_) | ExprKind::Field { .. } => &[],
            _ => {
                return Err(LowerError::invalid(
                    "invalid checked enum constructor",
                    e.span,
                ));
            }
        };
        if args.len() != variant.payload.len() || args.iter().any(|a| a.mutable) {
            return Err(LowerError::invalid(
                "enum constructor payload count/mode mismatch",
                e.span,
            ));
        }
        let mut values = Vec::new();
        for (arg, ty) in args.iter().zip(&variant.payload) {
            values.push(self.expr(&arg.value, Some(ty))?);
        }
        let tag =
            u32::try_from(tag).map_err(|_| LowerError::invalid("enum tag overflow", e.span))?;
        let dst = self.alloc(ty, e.span)?;
        self.emit(Op::Enum { dst, tag, values }, e.span);
        Ok(dst)
    }
    fn int_literal(&mut self, n: i64, ty: ValueType, span: Span) -> Result<Register> {
        let ValueType::Int { bits, signed } = ty else {
            unreachable!("integer literal type")
        };
        let fits = if signed {
            bits == 64 || (n >= -(1_i64 << (bits - 1)) && n < (1_i64 << (bits - 1)))
        } else {
            n >= 0 && (bits == 64 || (n as u64) < (1_u64 << bits))
        };
        if !fits {
            return Err(LowerError::invalid(
                "integer literal does not fit expected type",
                span,
            ));
        }
        self.constant(ty, Constant::Int(n as u64), span)
    }
    fn struct_field(&self, expression: &Expr, base: Register) -> Result<(u32, ValueType)> {
        let Some(Resolution::Field { owner, index }) = self
            .cx
            .semantics
            .expressions
            .get(&expression.id)
            .and_then(|e| e.resolution.as_ref())
        else {
            return Err(LowerError::invalid(
                "field has no checked declaration identity",
                expression.span,
            ));
        };
        let ty = self.ty(base);
        let symbol = match ty {
            ValueType::Struct { symbol, .. } | ValueType::StructRef { symbol, .. } => symbol,
            _ => {
                return Err(LowerError::unsupported(
                    "field receiver needs a struct layout",
                    expression.span,
                ));
            }
        };
        if *symbol != owner.0 {
            return Err(LowerError::invalid(
                "checked field owner does not match receiver",
                expression.span,
            ));
        }
        let field_ty = self.cx.struct_field_type(ty, *index).ok_or_else(|| {
            LowerError::invalid("checked field index out of bounds", expression.span)
        })?;
        let index = u32::try_from(*index)
            .map_err(|_| LowerError::invalid("field index overflow", expression.span))?;
        Ok((index, field_ty))
    }
    fn place_field_info(
        &self,
        expression: &Expr,
        base_place: Register,
    ) -> Result<(u32, ValueType)> {
        let Some(Resolution::Field { owner, index }) = self
            .cx
            .semantics
            .expressions
            .get(&expression.id)
            .and_then(|checked| checked.resolution.as_ref())
        else {
            return Err(LowerError::invalid(
                "field has no checked declaration identity",
                expression.span,
            ));
        };
        let ValueType::Place(inner) = self.ty(base_place) else {
            return Err(LowerError::invalid(
                "field place base must be a place",
                expression.span,
            ));
        };
        let symbol = match inner.as_ref() {
            ValueType::Struct { symbol, .. } | ValueType::StructRef { symbol, .. } => symbol,
            _ => {
                return Err(LowerError::unsupported(
                    "field place base needs a struct layout",
                    expression.span,
                ));
            }
        };
        if *symbol != owner.0 {
            return Err(LowerError::invalid(
                "checked field owner does not match receiver",
                expression.span,
            ));
        }
        let field_ty = self.cx.struct_field_type(inner, *index).ok_or_else(|| {
            LowerError::invalid("checked field index out of bounds", expression.span)
        })?;
        let index = u32::try_from(*index)
            .map_err(|_| LowerError::invalid("field index overflow", expression.span))?;
        Ok((index, field_ty))
    }
    // Build a location handle for an addressable expression, evaluating any
    // index expressions exactly once in source order. Temporary values become
    // fresh root cells so callers can treat every location uniformly.
    fn place(&mut self, e: &Expr) -> Result<Register> {
        let span = e.span;
        if let Some(local) = self.lookup_expr(e)? {
            if local.place {
                let narrowed = self.local_type(&local).clone();
                let plain = matches!(
                    self.ty(local.reg),
                    ValueType::Place(inner) if inner.as_ref() == &narrowed
                );
                if plain {
                    return Ok(local.reg);
                }
                // A nullable binding narrowed by a null check still needs a
                // Place(Payload) handle. Loading the payload aliases its backing
                // for reference payloads, so a fresh root cell preserves writes.
                let src = self.local_read(&local, false, span)?;
                let ty = self.ty(src).clone();
                if matches!(ty, ValueType::Place(_)) {
                    return Err(LowerError::invalid(
                        "narrowed location value has a place type",
                        span,
                    ));
                }
                let dst = self.alloc(ValueType::Place(Box::new(ty)), span)?;
                self.emit(Op::PlaceNew { dst, src }, span);
                return Ok(dst);
            }
            let src = self.local_read(&local, true, span)?;
            let ty = self.ty(src).clone();
            let dst = self.alloc(ValueType::Place(Box::new(ty)), span)?;
            self.emit(Op::PlaceNew { dst, src }, span);
            return Ok(dst);
        }
        if let ExprKind::Field { base, .. } = &e.kind {
            let is_field = matches!(
                self.cx
                    .semantics
                    .expressions
                    .get(&e.id)
                    .and_then(|checked| checked.resolution.as_ref()),
                Some(Resolution::Field { .. })
            );
            if is_field {
                let base_place = self.place(base)?;
                let (field, ty) = self.place_field_info(e, base_place)?;
                let dst = self.alloc(ValueType::Place(Box::new(ty)), span)?;
                self.emit(
                    Op::PlaceField {
                        dst,
                        base: base_place,
                        field,
                    },
                    span,
                );
                return Ok(dst);
            }
        }
        if let ExprKind::Index { base, index } = &e.kind
            && !matches!(index.kind, ExprKind::Range { .. })
        {
            let base_place = self.place(base)?;
            let element = {
                let ValueType::Place(inner) = self.ty(base_place) else {
                    return Err(LowerError::invalid(
                        "index place base must be a place",
                        span,
                    ));
                };
                match inner.as_ref() {
                    ValueType::Array { element, .. }
                    | ValueType::List { element }
                    | ValueType::Slice { element } => (**element).clone(),
                    ValueType::String => {
                        return Err(LowerError::invalid(
                            "string index locations are immutable",
                            span,
                        ));
                    }
                    _ => {
                        return Err(LowerError::invalid(
                            "index place base must be a collection",
                            span,
                        ));
                    }
                }
            };
            let index_reg = self.expr(index, None)?;
            self.integer(index_reg, span)?;
            let dst = self.alloc(ValueType::Place(Box::new(element)), span)?;
            self.emit(
                Op::PlaceIndex {
                    dst,
                    base: base_place,
                    index: index_reg,
                },
                span,
            );
            return Ok(dst);
        }
        let mut value = self.expr(e, None)?;
        if self.preserve.contains(&value) {
            value = self.copy(value, span)?;
        }
        let ty = self.ty(value).clone();
        if matches!(ty, ValueType::Place(_)) {
            return Err(LowerError::invalid(
                "expression produced a location where a value was expected",
                span,
            ));
        }
        let dst = self.alloc(ValueType::Place(Box::new(ty)), span)?;
        self.emit(Op::PlaceNew { dst, src: value }, span);
        Ok(dst)
    }
    // Array receivers must not be Copy'd: slicing and updates refer to backing.
    fn receiver(&mut self, e: &Expr) -> Result<Register> {
        if let Some(local) = self.lookup_expr(e)? {
            return self.local_read(&local, false, e.span);
        }
        if let ExprKind::Field { base, .. } = &e.kind
            && matches!(
                self.cx
                    .semantics
                    .expressions
                    .get(&e.id)
                    .and_then(|e| e.resolution.as_ref()),
                Some(Resolution::Field { .. })
            )
        {
            let base = self.receiver(base)?;
            let (field, ty) = self.struct_field(e, base)?;
            let dst = self.alloc(ty, e.span)?;
            self.emit(Op::ProjectField { dst, base, field }, e.span);
            return Ok(dst);
        }
        if let ExprKind::Index { base, index } = &e.kind
            && !matches!(index.kind, ExprKind::Range { .. })
            && self.operand_hint(e).is_some_and(|ty| {
                matches!(
                    ty,
                    ValueType::Array { .. }
                        | ValueType::Struct { .. }
                        | ValueType::StructRef { .. }
                )
            })
        {
            let base = self.receiver(base)?;
            let ty = self.ty(base).element().cloned().ok_or_else(|| {
                LowerError::invalid("projected receiver is not a collection", e.span)
            })?;
            if matches!(
                ty,
                ValueType::Array { .. } | ValueType::Struct { .. } | ValueType::StructRef { .. }
            ) {
                let index = self.expr(index, None)?;
                self.integer(index, e.span)?;
                let dst = self.alloc(ty, e.span)?;
                self.emit(Op::ProjectIndex { dst, base, index }, e.span);
                return Ok(dst);
            }
        }
        let r = self.expr(e, None)?;
        if matches!(e.kind, ExprKind::Index { .. }) && matches!(self.ty(r), ValueType::Array { .. })
        {
            return Err(LowerError::unsupported(
                "nested array backing projections require a reference opcode",
                e.span,
            ));
        }
        Ok(r)
    }
    fn index(&mut self, base: &Expr, index: &Expr, span: Span) -> Result<Register> {
        let base = self.receiver(base)?;
        let elem = if *self.ty(base) == ValueType::String {
            ValueType::Char
        } else {
            self.ty(base).element().cloned().ok_or_else(|| {
                LowerError::invalid("index base must be an array, slice or string", span)
            })?
        };
        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &index.kind
        {
            if *self.ty(base) == ValueType::String {
                return Err(LowerError::unsupported(
                    "string slicing is not supported",
                    span,
                ));
            }
            if *inclusive && end.is_none() {
                return Err(LowerError::invalid(
                    "inclusive slice needs an end",
                    index.span,
                ));
            }
            let start = start.as_ref().map(|e| self.bound(e)).transpose()?;
            let end = end.as_ref().map(|e| self.bound(e)).transpose()?;
            let dst = self.alloc(
                ValueType::Slice {
                    element: Box::new(elem),
                },
                span,
            )?;
            self.emit(
                Op::Slice {
                    dst,
                    base,
                    start,
                    end,
                    inclusive: *inclusive,
                },
                span,
            );
            Ok(dst)
        } else {
            let index = self.expr(index, None)?;
            self.integer(index, span)?;
            let dst = self.alloc(elem, span)?;
            self.emit(Op::Index { dst, base, index }, span);
            Ok(dst)
        }
    }
    fn bound(&mut self, e: &Expr) -> Result<Register> {
        let src = self.expr(e, None)?;
        self.integer(src, e.span)?;
        if *self.ty(src) == ValueType::int() {
            return Ok(src);
        }
        let dst = self.alloc(ValueType::int(), e.span)?;
        // Reference range endpoints use signed i64, including u64 bit patterns.
        self.emit(Op::Cast { dst, src }, e.span);
        Ok(dst)
    }
    fn call_path(&self, e: &Expr) -> Result<Option<Vec<String>>> {
        Ok(match &e.kind {
            ExprKind::Path(path) if !path.is_empty() && self.lookup_expr(e)?.is_none() => {
                Some(path.clone())
            }
            ExprKind::Field { base, name } => {
                let Some(mut path) = self.call_path(base)? else {
                    return Ok(None);
                };
                path.push(name.clone());
                Some(path)
            }
            _ => None,
        })
    }
    fn specialized_call_generic_args(
        &self,
        checked: &crate::hir::CheckedExpression,
        span: Span,
    ) -> Result<Vec<Type>> {
        let mut method_args = Vec::new();
        for argument in &checked.generic_args {
            let specialized = super::specialize::ty(argument, &self.cx.active_bindings);
            let concrete = self.cx.value_type(&specialized, span)?;
            method_args.push(source_type(&concrete));
        }
        Ok(method_args)
    }
    fn checked_call_result_type(&self, e: &Expr) -> Result<ValueType> {
        let checked = self.cx.semantics.expressions.get(&e.id).ok_or_else(|| {
            LowerError::invalid("method call has no checked expression type", e.span)
        })?;
        let specialized = super::specialize::ty(&checked.ty, &self.cx.active_bindings);
        self.cx.value_type(&specialized, e.span)
    }
    fn interface_method_call(
        &mut self,
        e: &Expr,
        callee: &Expr,
        args: &[ast::Argument],
    ) -> Result<Option<Register>> {
        let ExprKind::Field { base, name } = &callee.kind else {
            return Ok(None);
        };
        let Some(base_checked) = self.cx.semantics.expressions.get(&base.id).cloned() else {
            return Ok(None);
        };
        let callee_resolution = self
            .cx
            .semantics
            .expressions
            .get(&callee.id)
            .and_then(|checked| checked.resolution.clone());
        let interface_resolution =
            matches!(callee_resolution, Some(Resolution::InterfaceMethod { .. }));
        let generic_base = is_generic_receiver_type(&base_checked.ty, self.cx.semantics);
        if !interface_resolution && !generic_base {
            return Ok(None);
        }
        let receiver_type = super::specialize::ty(&base_checked.ty, &self.cx.active_bindings);
        if let Type::Named(receiver_name, receiver_args) = &receiver_type
            && let Some(interface_name) = self.cx.resolve_interface_name(receiver_name)
        {
            let mut interface_args = Vec::with_capacity(receiver_args.len());
            for argument in receiver_args {
                let specialized = super::specialize::ty(argument, &self.cx.active_bindings);
                let concrete = self.cx.value_type(&specialized, e.span)?;
                interface_args.push(source_type(&concrete));
            }
            return self
                .interface_dispatch_call(e, base, &interface_name, &interface_args, name, args)
                .map(Some);
        }
        if interface_resolution {
            return Err(LowerError::unsupported(
                "interface method receiver has no supported bytecode type",
                e.span,
            ));
        }
        self.concrete_bound_method_call(e, base, name, args, &receiver_type)
            .map(Some)
    }
    fn concrete_bound_method_call(
        &mut self,
        e: &Expr,
        base: &Expr,
        method_name: &str,
        args: &[ast::Argument],
        receiver_type: &Type,
    ) -> Result<Register> {
        let receiver_value_ty = self.cx.value_type(receiver_type, e.span)?;
        if !receiver_value_ty.is_struct() {
            return Err(LowerError::unsupported(
                "generic bound method receiver needs a concrete struct",
                e.span,
            ));
        }
        let call_checked = self
            .cx
            .semantics
            .expressions
            .get(&e.id)
            .cloned()
            .ok_or_else(|| {
                LowerError::invalid("generic method call has no checked expression", e.span)
            })?;
        let method_args = self.specialized_call_generic_args(&call_checked, e.span)?;
        let (key, declaration, owner_count) =
            self.cx
                .concrete_method_parts(&receiver_value_ty, method_name, e.span)?;
        let bindings = self.cx.method_owner_bindings(
            &receiver_value_ty,
            &declaration,
            owner_count,
            &method_args,
            e.span,
        )?;
        let function = self.cx.instance(&key, &bindings, e.span)?;
        let signature = self.cx.signatures[function as usize].clone();
        if args.len().checked_add(1) != Some(signature.params.len()) {
            return Err(LowerError::invalid(
                "generic bound method call argument count mismatch",
                e.span,
            ));
        }
        let receiver = self.place(base)?;
        if self.ty(receiver) != &signature.params[0] {
            return Err(LowerError::invalid(
                "generic bound method receiver type mismatch",
                base.span,
            ));
        }
        let mut values = Vec::new();
        for (argument, parameter) in args.iter().zip(&signature.params[1..]) {
            values.push(self.parameter_argument(argument, parameter)?);
        }
        let concrete = self.alloc(signature.ret.clone(), e.span)?;
        self.emit(
            Op::MethodCall {
                dst: concrete,
                function,
                receiver,
                args: values,
            },
            e.span,
        );
        let expected = self.checked_call_result_type(e)?;
        self.coerce(concrete, Some(&expected), e.span)
    }
    fn interface_dispatch_call(
        &mut self,
        e: &Expr,
        base: &Expr,
        interface_name: &str,
        interface_args: &[Type],
        method_name: &str,
        args: &[ast::Argument],
    ) -> Result<Register> {
        let (iface_generics, method_generics, method_params) = {
            let interface = self.cx.interface_ref(interface_name).ok_or_else(|| {
                LowerError::invalid("checked interface declaration is missing", e.span)
            })?;
            let method = interface
                .methods
                .iter()
                .find(|method| method.name == method_name)
                .ok_or_else(|| {
                    LowerError::invalid("checked interface method declaration is missing", e.span)
                })?;
            (
                interface.generics.clone(),
                method.generics.clone(),
                method.params.clone(),
            )
        };
        let call_checked = self
            .cx
            .semantics
            .expressions
            .get(&e.id)
            .cloned()
            .ok_or_else(|| {
                LowerError::invalid("interface method call has no checked expression", e.span)
            })?;
        let method_args = self.specialized_call_generic_args(&call_checked, e.span)?;
        if method_generics.len() != method_args.len() {
            return Err(LowerError::invalid(
                "interface method generic argument count mismatch",
                e.span,
            ));
        }
        let mut bindings = BTreeMap::new();
        for (generic, argument) in iface_generics.iter().zip(interface_args) {
            bindings.insert(generic.name.clone(), argument.clone());
        }
        let interface_type = Type::Named(interface_name.to_owned(), interface_args.to_vec());
        bindings.insert("Self".into(), interface_type.clone());
        for (generic, argument) in method_generics.iter().zip(&method_args) {
            bindings.insert(generic.name.clone(), argument.clone());
        }
        let skip = usize::from(
            method_params
                .first()
                .is_some_and(|parameter| parameter.name == "this"),
        );
        let mut expected_params = Vec::new();
        for parameter in method_params.iter().skip(skip) {
            let specialized = super::specialize::ty(&parameter.ty, &bindings);
            let ty = self.cx.value_type(&specialized, e.span)?;
            expected_params.push(if parameter.mutable {
                ValueType::Place(Box::new(ty))
            } else {
                ty
            });
        }
        if args.len() != expected_params.len() {
            return Err(LowerError::invalid(
                "interface method parameter count mismatch",
                e.span,
            ));
        }
        let receiver_interface_ty = self.cx.value_type(&interface_type, e.span)?;
        if !matches!(&receiver_interface_ty, ValueType::Interface { .. }) {
            return Err(LowerError::invalid(
                "checked interface method receiver is not an interface",
                base.span,
            ));
        }
        let receiver = self.place(base)?;
        let expected_receiver = ValueType::Place(Box::new(receiver_interface_ty.clone()));
        if self.ty(receiver) != &expected_receiver {
            return Err(LowerError::invalid(
                "checked interface method receiver type mismatch",
                base.span,
            ));
        }
        let dispatch = self.alloc(receiver_interface_ty.clone(), e.span)?;
        self.emit(
            Op::LoadPlace {
                dst: dispatch,
                place: receiver,
            },
            e.span,
        );
        let mut values = Vec::new();
        for (argument, expected) in args.iter().zip(&expected_params) {
            values.push(self.parameter_argument(argument, expected)?);
        }
        let result = self.checked_call_result_type(e)?;
        let dst = self.alloc(result, e.span)?;
        let instruction = self.emit(
            Op::InterfaceCall {
                dst,
                receiver,
                dispatch,
                args: values,
                candidates: Vec::new(),
            },
            e.span,
        );
        self.cx.interface_fixups.push(InterfaceFixup {
            function: self.cx.active_function,
            instruction,
            kind: InterfaceFixupKind::Call {
                interface_ty: receiver_interface_ty,
                method_name: method_name.to_owned(),
                method_args,
            },
            span: e.span,
        });
        Ok(dst)
    }
    fn checked_method_call(
        &mut self,
        e: &Expr,
        callee: &Expr,
        args: &[ast::Argument],
    ) -> Result<Option<Register>> {
        let Some(call) = self.cx.semantics.method_calls.get(&e.id).cloned() else {
            return Ok(None);
        };
        let method = self
            .cx
            .semantics
            .methods
            .get(&call.method)
            .cloned()
            .ok_or_else(|| LowerError::invalid("method call has no checked declaration", e.span))?;
        let name = self
            .cx
            .semantics
            .symbols
            .get(call.method.0 as usize)
            .ok_or_else(|| LowerError::invalid("invalid checked method symbol", e.span))?
            .name
            .clone();
        if method.owner_generics.len() != call.owner_args.len()
            || method.generics.len() != call.method_args.len()
        {
            return Err(LowerError::invalid(
                "checked method generic count mismatch",
                e.span,
            ));
        }
        let mut bindings = BTreeMap::new();
        for (name, argument) in method
            .owner_generics
            .iter()
            .chain(&method.generics)
            .zip(call.owner_args.iter().chain(&call.method_args))
        {
            let ty = super::specialize::ty(argument, &self.cx.active_bindings);
            bindings.insert(name.clone(), source_type(&self.cx.value_type(&ty, e.span)?));
        }
        let function = self.cx.instance(&name, &bindings, e.span)?;
        let signature = self.cx.signatures[function as usize].clone();
        let mut skip = 0;
        let receiver = if method.receiver {
            let node = call
                .receiver
                .ok_or_else(|| LowerError::invalid("missing checked receiver", e.span))?;
            let expression = if let ExprKind::Field { base, .. } = &callee.kind
                && base.id == node
            {
                base.as_ref()
            } else {
                skip = 1;
                &args
                    .first()
                    .filter(|a| a.value.id == node)
                    .ok_or_else(|| {
                        LowerError::invalid("static receiver identity/mode mismatch", e.span)
                    })?
                    .value
            };
            let r = self.place(expression)?;
            if self.ty(r) != &signature.params[0] {
                return Err(LowerError::invalid(
                    "checked method receiver type mismatch",
                    expression.span,
                ));
            }
            Some(r)
        } else {
            // An instance spelling of a receiverless static declaration still
            // evaluates the base once, before its ordinary arguments.
            if let ExprKind::Field { base, .. } = &callee.kind
                && self.cx.semantics.expressions.contains_key(&base.id)
            {
                self.expr(base, None)?;
            }
            None
        };
        let offset = usize::from(receiver.is_some());
        if args.len() - skip != signature.params.len() - offset {
            return Err(LowerError::invalid(
                "checked method parameter count mismatch",
                e.span,
            ));
        }
        let mut values = Vec::new();
        for (argument, ty) in args[skip..].iter().zip(&signature.params[offset..]) {
            values.push(self.parameter_argument(argument, ty)?);
        }
        let dst = self.alloc(signature.ret, e.span)?;
        self.emit(
            if let Some(receiver) = receiver {
                Op::MethodCall {
                    dst,
                    function,
                    receiver,
                    args: values,
                }
            } else {
                Op::Call {
                    dst,
                    function,
                    args: values,
                }
            },
            e.span,
        );
        Ok(Some(dst))
    }
    fn place_for_expected(&mut self, e: &Expr, expected: &ValueType) -> Result<Register> {
        if let Some(local) = self.lookup_expr(e)?
            && local.place
            && self.ty(local.reg) == expected
        {
            return Ok(local.reg);
        }
        self.place(e)
    }
    fn parameter_argument(
        &mut self,
        argument: &ast::Argument,
        expected: &ValueType,
    ) -> Result<Register> {
        if argument.mutable {
            if !matches!(expected, ValueType::Place(_)) {
                return Err(LowerError::invalid(
                    "checked call parameter is not a ref parameter",
                    argument.value.span,
                ));
            }
            let place = self.place_for_expected(&argument.value, expected)?;
            if self.ty(place) != expected {
                return Err(LowerError::invalid(
                    "checked ref argument type mismatch",
                    argument.value.span,
                ));
            }
            Ok(place)
        } else {
            if matches!(expected, ValueType::Place(_)) {
                return Err(LowerError::invalid(
                    "ref parameter requires an explicit ref argument",
                    argument.value.span,
                ));
            }
            self.expr(&argument.value, Some(expected))
        }
    }
    fn checked_call(&mut self, e: &Expr, args: &[ast::Argument]) -> Result<Option<Register>> {
        let Some(info) = self.cx.semantics.expressions.get(&e.id).cloned() else {
            return Ok(None);
        };
        if let Some(Resolution::Builtin(name)) = &info.resolution
            && let Some(call) = crate::stdlib::HostCall::from_name(name)
        {
            let contract = call.contract();
            contract
                .check_shape(args.len(), args.iter().any(|a| a.mutable), 0)
                .map_err(|message| LowerError::invalid(message.to_string(), e.span))?;
            let result = self.cx.value_type(
                &super::specialize::ty(&info.ty, &self.cx.active_bindings),
                e.span,
            )?;
            let mut registers = Vec::new();
            for (index, argument) in args.iter().enumerate() {
                let hint = super::host::argument_hint(call, index);
                registers.push(self.expr(&argument.value, hint.as_ref())?);
            }
            let types = registers
                .iter()
                .map(|r| self.ty(*r).clone())
                .collect::<Vec<_>>();
            super::host::validate(call, &types, &result)
                .map_err(|message| LowerError::invalid(message, e.span))?;
            let dst = self.alloc(result, e.span)?;
            self.emit(
                Op::HostCall {
                    dst,
                    call,
                    args: registers,
                },
                e.span,
            );
            return Ok(Some(dst));
        }
        let Some(Resolution::Symbol(symbol)) = info.resolution else {
            return Ok(None);
        };
        let name = self
            .cx
            .semantics
            .symbols
            .get(symbol.0 as usize)
            .ok_or_else(|| LowerError::invalid("invalid checked call symbol", e.span))?
            .name
            .clone();
        let Some(declaration) = self.cx.declarations.get(&name).cloned() else {
            return Ok(None);
        };
        if declaration.generics.len() != info.generic_args.len() {
            return Err(LowerError::invalid(
                "checked call generic argument count mismatch",
                e.span,
            ));
        }
        let mut bindings = BTreeMap::new();
        for (generic, argument) in declaration.generics.iter().zip(&info.generic_args) {
            let concrete = super::specialize::ty(argument, &self.cx.active_bindings);
            bindings.insert(
                generic.name.clone(),
                source_type(&self.cx.value_type(&concrete, e.span)?),
            );
        }
        let function = self.cx.instance(&name, &bindings, e.span)?;
        let signature = self.cx.signatures[function as usize].clone();
        if signature.params.len() != args.len() {
            return Err(LowerError::invalid(
                "checked call parameter count mismatch",
                e.span,
            ));
        }
        let mut registers = Vec::new();
        for (argument, ty) in args.iter().zip(&signature.params) {
            registers.push(self.parameter_argument(argument, ty)?);
        }
        let dst = self.alloc(signature.ret, e.span)?;
        self.emit(
            Op::Call {
                dst,
                function,
                args: registers,
            },
            e.span,
        );
        Ok(Some(dst))
    }
    fn call(
        &mut self,
        callee: &Expr,
        type_args: &[Type],
        args: &[ast::Argument],
        span: Span,
        expected: Option<&ValueType>,
    ) -> Result<Register> {
        if self.cx.checked {
            let resolution = self
                .cx
                .semantics
                .expressions
                .get(&callee.id)
                .and_then(|e| e.resolution.as_ref());
            let declared_method = match resolution {
                Some(Resolution::Symbol(id)) => self
                    .cx
                    .semantics
                    .symbols
                    .get(id.0 as usize)
                    .is_some_and(|s| s.kind == crate::hir::SymbolKind::Method),
                Some(Resolution::InterfaceMethod { .. }) => true,
                _ => false,
            };
            if declared_method {
                return Err(LowerError::unsupported(
                    "method/indirect calls are not supported by bytecode",
                    span,
                ));
            }
        }
        if let Some(path) = self.call_path(callee)? {
            let name = self.cx.canonical(&path);
            if let Some(declaration) = self.cx.declarations.get(&name) {
                if !declaration.generics.is_empty() {
                    return self.generic_call(&name, type_args, args, span);
                }
            }
            if !type_args.is_empty() {
                return Err(LowerError::invalid("unexpected type arguments", span));
            }
            if path.len() == 1
                && matches!(
                    path[0].as_str(),
                    "int"
                        | "int8"
                        | "int16"
                        | "int32"
                        | "int64"
                        | "uint8"
                        | "uint16"
                        | "uint32"
                        | "uint64"
                        | "float"
                        | "float32"
                        | "float64"
                        | "char"
                )
            {
                if args.len() != 1 {
                    return Err(LowerError::invalid(
                        "numeric conversion expects one argument",
                        span,
                    ));
                }
                let raw = ValueType::Int {
                    bits: 64,
                    signed: false,
                };
                let hint = matches!(args[0].value.kind, ExprKind::UInt(_)).then_some(&raw);
                let src = self.expr(&args[0].value, hint)?;
                let ty = self.cx.value_type(&Type::named(&path[0]), span)?;
                if !valid_scalar_cast(self.ty(src), &ty) {
                    return Err(LowerError::invalid("unsupported scalar conversion", span));
                }
                let dst = self.alloc(ty, span)?;
                self.emit(Op::Cast { dst, src }, span);
                return Ok(dst);
            }
            // The reference path resolver gives declared functions priority
            // over prelude builtins; never silently replace a user function.
            if self.cx.declarations.contains_key(&name) {
                let function = self.cx.function(&name, span)?;
                let sig = self.cx.signatures[function as usize].clone();
                if sig.params.len() != args.len() {
                    return Err(LowerError::invalid("wrong number of call arguments", span));
                }
                let mut regs = Vec::new();
                for (arg, ty) in args.iter().zip(&sig.params) {
                    regs.push(self.parameter_argument(arg, ty)?);
                }
                let dst = self.alloc(sig.ret, span)?;
                self.emit(
                    Op::Call {
                        dst,
                        function,
                        args: regs,
                    },
                    span,
                );
                return Ok(dst);
            }
            if name == "weak" {
                if !type_args.is_empty() {
                    return Err(LowerError::invalid(
                        "weak does not accept generic arguments",
                        span,
                    ));
                }
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "weak requires one non-ref argument",
                        span,
                    ));
                }
                let src = self.expr(&args[0].value, None)?;
                let source = self.ty(src).clone();
                if !matches!(
                    source,
                    ValueType::List { .. } | ValueType::Slice { .. } | ValueType::Function(_)
                ) {
                    return Err(LowerError::invalid(
                        "weak requires a managed List, View, or Closure target",
                        span,
                    ));
                }
                let dst = self.alloc(
                    ValueType::Weak {
                        target: Box::new(source),
                    },
                    span,
                )?;
                self.emit(Op::WeakNew { dst, src }, span);
                return Ok(dst);
            }
            if name == "clone" {
                if !type_args.is_empty() {
                    return Err(LowerError::invalid(
                        "clone does not accept generic arguments",
                        span,
                    ));
                }
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "clone requires one non-ref argument",
                        span,
                    ));
                }
                let hint = self.operand_hint(&args[0].value);
                if matches!(
                    hint.as_ref(),
                    Some(
                        ValueType::Interface { .. }
                            | ValueType::Error
                            | ValueType::Struct { .. }
                            | ValueType::StructRef { .. }
                            | ValueType::Enum { .. }
                            | ValueType::EnumRef { .. }
                    )
                ) {
                    let src = self.expr(&args[0].value, hint.as_ref())?;
                    if !matches!(
                        self.ty(src),
                        ValueType::Interface { .. }
                            | ValueType::Error
                            | ValueType::Struct { .. }
                            | ValueType::StructRef { .. }
                            | ValueType::Enum { .. }
                            | ValueType::EnumRef { .. }
                    ) {
                        return Err(LowerError::unsupported(
                            "clone builtin requires an interface value in bytecode",
                            span,
                        ));
                    }
                    let dst = self.alloc(self.ty(src).clone(), span)?;
                    self.emit(Op::Clone { dst, src }, span);
                    return Ok(dst);
                }
                if !matches!(hint.as_ref(), Some(ValueType::Weak { .. })) {
                    return Err(LowerError::unsupported(
                        "clone builtin requires a Weak managed value in bytecode",
                        span,
                    ));
                }
                let src = self.expr(&args[0].value, hint.as_ref())?;
                if !matches!(self.ty(src), ValueType::Weak { .. }) {
                    return Err(LowerError::unsupported(
                        "clone builtin requires a Weak managed value in bytecode",
                        span,
                    ));
                }
                let dst = self.alloc(self.ty(src).clone(), span)?;
                self.emit(Op::Copy { dst, src }, span);
                return Ok(dst);
            }
            if matches!(
                name.as_str(),
                "Error" | "fs::readText" | "resource::readText"
            ) {
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "builtin requires one non-ref string argument",
                        span,
                    ));
                }
                let key = self.expr(&args[0].value, Some(&ValueType::String))?;
                let dst = self.alloc(
                    if name == "Error" {
                        ValueType::Error
                    } else {
                        ValueType::String
                    },
                    span,
                )?;
                self.emit(
                    if name == "Error" {
                        Op::ErrorNew { dst, message: key }
                    } else {
                        Op::ReadText {
                            dst,
                            key,
                            resource: name == "resource::readText",
                        }
                    },
                    span,
                );
                return Ok(dst);
            }
            if name == "panic" {
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "panic requires one non-ref argument",
                        span,
                    ));
                }
                let message = self.expr(&args[0].value, None)?;
                // Formatting is typed and performed once by the VM.
                self.emit(Op::Panic { src: message }, span);
                // Panic has bottom type: the following register is never read
                // on a reachable edge but retains its surrounding typed context.
                return self.alloc(expected.cloned().unwrap_or(ValueType::Unit), span);
            }
            if let Some(builtin) = Builtin::from_name(&name) {
                return self.builtin(builtin, args, span);
            }
            if name == "len" {
                if args.len() != 1 {
                    return Err(LowerError::invalid("len requires one argument", span));
                }
                let base = self.expr(&args[0].value, None)?;
                return self.len(base, span);
            }
            let first = name.split("::").next().unwrap_or("");
            if self.cx.unsupported_names.contains(first)
                || matches!(first, "fs" | "resource" | "task" | "List" | "weak" | "Weak")
                || matches!(
                    name.as_str(),
                    "clone" | "panic" | "Some" | "None" | "Ok" | "Err"
                )
            {
                return Err(LowerError::unsupported(
                    format!("call `{name}` is not supported by bytecode"),
                    span,
                ));
            }
            return Err(LowerError::invalid(
                format!("unknown function `{name}`"),
                span,
            ));
        }
        if let ExprKind::Field { base, name } = &callee.kind
            && name == "message"
        {
            if !type_args.is_empty() || !args.is_empty() {
                return Err(LowerError::invalid("message takes no arguments", span));
            }
            let src = self.expr(base, Some(&ValueType::Error))?;
            let dst = self.alloc(ValueType::String, span)?;
            self.emit(Op::ErrorMessage { dst, src }, span);
            return Ok(dst);
        }
        if let ExprKind::Field { base, name } = &callee.kind
            && name == "len"
        {
            if !args.is_empty() {
                return Err(LowerError::invalid("len takes no method arguments", span));
            }
            let base = self.receiver(base)?;
            return self.len(base, span);
        }
        if let ExprKind::Field { base, name } = &callee.kind {
            if name == "get" && args.is_empty() {
                let base = self.receiver(base)?;
                let ValueType::Weak { target } = self.ty(base) else {
                    return Err(LowerError::invalid(
                        "wrong collection method argument count",
                        span,
                    ));
                };
                let target = (**target).clone();
                let dst = self.alloc(ValueType::Nullable(Box::new(target)), span)?;
                self.emit(Op::WeakGet { dst, src: base }, span);
                return Ok(dst);
            }
            if name == "pop" || name == "get" {
                if args.len() != usize::from(name == "get") {
                    return Err(LowerError::invalid(
                        "wrong collection method argument count",
                        span,
                    ));
                }
                let base = self.receiver(base)?;
                // Capture the receiver handle before argument effects without
                // making a by-value Array copy (the reference receiver aliases).
                let captured = self.alloc(self.ty(base).clone(), span)?;
                self.emit(
                    Op::Alias {
                        dst: captured,
                        src: base,
                    },
                    span,
                );
                let element = if *self.ty(base) == ValueType::String && name == "get" {
                    ValueType::Char
                } else {
                    self.ty(base)
                        .element()
                        .cloned()
                        .ok_or_else(|| LowerError::invalid("method needs collection", span))?
                };
                if name == "pop" && !matches!(self.ty(base), ValueType::List { .. }) {
                    return Err(LowerError::invalid("pop requires List", span));
                }
                let dst = self.alloc(ValueType::Nullable(Box::new(element)), span)?;
                if name == "pop" {
                    self.emit(
                        Op::Pop {
                            dst,
                            base: captured,
                        },
                        span,
                    );
                } else {
                    let index = self.expr(&args[0].value, None)?;
                    self.integer(index, span)?;
                    self.emit(
                        Op::Get {
                            dst,
                            base: captured,
                            index,
                        },
                        span,
                    );
                }
                return Ok(dst);
            }
            if name == "push" {
                if args.len() != 1 {
                    return Err(LowerError::invalid("push takes one argument", span));
                }
                let base = self.receiver(base)?;
                let ValueType::List { element } = self.ty(base) else {
                    return Err(LowerError::invalid("push requires List", span));
                };
                let element = *element.clone();
                let value = self.expr(&args[0].value, Some(&element))?;
                let dst = self.alloc(ValueType::Unit, span)?;
                self.emit(Op::Push { dst, base, value }, span);
                return Ok(dst);
            }
            if name == "clone" {
                if !args.is_empty() {
                    return Err(LowerError::invalid("clone takes no arguments", span));
                }
                let src = self.receiver(base)?;
                if matches!(self.ty(src), ValueType::Weak { .. }) {
                    let dst = self.alloc(self.ty(src).clone(), span)?;
                    self.emit(Op::Copy { dst, src }, span);
                    return Ok(dst);
                }
                if matches!(self.ty(src), ValueType::Interface { .. }) {
                    let dst = self.alloc(self.ty(src).clone(), span)?;
                    self.emit(Op::Clone { dst, src }, span);
                    return Ok(dst);
                }
                if self.ty(src).element().is_none() {
                    return Err(LowerError::invalid("clone requires collection", span));
                }
                let dst = self.alloc(self.ty(src).clone(), span)?;
                self.emit(Op::Clone { dst, src }, span);
                return Ok(dst);
            }
            if name == "map" || name == "filter" {
                if !type_args.is_empty() {
                    return Err(LowerError::invalid(
                        "map/filter does not accept generic arguments",
                        span,
                    ));
                }
                if args.len() != 1 || args[0].mutable {
                    return Err(LowerError::invalid(
                        "map/filter requires one non-ref callback argument",
                        span,
                    ));
                }
                let base = self.receiver(base)?;
                let base_ty = self.ty(base).clone();
                let element = base_ty
                    .element()
                    .cloned()
                    .ok_or_else(|| LowerError::invalid("map/filter requires a collection", span))?;
                let callback = self.expr(&args[0].value, None)?;
                let callback_ty = self.ty(callback).clone();
                let ValueType::Function(signature) = callback_ty else {
                    return Err(LowerError::invalid(
                        "map/filter requires a function callback",
                        span,
                    ));
                };
                let filter = name == "filter";
                if signature.params.len() != 1
                    || signature.params[0].mutable
                    || signature.params[0].ty != element
                {
                    return Err(LowerError::invalid(
                        "map/filter callback parameter type/ref mode must match element type",
                        span,
                    ));
                }
                let result = if filter {
                    if signature.return_type.as_ref() != &ValueType::Bool {
                        return Err(LowerError::invalid(
                            "filter callback must return bool",
                            span,
                        ));
                    }
                    ValueType::List {
                        element: Box::new(element),
                    }
                } else {
                    ValueType::List {
                        element: signature.return_type.clone(),
                    }
                };
                let dst = self.alloc(result, span)?;
                self.emit(
                    if filter {
                        Op::CollectionFilter {
                            dst,
                            base,
                            callback,
                        }
                    } else {
                        Op::CollectionMap {
                            dst,
                            base,
                            callback,
                        }
                    },
                    span,
                );
                return Ok(dst);
            }
            if name == "wait" {
                if !type_args.is_empty() || !args.is_empty() {
                    return Err(LowerError::invalid("wait takes no arguments", span));
                }
                let task = self.receiver(base)?;
                let ValueType::Task { result, .. } = self.ty(task).clone() else {
                    return Err(LowerError::invalid("wait requires Task", span));
                };
                let dst = self.alloc(*result, span)?;
                self.emit(Op::TaskWait { dst, task }, span);
                return Ok(dst);
            }
        }
        Err(LowerError::unsupported(
            "method/indirect calls are not supported by bytecode",
            span,
        ))
    }
    fn generic_call(
        &mut self,
        name: &str,
        type_args: &[Type],
        args: &[ast::Argument],
        span: Span,
    ) -> Result<Register> {
        let declaration = self.cx.declarations[name].clone();
        if args.len() != declaration.params.len()
            || (!type_args.is_empty() && type_args.len() != declaration.generics.len())
        {
            return Err(LowerError::invalid(
                "generic call argument count mismatch",
                span,
            ));
        }
        let names: BTreeSet<_> = declaration
            .generics
            .iter()
            .map(|g| g.name.clone())
            .collect();
        let mut bindings = BTreeMap::new();
        for (generic, t) in declaration.generics.iter().zip(type_args) {
            let concrete = self.cx.value_type(t, span)?;
            bindings.insert(generic.name.clone(), source_type(&concrete));
        }
        // Resolve contextual arguments (notably null and empty collections)
        // from later type evidence without executing or reordering any operand.
        // Follow the checker's pending-argument ordering using type hints only.
        let mut pending: Vec<_> = declaration.params.iter().zip(args).collect();
        while !pending.is_empty() {
            let index = pending
                .iter()
                .position(|(parameter, argument)| {
                    self.cx
                        .value_type(
                            &super::specialize::ty(&parameter.ty, &bindings),
                            argument.value.span,
                        )
                        .is_ok()
                        || self.operand_hint(&argument.value).is_some()
                })
                .ok_or_else(|| {
                    LowerError::unsupported(
                        "generic argument context depends on an unsupported expression",
                        span,
                    )
                })?;
            let (parameter, argument) = pending.remove(index);
            let actual = self
                .cx
                .value_type(
                    &super::specialize::ty(&parameter.ty, &bindings),
                    argument.value.span,
                )
                .ok()
                .or_else(|| self.operand_hint(&argument.value))
                .ok_or_else(|| {
                    LowerError::unsupported(
                        "generic argument needs concrete context",
                        argument.value.span,
                    )
                })?;
            let unbound = names
                .iter()
                .filter(|name| !bindings.contains_key(*name))
                .cloned()
                .collect();
            infer_instance(
                &parameter.ty,
                &actual,
                &unbound,
                &mut bindings,
                argument.value.span,
            )?;
        }
        let mut registers = Vec::new();
        for (parameter, argument) in declaration.params.iter().zip(args) {
            let hint = self
                .cx
                .value_type(
                    &super::specialize::ty(&parameter.ty, &bindings),
                    argument.value.span,
                )
                .ok();
            if argument.mutable {
                let expected = hint
                    .as_ref()
                    .map(|ty| ValueType::Place(Box::new(ty.clone())));
                let register = if let Some(expected) = expected.as_ref() {
                    self.place_for_expected(&argument.value, expected)?
                } else {
                    self.place(&argument.value)?
                };
                let actual = match self.ty(register) {
                    ValueType::Place(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                infer_instance(&parameter.ty, &actual, &names, &mut bindings, span)?;
                registers.push(register);
            } else {
                let register = self.expr(&argument.value, hint.as_ref())?;
                infer_instance(
                    &parameter.ty,
                    self.ty(register),
                    &names,
                    &mut bindings,
                    span,
                )?;
                registers.push(register);
            }
        }
        let function = self.cx.instance(name, &bindings, span)?;
        let signature = self.cx.signatures[function as usize].clone();
        let mut call_args = Vec::with_capacity(registers.len());
        for (register, expected) in registers.into_iter().zip(&signature.params) {
            if matches!(expected, ValueType::Place(_)) {
                if self.ty(register) != expected {
                    return Err(LowerError::invalid(
                        "generic ref argument type mismatch",
                        span,
                    ));
                }
                call_args.push(register);
            } else {
                if matches!(self.ty(register), ValueType::Place(_)) {
                    return Err(LowerError::invalid(
                        "generic value argument cannot be a location",
                        span,
                    ));
                }
                call_args.push(self.coerce(register, Some(expected), span)?);
            }
        }
        let registers = call_args;
        let dst = self.alloc(signature.ret, span)?;
        self.emit(
            Op::Call {
                dst,
                function,
                args: registers,
            },
            span,
        );
        Ok(dst)
    }
    fn len(&mut self, base: Register, span: Span) -> Result<Register> {
        if self.ty(base).element().is_none() && *self.ty(base) != ValueType::String {
            return Err(LowerError::invalid(
                "len requires an array, slice or string",
                span,
            ));
        }
        let dst = self.alloc(ValueType::int(), span)?;
        self.emit(Op::Len { dst, base }, span);
        Ok(dst)
    }
    fn builtin(
        &mut self,
        builtin: Builtin,
        args: &[ast::Argument],
        span: Span,
    ) -> Result<Register> {
        if args.len() != builtin.signature().arity() {
            return Err(LowerError::invalid(
                "wrong number of builtin arguments",
                span,
            ));
        }
        if args.iter().any(|arg| arg.mutable) {
            return Err(LowerError::invalid(
                "builtin does not accept ref arguments",
                span,
            ));
        }
        let mut regs = Vec::new();
        let mut types = Vec::new();
        for (index, arg) in args.iter().enumerate() {
            let hint = builtin.argument_hint(index, types.first());
            let literal = match hint {
                Some(ValueType::Float { bits })
                    if matches!(
                        builtin.signature(),
                        crate::stdlib::Signature::NumericSame(_)
                    ) =>
                {
                    crate::stdlib::float_literal(&arg.value, bits)
                }
                _ => None,
            };
            let reg = self.expr(literal.as_ref().unwrap_or(&arg.value), hint.as_ref())?;
            // Some aggregate constructors return before expr's final coercion.
            // Still require an actual View register at the builtin boundary.
            let reg = self.coerce(reg, hint.as_ref(), arg.value.span)?;
            types.push(self.ty(reg).clone());
            regs.push(reg);
        }
        let result = builtin
            .result_type(&types)
            .map_err(|message| LowerError::invalid(message, span))?;
        let dst = self.alloc(result, span)?;
        self.emit(
            Op::Builtin {
                dst,
                builtin,
                args: regs,
            },
            span,
        );
        Ok(dst)
    }
    fn release_scopes(&mut self, depth: usize, keep: Option<Register>, span: Span) {
        if self.structured {
            return;
        }
        let mut registers: Vec<_> = self.scopes[depth..]
            .iter()
            .flat_map(|scope| scope.owned.iter().copied())
            .filter(|&reg| Some(reg) != keep && self.ty(reg).is_reference())
            .collect();
        // Register allocation order is binding creation order. Release innermost
        // and newest owners first, independent of BTreeMap name ordering.
        registers.sort_unstable_by(|a, b| b.cmp(a));
        registers.dedup();
        for src in registers {
            self.emit(Op::Drop { src }, span);
        }
    }
    fn push_scope(&mut self, mut scope: Scope, span: Span) {
        if self.structured {
            scope.entry = Some(self.emit(
                Op::ScopeEnter {
                    end: 0,
                    owned: vec![],
                },
                span,
            ));
        }
        self.scopes.push(scope);
    }
    fn pop_scope(&mut self, span: Span) {
        let scope = self.scopes.pop().expect("owned lexical scope");
        if let Some(entry) = scope.entry {
            let end = self.emit(Op::ScopeExit, span) as u32;
            let mut owned = scope.owned;
            owned.sort_unstable();
            owned.dedup();
            self.code[entry].op = Op::ScopeEnter { end, owned };
        }
    }
    fn block(&mut self, body: &[Stmt], active: bool) -> Result<bool> {
        self.push_scope(
            Scope::default(),
            body.first().map(|s| s.span).unwrap_or_default(),
        );
        let mut falls = true;
        for stmt in body {
            let next = self.stmt(stmt, active && falls)?;
            falls &= next;
        }
        if falls {
            self.release_scopes(self.scopes.len() - 1, None, Span::default());
        }
        self.pop_scope(Span::default());
        Ok(falls)
    }
    fn stmt(&mut self, s: &Stmt, active: bool) -> Result<bool> {
        let span = s.span;
        match &s.kind {
            StmtKind::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let expected = ty
                    .as_ref()
                    .filter(|t| **t != Type::Infer)
                    .map(|t| self.cx.value_type(t, span))
                    .transpose()?;
                let src = self.expr(value, expected.as_ref())?;
                let reg = self.copy(src, span)?;
                // Shadowing allocates a new register; outer proofs retain their
                // binding identity and cannot leak into this local.
                self.bind_value(
                    name,
                    reg,
                    *mutable,
                    self.statement_binding(s.id, span)?,
                    span,
                )?;
            }
            StmtKind::Assign { target, op, value } => {
                self.assign(target, *op, value, span)?;
            }
            StmtKind::Expr(e) => {
                self.expr(e, None)?;
            }
            StmtKind::Return(e) => {
                let ty = self.ret.clone();
                let src = if let Some(e) = e {
                    self.expr(e, Some(&ty))?
                } else {
                    let src = self.constant(ValueType::Unit, Constant::Unit, span)?;
                    self.coerce(src, Some(&ty), span)?
                };
                self.release_scopes(0, Some(src), span);
                self.emit(Op::Return { src }, span);
                return Ok(false);
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                let c = self.expr(condition, Some(&ValueType::Bool))?;
                let branch = self.branch(c, span);
                let yes = self.pc();
                self.refinements.push(self.refine(condition, true));
                let then_falls = self.block(then_body, active)?;
                self.refinements.pop();
                let skip = then_falls.then(|| self.jump(span));
                let no = self.pc();
                self.refinements.push(self.refine(condition, false));
                let else_falls = self.block(else_body, active)?;
                self.refinements.pop();
                let end = self.pc();
                self.patch_branch(branch, yes, no);
                if let Some(skip) = skip {
                    self.patch_jump(skip, end);
                }
                return Ok(then_falls || else_falls);
            }
            StmtKind::While { condition, body } => {
                let start = self.pc();
                let c = self.expr(condition, Some(&ValueType::Bool))?;
                let branch = self.branch(c, span);
                let yes = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.refinements.push(self.refine(condition, true));
                self.block(body, active)?;
                self.refinements.pop();
                self.emit(Op::Jump { target: start }, span);
                let end = self.pc();
                self.patch_branch(branch, yes, end);
                self.finish_loop(start, end);
            }
            StmtKind::Loop(body) => {
                let start = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.block(body, active)?;
                self.emit(Op::Jump { target: start }, span);
                let end = self.pc();
                let has_break = self.finish_loop(start, end);
                return Ok(has_break);
            }
            StmtKind::CFor {
                init,
                condition,
                step,
                body,
            } => {
                self.push_scope(Scope::default(), span);
                if let Some(init) = init {
                    self.stmt(init, active)?;
                }
                let condition_pc = self.pc();
                let branch = if let Some(condition) = condition {
                    let value = self.expr(condition, Some(&ValueType::Bool))?;
                    Some(self.branch(value, span))
                } else {
                    None
                };
                let body_pc = self.pc();
                self.loops.push(Loop {
                    scope_depth: self.scopes.len(),
                    ..Loop::default()
                });
                self.refinements.push(
                    condition
                        .as_ref()
                        .map(|e| self.refine(e, true))
                        .unwrap_or_default(),
                );
                self.block(body, active)?;
                self.refinements.pop();
                let step_pc = self.pc();
                if let Some(step) = step {
                    self.stmt(step, active)?;
                }
                self.emit(
                    Op::Jump {
                        target: condition_pc,
                    },
                    span,
                );
                let exit = self.pc();
                if let Some(branch) = branch {
                    self.patch_branch(branch, body_pc, exit);
                }
                let reachable_break = self.finish_loop(step_pc, exit);
                self.release_scopes(self.scopes.len() - 1, None, span);
                self.pop_scope(span);
                return Ok(condition.is_some() || reachable_break);
            }
            StmtKind::For {
                name,
                iterable,
                body,
            } => {
                self.for_loop(
                    name,
                    iterable,
                    body,
                    active,
                    self.statement_binding(s.id, span)?,
                    span,
                )?;
            }
            StmtKind::Break | StmtKind::Continue => {
                if self.loops.is_empty() {
                    return Err(LowerError::invalid("break/continue outside a loop", span));
                }
                let depth = self.loops.last().unwrap().scope_depth;
                self.release_scopes(depth, None, span);
                let jump = if self.structured {
                    self.emit(Op::Transfer { target: 0 }, span)
                } else {
                    self.jump(span)
                };
                let frame = self.loops.last_mut().unwrap();
                if matches!(s.kind, StmtKind::Break) {
                    frame.breaks.push(jump);
                    frame.reachable_break |= active;
                } else {
                    frame.continues.push(jump);
                }
                return Ok(false);
            }
            StmtKind::Block(body) => return self.block(body, active),
            StmtKind::Match { value, arms } => {
                return self.switch(s.id, value, arms, active, span);
            }
            StmtKind::Throw(value) => {
                let src = self.expr(value, None)?;
                let ty = self.ty(src).clone();
                match &ty {
                    ValueType::Error => {}
                    ValueType::Struct { .. } | ValueType::StructRef { .. } => {
                        self.cx.ensure_error_message(&ty, value.span)?;
                    }
                    _ => {
                        return Err(LowerError::invalid(
                            format!("throw requires an Error value, found {ty:?}"),
                            value.span,
                        ));
                    }
                }
                self.emit(Op::Throw { src }, value.span);
                return Ok(false);
            }
            StmtKind::TryCatch {
                body,
                error,
                catch_body,
            } => {
                let reg = self.alloc(ValueType::Error, span)?;
                let handler = self.emit(
                    Op::HandlerEnter {
                        end: 0,
                        target: 0,
                        error: reg,
                    },
                    span,
                );
                let yes = self.block(body, active)?;
                let end = self.emit(Op::HandlerExit, span) as u32;
                let skip = self.jump(span);
                let target = self.pc();
                self.push_scope(Scope::default(), span);
                self.bind_value(error, reg, false, self.statement_binding(s.id, span)?, span)?;
                let no = self.block(catch_body, active)?;
                self.pop_scope(span);
                let join = self.pc();
                self.patch_jump(skip, join);
                self.code[handler].op = Op::HandlerEnter {
                    end,
                    target,
                    error: reg,
                };
                return Ok(yes || no);
            }
            StmtKind::Defer(body) => {
                let first_register = self.registers.len() as Register;
                let at = self.emit(
                    Op::Defer {
                        end: 0,
                        captures: vec![],
                    },
                    span,
                );
                self.block(body, true)?;
                let end = self.emit(Op::CleanupEnd, span) as u32;
                let mut captures = BTreeSet::new();
                for i in &self.code[at + 1..end as usize] {
                    super::verify::reads(&i.op, |r| {
                        if r < first_register {
                            captures.insert(r);
                        }
                    });
                    if let Some(r) = super::verify::destination(&i.op) {
                        if r < first_register {
                            captures.insert(r);
                        }
                    }
                }
                self.preserve.extend(captures.iter().copied());
                self.code[at].op = Op::Defer {
                    end,
                    captures: captures.into_iter().collect(),
                };
            }
            StmtKind::Scope(body) => {
                // Lexical body scope surrounds the task-group control so the
                // group is finalized before this body's deferred cleanup on
                // every exit path (normal, return, break/continue, failure).
                self.push_scope(Scope::default(), span);
                let entry = self.emit(Op::TaskGroupEnter { end: 0 }, span);
                self.task_groups.push(false);
                let mut falls = true;
                for stmt in body {
                    let next = self.stmt(stmt, active && falls)?;
                    falls &= next;
                }
                let fallible = self.task_groups.pop().unwrap_or(false);
                let end = self.emit(Op::TaskGroupExit { fallible }, span) as u32;
                self.code[entry].op = Op::TaskGroupEnter { end };
                if falls {
                    self.release_scopes(self.scopes.len() - 1, None, span);
                }
                self.pop_scope(span);
                return Ok(falls);
            }
        }
        Ok(true)
    }
    fn switch(
        &mut self,
        statement: ast::NodeId,
        value: &Expr,
        arms: &[ast::MatchArm],
        active: bool,
        span: Span,
    ) -> Result<bool> {
        // expr produces a value snapshot (including by-value Array Copy).
        // Own it for the whole decision chain, not the surrounding block:
        // arm exits and nearest-loop transfers must release it as well.
        self.push_scope(Scope::default(), span);
        let value = self.expr(value, None)?;
        let ty = self.ty(value).clone();
        self.scopes.last_mut().unwrap().owned.push(value);
        self.preserve.insert(value);
        if ty.is_enum() {
            return self.enum_switch(statement, value, arms, active, span);
        }
        let mut open = true;
        let mut bools = [false; 2];
        let mut ints = BTreeSet::new();
        let mut strings = BTreeSet::new();
        let mut exits = Vec::new();
        let mut falls = false;
        for (arm_index, arm) in arms.iter().enumerate() {
            // None is an unconditional match. An impossible/duplicate arm is
            // still lowered and validated, but cannot affect active breaks or
            // the switch's fallthrough result.
            let mut possible = open;
            let constant = match &arm.pattern {
                ast::Pattern::Wildcard | ast::Pattern::Binding(_) => None,
                ast::Pattern::Bool(n) if ty == ValueType::Bool => {
                    possible &= !bools[usize::from(*n)];
                    bools[usize::from(*n)] = true;
                    if bools.iter().all(|seen| *seen) {
                        None // The only remaining bool value: no partial exit.
                    } else {
                        Some(Constant::Bool(*n))
                    }
                }
                ast::Pattern::Int(n) if matches!(ty, ValueType::Int { .. }) => {
                    let ValueType::Int { bits, signed } = ty else {
                        unreachable!()
                    };
                    // Check the mathematical range BEFORE constructing the
                    // typed constant; VM constants intentionally wrap to width.
                    let in_range = if signed {
                        let bound = 1i128 << (bits - 1);
                        (-bound..bound).contains(&i128::from(*n))
                    } else {
                        *n >= 0 && u128::from(*n as u64) < (1u128 << bits)
                    };
                    possible &= in_range && ints.insert(*n);
                    Some(Constant::Int(*n as u64))
                }
                ast::Pattern::String(n) if ty == ValueType::String => {
                    possible &= strings.insert(n.clone());
                    Some(Constant::String(n.clone()))
                }
                ast::Pattern::Variant(..) => {
                    return Err(LowerError::unsupported(
                        "enum patterns are not supported by bytecode",
                        arm.span,
                    ));
                }
                _ => return Err(LowerError::invalid("pattern/value type mismatch", arm.span)),
            };
            let mut branch = None;
            let mut skip = None;
            if !possible {
                skip = Some(self.jump(arm.span));
            } else if let Some(constant) = constant {
                let case = self.constant(ty.clone(), constant, arm.span)?;
                let equal = self.binary(BinaryOp::Eq, value, case, arm.span)?;
                branch = Some(self.branch(equal, arm.span));
            } else {
                open = false;
            }
            let yes = self.pc();
            self.push_scope(Scope::default(), arm.span);
            if let ast::Pattern::Binding(name) = &arm.pattern {
                if name != "_" {
                    let binding = self.copy(value, arm.span)?;
                    let identity = if self.cx.checked {
                        let ids = self
                            .cx
                            .semantics
                            .match_arm_bindings
                            .get(&(statement, arm_index))
                            .ok_or_else(|| {
                                LowerError::invalid("match arm has no checked bindings", arm.span)
                            })?;
                        if ids.len() != 1 {
                            return Err(LowerError::invalid(
                                "match arm binding count mismatch",
                                arm.span,
                            ));
                        }
                        Some(ids[0])
                    } else {
                        None
                    };
                    self.bind_value(name, binding, false, identity, arm.span)?;
                }
            }
            let arm_falls = self.block(&arm.body, active && possible)?;
            if arm_falls {
                self.release_scopes(self.scopes.len() - 1, None, arm.span);
            }
            self.pop_scope(arm.span);
            if arm_falls {
                exits.push(self.jump(arm.span));
            }
            falls |= possible && arm_falls;
            let no = self.pc();
            if let Some(branch) = branch {
                self.patch_branch(branch, yes, no);
            }
            if let Some(skip) = skip {
                self.patch_jump(skip, no);
            }
        }
        if open {
            self.emit(
                Op::Trap {
                    message: "non-exhaustive match: no arm matched".into(),
                },
                span,
            );
        }
        let end = self.pc();
        for exit in exits {
            self.patch_jump(exit, end);
        }
        // A join target exists even when all arms terminate (dead jumps are
        // structurally checked). Terminals themselves tear down the frame or
        // release the appropriate lexical scopes before their loop jump.
        self.release_scopes(self.scopes.len() - 1, None, span);
        self.pop_scope(Span::default());
        Ok(falls)
    }
    /// The switch's snapshot scope was entered by switch(). Checks stay within
    /// that scope; failed tests never jump into/out of an arm cleanup region.
    fn enum_switch(
        &mut self,
        statement: ast::NodeId,
        value: Register,
        arms: &[ast::MatchArm],
        active: bool,
        span: Span,
    ) -> Result<bool> {
        use crate::hir::CheckedPattern as P;
        let mut exits = Vec::new();
        let mut falls = false;
        let mut open = true;
        let mut covered_tags = BTreeSet::new();
        for (index, arm) in arms.iter().enumerate() {
            let pattern = self
                .cx
                .semantics
                .match_arm_patterns
                .get(&(statement, index))
                .cloned()
                .ok_or_else(|| {
                    LowerError::unsupported(
                        "enum matching requires checked pattern identities",
                        arm.span,
                    )
                })?;
            let mut possible = open;
            match &pattern {
                P::Wildcard | P::Binding(_) => open = false,
                P::Variant { tag, payload, .. } => {
                    possible &= !covered_tags.contains(tag);
                    if payload
                        .iter()
                        .all(|p| matches!(p, P::Wildcard | P::Binding(_)))
                    {
                        covered_tags.insert(*tag);
                    }
                }
                _ => {
                    return Err(LowerError::invalid(
                        "enum pattern/value type mismatch",
                        arm.span,
                    ));
                }
            }
            let mut failures = Vec::new();
            let mut bindings = Vec::new();
            self.pattern_tests(&pattern, value, &mut failures, &mut bindings, arm.span)?;
            self.push_scope(Scope::default(), arm.span);
            for (id, src) in bindings {
                let checked = self
                    .cx
                    .semantics
                    .bindings
                    .get(id.0 as usize)
                    .ok_or_else(|| {
                        LowerError::invalid("invalid checked pattern binding", arm.span)
                    })?;
                let name = checked.name.clone();
                let copy = self.copy(src, arm.span)?;
                self.bind_value(&name, copy, false, Some(id), arm.span)?;
            }
            let arm_falls = self.block(&arm.body, active && possible)?;
            if arm_falls {
                self.release_scopes(self.scopes.len() - 1, None, arm.span);
            }
            self.pop_scope(arm.span);
            if arm_falls {
                exits.push(self.jump(arm.span));
            }
            falls |= possible && arm_falls;
            let no = self.pc();
            for at in failures {
                let Op::Branch { if_true, .. } = self.code[at].op else {
                    unreachable!()
                };
                self.patch_branch(at, if_true, no);
            }
        }
        // Defensive terminal for malformed/nonexhaustive decision chains. Even
        // exhaustive source patterns must not read an uninitialized return slot.
        self.emit(
            Op::Trap {
                message: "non-exhaustive match: no arm matched".into(),
            },
            span,
        );
        let end = self.pc();
        for exit in exits {
            self.patch_jump(exit, end);
        }
        self.release_scopes(self.scopes.len() - 1, None, span);
        self.pop_scope(Span::default());
        Ok(falls)
    }
    fn pattern_tests(
        &mut self,
        pattern: &crate::hir::CheckedPattern,
        value: Register,
        failures: &mut Vec<usize>,
        bindings: &mut Vec<(BindingId, Register)>,
        span: Span,
    ) -> Result<()> {
        use crate::hir::CheckedPattern as P;
        let ty = self.ty(value).clone();
        let constant = match pattern {
            P::Wildcard => return Ok(()),
            P::Binding(id) => {
                bindings.push((*id, value));
                return Ok(());
            }
            P::Bool(v) if ty == ValueType::Bool => Constant::Bool(*v),
            P::String(v) if ty == ValueType::String => Constant::String(v.clone()),
            P::Int(v) if matches!(ty, ValueType::Int { .. }) => {
                let ValueType::Int { bits, signed } = ty else {
                    unreachable!()
                };
                let in_range = if signed {
                    let bound = 1i128 << (bits - 1);
                    (-bound..bound).contains(&i128::from(*v))
                } else {
                    *v >= 0 && u128::from(*v as u64) < (1u128 << bits)
                };
                if !in_range {
                    let never = self.constant(ValueType::Bool, Constant::Bool(false), span)?;
                    self.pattern_branch(never, failures, span);
                    return Ok(());
                }
                Constant::Int(*v as u64)
            }
            P::Variant {
                owner,
                tag,
                payload,
            } => {
                let Some((symbol, variants)) = self.cx.enum_definition(&ty) else {
                    return Err(LowerError::invalid(
                        "variant pattern needs enum layout",
                        span,
                    ));
                };
                if symbol != owner.0 {
                    return Err(LowerError::invalid(
                        "checked variant pattern owner mismatch",
                        span,
                    ));
                }
                let variant = variants.get(*tag).ok_or_else(|| {
                    LowerError::invalid("checked pattern tag out of bounds", span)
                })?;
                if variant.payload.len() != payload.len() {
                    return Err(LowerError::invalid(
                        "checked pattern payload count mismatch",
                        span,
                    ));
                }
                let tag = u32::try_from(*tag)
                    .map_err(|_| LowerError::invalid("pattern enum tag overflow", span))?;
                let actual = self.alloc(ValueType::int(), span)?;
                self.emit(
                    Op::EnumTag {
                        dst: actual,
                        src: value,
                    },
                    span,
                );
                let expected =
                    self.constant(ValueType::int(), Constant::Int(u64::from(tag)), span)?;
                let equal = self.binary(BinaryOp::Eq, actual, expected, span)?;
                self.pattern_branch(equal, failures, span);
                for (index, (pattern, ty)) in payload.iter().zip(&variant.payload).enumerate() {
                    // A wildcard observes neither the value nor its managed backing.
                    if matches!(pattern, P::Wildcard) {
                        continue;
                    }
                    let dst = self.alloc(ty.clone(), span)?;
                    let index = u32::try_from(index)
                        .map_err(|_| LowerError::invalid("enum payload index overflow", span))?;
                    self.emit(
                        Op::EnumPayload {
                            dst,
                            src: value,
                            tag,
                            index,
                        },
                        span,
                    );
                    self.pattern_tests(pattern, dst, failures, bindings, span)?;
                }
                return Ok(());
            }
            _ => {
                return Err(LowerError::invalid(
                    "checked pattern/value type mismatch",
                    span,
                ));
            }
        };
        let expected = self.constant(ty, constant, span)?;
        let equal = self.binary(BinaryOp::Eq, value, expected, span)?;
        self.pattern_branch(equal, failures, span);
        Ok(())
    }
    fn pattern_branch(&mut self, condition: Register, failures: &mut Vec<usize>, span: Span) {
        let at = self.branch(condition, span);
        self.patch_branch(at, self.pc(), 0);
        failures.push(at);
    }
    fn finish_loop(&mut self, next: u32, end: u32) -> bool {
        let frame = self.loops.pop().expect("owned loop");
        for jump in frame.breaks {
            self.patch_jump(jump, end);
        }
        for jump in frame.continues {
            self.patch_jump(jump, next);
        }
        frame.reachable_break
    }
    fn assign(
        &mut self,
        target: &Expr,
        op: Option<BinaryOp>,
        value: &Expr,
        span: Span,
    ) -> Result<()> {
        match &target.kind {
            ExprKind::Path(path) if path.len() == 1 => {
                let local = self
                    .lookup_expr(target)?
                    .ok_or_else(|| LowerError::invalid("unknown assignment target", target.span))?;
                if !local.mutable {
                    return Err(LowerError::invalid(
                        "assignment needs a var binding",
                        target.span,
                    ));
                }
                if local.place {
                    let ty = self.local_storage_type(&local).clone();
                    let old = if op.is_some() {
                        Some(self.local_read(&local, true, target.span)?)
                    } else {
                        None
                    };
                    let mut src = self.expr(value, Some(&ty))?;
                    if let (Some(op), Some(old)) = (op, old) {
                        src = self.binary(op, old, src, span)?;
                    }
                    src = self.coerce(src, Some(&ty), span)?;
                    for frame in &mut self.refinements {
                        frame.remove(&local.reg);
                    }
                    self.emit(
                        Op::StorePlace {
                            place: local.reg,
                            src,
                        },
                        span,
                    );
                } else {
                    let old = op.map(|_| self.copy(local.reg, target.span)).transpose()?;
                    let ty = self.ty(local.reg).clone();
                    let mut src = self.expr(value, Some(&ty))?;
                    if let (Some(op), Some(old)) = (op, old) {
                        src = self.binary(op, old, src, span)?;
                    }
                    let storage = self.ty(local.reg).clone();
                    src = self.coerce(src, Some(&storage), span)?;
                    for frame in &mut self.refinements {
                        frame.remove(&local.reg);
                    }
                    self.emit(
                        Op::Copy {
                            dst: local.reg,
                            src,
                        },
                        span,
                    );
                }
            }
            ExprKind::Field { .. }
                if matches!(
                    self.cx
                        .semantics
                        .expressions
                        .get(&target.id)
                        .and_then(|e| e.resolution.as_ref()),
                    Some(Resolution::Field { .. })
                ) =>
            {
                let place = self.place(target)?;
                let ty = match self.ty(place) {
                    ValueType::Place(inner) => (**inner).clone(),
                    _ => {
                        return Err(LowerError::invalid(
                            "field assignment place has no value type",
                            target.span,
                        ));
                    }
                };
                let mut src = if let Some(op) = op {
                    let old = self.alloc(ty.clone(), target.span)?;
                    self.emit(Op::LoadPlace { dst: old, place }, target.span);
                    let right = self.expr(value, Some(&ty))?;
                    self.binary(op, old, right, span)?
                } else {
                    self.expr(value, Some(&ty))?
                };
                src = self.coerce(src, Some(&ty), span)?;
                self.emit(Op::StorePlace { place, src }, span);
            }
            ExprKind::Field { base, name } if name == "message" => {
                // Error is a value layout. Projected writes update its message
                // in the original place, never mutating another value-copy.
                let (old, place) = match &base.kind {
                    ExprKind::Path(path) if path.len() == 1 => {
                        let local = self
                            .lookup_expr(base)?
                            .ok_or_else(|| LowerError::invalid("unknown Error place", span))?;
                        let old = self.expr(base, Some(&ValueType::Error))?;
                        (old, (Some(local), None, None))
                    }
                    ExprKind::Index { base, index } => {
                        let base = self.receiver(base)?;
                        if self.ty(base).element() != Some(&ValueType::Error) {
                            return Err(LowerError::invalid(
                                "Error message element must have Error type",
                                span,
                            ));
                        }
                        let index = self.expr(index, None)?;
                        let old = self.alloc(ValueType::Error, span)?;
                        self.emit(
                            Op::Index {
                                dst: old,
                                base,
                                index,
                            },
                            span,
                        );
                        (old, (None, Some((base, index)), None))
                    }
                    ExprKind::Field { base: parent, .. } => {
                        let parent = self.receiver(parent)?;
                        let (field, ty) = self.struct_field(base, parent)?;
                        if ty != ValueType::Error {
                            return Err(LowerError::invalid(
                                "Error message field must have Error type",
                                span,
                            ));
                        }
                        let old = self.alloc(ValueType::Error, span)?;
                        self.emit(
                            Op::Field {
                                dst: old,
                                base: parent,
                                field,
                            },
                            span,
                        );
                        (old, (None, None, Some((parent, field))))
                    }
                    _ => {
                        return Err(LowerError::invalid(
                            "Error message assignment requires addressable Error storage",
                            span,
                        ));
                    }
                };
                let message = if let Some(op) = op {
                    let old_message = self.alloc(ValueType::String, span)?;
                    self.emit(
                        Op::ErrorMessage {
                            dst: old_message,
                            src: old,
                        },
                        span,
                    );
                    let right = self.expr(value, Some(&ValueType::String))?;
                    self.binary(op, old_message, right, span)?
                } else {
                    self.expr(value, Some(&ValueType::String))?
                };
                let new = self.alloc(ValueType::Error, span)?;
                self.emit(
                    Op::ErrorMessageUpdate {
                        dst: new,
                        old,
                        message,
                    },
                    span,
                );
                if let Some(local) = place.0 {
                    let storage = self.local_storage_type(&local).clone();
                    let src = self.coerce(new, Some(&storage), span)?;
                    if local.place {
                        self.emit(
                            Op::StorePlace {
                                place: local.reg,
                                src,
                            },
                            span,
                        );
                    } else {
                        self.emit(
                            Op::Copy {
                                dst: local.reg,
                                src,
                            },
                            span,
                        );
                    }
                } else if let Some((base, index)) = place.1 {
                    self.emit(
                        Op::StoreIndex {
                            base,
                            index,
                            value: new,
                        },
                        span,
                    );
                } else if let Some((base, field)) = place.2 {
                    self.emit(
                        Op::StoreField {
                            base,
                            field,
                            value: new,
                        },
                        span,
                    );
                }
            }
            ExprKind::Index { index, .. } => {
                if matches!(index.kind, ExprKind::Range { .. }) {
                    return Err(LowerError::unsupported(
                        "slice-view assignment is not supported by bytecode",
                        target.span,
                    ));
                }
                let place = self.place(target)?;
                let ty = match self.ty(place) {
                    ValueType::Place(inner) => (**inner).clone(),
                    _ => {
                        return Err(LowerError::invalid(
                            "index assignment place has no value type",
                            target.span,
                        ));
                    }
                };
                // Constructing the place checks bounds before RHS effects.
                let mut src = if let Some(op) = op {
                    let old = self.alloc(ty.clone(), target.span)?;
                    self.emit(Op::LoadPlace { dst: old, place }, target.span);
                    let right = self.expr(value, Some(&ty))?;
                    self.binary(op, old, right, span)?
                } else {
                    self.expr(value, Some(&ty))?
                };
                src = self.coerce(src, Some(&ty), span)?;
                self.emit(Op::StorePlace { place, src }, span);
            }
            _ => {
                return Err(LowerError::unsupported(
                    "assignment projection is not supported by bytecode",
                    target.span,
                ));
            }
        }
        Ok(())
    }
    fn for_loop(
        &mut self,
        name: &str,
        iterable: &Expr,
        body: &[Stmt],
        active: bool,
        identity: Option<BindingId>,
        span: Span,
    ) -> Result<()> {
        self.push_scope(Scope::default(), span);
        if let ExprKind::Range {
            start,
            end,
            inclusive,
        } = &iterable.kind
        {
            let Some(end) = end else {
                return Err(LowerError::unsupported(
                    "unbounded for ranges are not supported by bytecode",
                    iterable.span,
                ));
            };
            let first = if let Some(start) = start {
                self.bound(start)?
            } else {
                self.constant(ValueType::int(), Constant::Int(0), span)?
            };
            let end_reg = self.bound(end)?;
            let counter = self.copy(first, span)?;
            self.bind(name, counter, false, identity, false, span)?;
            let one = self.constant(ValueType::int(), Constant::Int(1), span)?;
            let start_pc = self.pc();
            let cmp = self.binary(
                if *inclusive {
                    BinaryOp::Le
                } else {
                    BinaryOp::Lt
                },
                counter,
                end_reg,
                span,
            )?;
            let branch = self.branch(cmp, span);
            let yes = self.pc();
            self.loops.push(Loop {
                scope_depth: self.scopes.len(),
                ..Loop::default()
            });
            self.block(body, active)?;
            let next = self.pc();
            // Inclusive i64::MAX must stop without a wrapping increment.
            let done_branch = if *inclusive {
                let done = self.binary(BinaryOp::Eq, counter, end_reg, span)?;
                Some(self.branch(done, span))
            } else {
                None
            };
            let increment = self.pc();
            let added = self.binary(BinaryOp::Add, counter, one, span)?;
            self.emit(
                Op::Copy {
                    dst: counter,
                    src: added,
                },
                span,
            );
            self.emit(Op::Jump { target: start_pc }, span);
            let exit = self.pc();
            self.patch_branch(branch, yes, exit);
            if let Some(done) = done_branch {
                self.patch_branch(done, exit, increment);
            }
            self.finish_loop(next, exit);
        } else {
            let mut base = self.expr(iterable, None)?;
            let elem = self.ty(base).element().cloned().ok_or_else(|| {
                LowerError::invalid("for needs finite range or collection", iterable.span)
            })?;
            if matches!(
                self.ty(base),
                ValueType::List { .. } | ValueType::Slice { .. }
            ) {
                let snapshot = self.alloc(
                    ValueType::Slice {
                        element: Box::new(elem.clone()),
                    },
                    span,
                )?;
                self.emit(
                    Op::Snapshot {
                        dst: snapshot,
                        src: base,
                    },
                    span,
                );
                base = snapshot;
            }
            // The snapshot belongs to the iterator scope, including zero-trip
            // loops, break exits and early returns. It survives body continues.
            self.scopes.last_mut().unwrap().owned.push(base);
            self.preserve.insert(base);
            // expr(path) Copy'd the array, including its value elements.
            let len = self.len(base, span)?;
            let counter = self.constant(ValueType::int(), Constant::Int(0), span)?;
            let one = self.constant(ValueType::int(), Constant::Int(1), span)?;
            let item = self.alloc(elem.clone(), span)?;
            let item_place = if self.addressed(identity, name) {
                let place = self.alloc(ValueType::Place(Box::new(elem)), span)?;
                self.bind(name, place, false, identity, true, span)?;
                Some(place)
            } else {
                self.bind(name, item, false, identity, false, span)?;
                None
            };
            let start = self.pc();
            let cmp = self.binary(BinaryOp::Lt, counter, len, span)?;
            let branch = self.branch(cmp, span);
            let yes = self.pc();
            self.emit(
                Op::Index {
                    dst: item,
                    base,
                    index: counter,
                },
                span,
            );
            if let Some(place) = item_place {
                self.emit(
                    Op::PlaceNew {
                        dst: place,
                        src: item,
                    },
                    span,
                );
            }
            self.loops.push(Loop {
                scope_depth: self.scopes.len(),
                ..Loop::default()
            });
            self.block(body, active)?;
            let next = self.pc();
            let added = self.binary(BinaryOp::Add, counter, one, span)?;
            self.emit(
                Op::Copy {
                    dst: counter,
                    src: added,
                },
                span,
            );
            self.emit(Op::Jump { target: start }, span);
            let exit = self.pc();
            self.patch_branch(branch, yes, exit);
            self.finish_loop(next, exit);
        }
        self.release_scopes(self.scopes.len() - 1, None, span);
        self.pop_scope(span);
        Ok(())
    }
}

fn has_task_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Spawn(_) => true,
        ExprKind::Closure { .. } => false,
        ExprKind::Binary { left, right, .. } | ExprKind::Coalesce { left, right } => {
            has_task_expr(left) || has_task_expr(right)
        }
        ExprKind::Call { callee, args, .. } => {
            has_task_expr(callee) || args.iter().any(|a| has_task_expr(&a.value))
        }
        ExprKind::Field { base, .. }
        | ExprKind::SafeField { base, .. }
        | ExprKind::Unary { expr: base, .. }
        | ExprKind::Try(base)
        | ExprKind::Cast { expr: base, .. } => has_task_expr(base),
        ExprKind::Index { base, index } => has_task_expr(base) || has_task_expr(index),
        ExprKind::Range { start, end, .. } => {
            start.as_deref().is_some_and(has_task_expr) || end.as_deref().is_some_and(has_task_expr)
        }
        ExprKind::Array(values) | ExprKind::Vec(values) => values.iter().any(has_task_expr),
        ExprKind::Struct { fields, .. } => fields.iter().any(|(_, v)| has_task_expr(v)),
        _ => false,
    }
}
fn has_task_stmt(s: &Stmt) -> bool {
    match &s.kind {
        StmtKind::Scope(_) => true,
        StmtKind::Let { value, .. } | StmtKind::Expr(value) | StmtKind::Throw(value) => {
            has_task_expr(value)
        }
        StmtKind::Assign { target, value, .. } => has_task_expr(target) || has_task_expr(value),
        StmtKind::Return(value) => value.as_ref().is_some_and(has_task_expr),
        StmtKind::TryCatch {
            body, catch_body, ..
        } => has_task_work(body) || has_task_work(catch_body),
        StmtKind::If {
            condition,
            then_body,
            else_body,
        } => has_task_expr(condition) || has_task_work(then_body) || has_task_work(else_body),
        StmtKind::While { condition, body } => has_task_expr(condition) || has_task_work(body),
        StmtKind::For { iterable, body, .. } => has_task_expr(iterable) || has_task_work(body),
        StmtKind::CFor {
            init,
            condition,
            step,
            body,
        } => {
            init.as_deref().is_some_and(has_task_stmt)
                || condition.as_ref().is_some_and(has_task_expr)
                || step.as_deref().is_some_and(has_task_stmt)
                || has_task_work(body)
        }
        StmtKind::Loop(body) | StmtKind::Block(body) | StmtKind::Defer(body) => has_task_work(body),
        StmtKind::Match { value, arms } => {
            has_task_expr(value) || arms.iter().any(|arm| has_task_work(&arm.body))
        }
        StmtKind::Break | StmtKind::Continue => false,
    }
}
fn has_task_work(body: &[Stmt]) -> bool {
    body.iter().any(has_task_stmt)
}
fn control_body(body: &[Stmt]) -> bool {
    body.iter().any(|s| match &s.kind {
        StmtKind::Throw(_) | StmtKind::TryCatch { .. } | StmtKind::Defer(_) => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => control_body(then_body) || control_body(else_body),
        StmtKind::Scope(_) => true,
        StmtKind::CFor { body, .. }
        | StmtKind::While { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Loop(body)
        | StmtKind::Block(body) => control_body(body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| control_body(&a.body)),
        _ => false,
    })
}

#[cfg(test)]
mod checked_identity_tests {
    use super::*;

    #[test]
    fn checked_identity_reads_and_writes_ignore_debug_spelling() {
        let checked = crate::compile_checked(
            "func main()int{var value=1;value+=2;{const value=9;assert_eq(value,9);}return value;}",
        )
        .unwrap();
        let mut program = checked.program().clone();
        let ast::Item::Function(main) = &mut program.items[0] else {
            panic!()
        };
        let StmtKind::Let { name, .. } = &mut main.body[0].kind else {
            panic!()
        };
        *name = "outer_display".into();
        let StmtKind::Assign { target, .. } = &mut main.body[1].kind else {
            panic!()
        };
        target.kind = ExprKind::Path(vec!["write_display".into()]);
        let StmtKind::Return(Some(value)) = &mut main.body[3].kind else {
            panic!()
        };
        value.kind = ExprKind::Path(vec!["read_display".into()]);
        // An internal debug-name rewrite, not a public unchecked source path.
        let snapshot = crate::hir::CheckedProgram::new(program, checked.semantics().clone());
        let module = lower_checked(&snapshot, "main").unwrap();
        assert_eq!(
            super::super::execute::execute(&module)
                .unwrap()
                .value
                .as_int(),
            Some(3)
        );
    }

    #[test]
    fn checked_identity_parameters_and_calls_ignore_debug_spelling() {
        let checked = crate::compile_checked(
            "func id[T](value T)T{return value;}func main()int8{return id[int8](7);}",
        )
        .unwrap();
        let mut program = checked.program().clone();
        let ast::Item::Function(id) = &mut program.items[0] else {
            panic!()
        };
        id.params[0].name = "parameter_display".into();
        let StmtKind::Return(Some(value)) = &mut id.body[0].kind else {
            panic!()
        };
        value.kind = ExprKind::Path(vec!["parameter_read_display".into()]);
        let ast::Item::Function(main) = &mut program.items[1] else {
            panic!()
        };
        let StmtKind::Return(Some(call)) = &mut main.body[0].kind else {
            panic!()
        };
        let ExprKind::Call {
            callee, type_args, ..
        } = &mut call.kind
        else {
            panic!()
        };
        callee.kind = ExprKind::Path(vec!["callee_display".into()]);
        *type_args = vec![Type::named("string")]; // Checked type arguments, not AST hints, win.
        let snapshot = crate::hir::CheckedProgram::new(program, checked.semantics().clone());
        let module = lower_checked(&snapshot, "main").unwrap();
        assert_eq!(
            super::super::execute::execute(&module)
                .unwrap()
                .value
                .as_int(),
            Some(7)
        );
    }
}
