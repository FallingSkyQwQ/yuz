use crate::ast::*;
use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::Deref,
    rc::{Rc, Weak},
};

type Cell = Rc<RefCell<Value>>;
type Storage = Rc<RefCell<Vec<Value>>>;

/// Values exposed by the reference interpreter. Clone implements language value
/// copying (including arrays/structs), while List and slice backing is shared.
pub enum Value {
    Int(i64),
    Integer {
        value: i64,
        bits: u8,
        unsigned: bool,
    },
    Float(f64),
    Float32(f32),
    Bool(bool),
    String(String),
    Char(char),
    Unit,
    Null,
    Array(Storage),
    Vec(VectorValue),
    Slice(SliceValue),
    Struct {
        name: String,
        fields: BTreeMap<String, Value>,
    },
    Variant {
        enum_name: String,
        name: String,
        values: Vec<Value>,
    },
    Range {
        start: Option<i64>,
        end: Option<i64>,
        inclusive: bool,
    },
    Function(String),
    FunctionInstance(Rc<NamedFunctionValue>),
    Closure(Rc<ClosureValue>),
    Weak(WeakValue),
    Task(TaskValue),
    #[doc(hidden)]
    Namespace(String),
}
/// Owner/group-bound task handle. Execution is eager in this first runtime
/// increment: each task runs to completion at `spawn` and stores its result or
/// business Error here. The state is still a shared cell so a later scheduler
/// can replace eager settlement with polling/waiting without changing handles.
#[derive(Clone)]
pub struct TaskValue(Rc<RefCell<TaskState>>);
struct TaskState {
    outcome: Option<Result<Value, (Value, Span)>>,
    observed: bool,
    expired: bool,
    result_type: Option<Type>,
}
#[derive(Default)]
struct RefTaskGroup {
    tasks: Vec<Rc<RefCell<TaskState>>>,
    finalized: bool,
}
fn finalize_ref_group(
    group: &Rc<RefCell<RefTaskGroup>>,
    cancel: bool,
) -> Option<(Value, Span)> {
    let tasks = {
        let mut group = group.borrow_mut();
        if group.finalized {
            return None;
        }
        group.finalized = true;
        std::mem::take(&mut group.tasks)
    };
    let mut failure = None;
    for task in tasks {
        let mut state = task.borrow_mut();
        if !cancel && failure.is_none() && !state.observed && !state.expired {
            if let Some(Err((value, span))) = &state.outcome {
                failure = Some((value.clone(), *span));
            }
        }
        state.expired = true;
    }
    failure
}
/// Shared vector header; slices hold the backing, not this header. Growth
/// replaces backing for every Vec alias, while existing slices keep the old one.
#[derive(Clone)]
pub struct VectorValue {
    inner: Rc<RefCell<VectorState>>,
}
struct VectorState {
    storage: Storage,
    len: usize,
    element_type: Option<Type>,
}
impl VectorValue {
    fn new(values: Vec<Value>) -> Self {
        let len = values.len();
        Self {
            inner: Rc::new(RefCell::new(VectorState {
                storage: Rc::new(RefCell::new(values)),
                len,
                element_type: None,
            })),
        }
    }
    fn backing(&self) -> (Storage, usize) {
        let state = self.inner.borrow();
        (state.storage.clone(), state.len)
    }
}
#[derive(Clone)]
pub struct SliceValue {
    storage: Storage,
    start: usize,
    len: usize,
}
/// An instantiated named callable is never an anonymous, weak-addressable closure.
pub struct NamedFunctionValue {
    name: String,
    types: BTreeMap<String, Type>,
    signature: FunctionType,
    receiver: Option<CallArg>,
}
pub struct ClosureValue {
    params: Vec<Parameter>,
    return_type: Type,
    throws: bool,
    types: BTreeMap<String, Type>,
    body: Rc<[Stmt]>,
    environment: Rc<Environment>,
}

/// A non-owning managed reference. View references preserve their original
/// backing and range; List references follow the shared header through growth.
/// Its metadata is shared so cloning a Value on a register/binding read stays
/// shallow without changing identity or type-refinement isolation.
#[derive(Clone)]
pub struct WeakValue(Rc<WeakInner>);
struct WeakInner {
    target: WeakTarget,
    target_type: Type,
}
#[derive(Clone)]
enum WeakTarget {
    List(Weak<RefCell<VectorState>>),
    View {
        storage: Weak<RefCell<Vec<Value>>>,
        start: usize,
        len: usize,
    },
    Closure(Weak<ClosureValue>),
}
impl WeakValue {
    fn new(target: WeakTarget, target_type: Type) -> Self {
        Self(Rc::new(WeakInner {
            target,
            target_type,
        }))
    }
    #[inline]
    fn target_type(&self) -> &Type {
        &self.0.target_type
    }
    /// Refine the static target type without mutating aliases of this handle.
    fn with_target_type(self, target_type: Type) -> Self {
        if self.0.target_type == target_type {
            self
        } else {
            Self(Rc::new(WeakInner {
                target: self.0.target.clone(),
                target_type,
            }))
        }
    }
    /// Upgrade without retaining the target in the weak reference itself.
    pub fn get(&self) -> Value {
        match &self.0.target {
            WeakTarget::List(inner) => inner
                .upgrade()
                .map(|inner| Value::Vec(VectorValue { inner })),
            WeakTarget::View {
                storage,
                start,
                len,
            } => storage.upgrade().map(|storage| {
                Value::Slice(SliceValue {
                    storage,
                    start: *start,
                    len: *len,
                })
            }),
            WeakTarget::Closure(closure) => closure.upgrade().map(Value::Closure),
        }
        .unwrap_or(Value::Null)
    }
}
impl PartialEq for WeakValue {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0.target, &other.0.target) {
            (WeakTarget::List(a), WeakTarget::List(b)) => Weak::ptr_eq(a, b),
            (
                WeakTarget::View {
                    storage: a,
                    start: x,
                    len: n,
                },
                WeakTarget::View {
                    storage: b,
                    start: y,
                    len: m,
                },
            ) => Weak::ptr_eq(a, b) && x == y && n == m,
            (WeakTarget::Closure(a), WeakTarget::Closure(b)) => Weak::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Value {
    /// Snapshot the contents of an array, vector, or slice.
    pub fn elements(&self) -> Option<Vec<Value>> {
        match self {
            Self::Array(s) => Some(s.borrow().clone()),
            Self::Vec(v) => {
                let (s, len) = v.backing();
                Some(s.borrow().get(..len)?.to_vec())
            }
            Self::Slice(s) => s
                .storage
                .borrow()
                .get(s.start..s.start + s.len)
                .map(|v| v.to_vec()),
            _ => None,
        }
    }
    pub fn as_int(&self) -> Option<i64> {
        match self {
            Self::Int(v) | Self::Integer { value: v, .. } => Some(*v),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        if let Self::Bool(v) = self {
            Some(*v)
        } else {
            None
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        if let Self::String(v) = self {
            Some(v)
        } else {
            None
        }
    }
    fn shallow(&self) -> Self {
        match self {
            Self::Array(s) => Self::Array(s.clone()),
            Self::Struct { name, fields } => Self::Struct {
                name: name.clone(),
                fields: fields
                    .iter()
                    .map(|(k, v)| (k.clone(), v.shallow()))
                    .collect(),
            },
            Self::Variant {
                enum_name,
                name,
                values,
            } => Self::Variant {
                enum_name: enum_name.clone(),
                name: name.clone(),
                values: values.iter().map(Self::shallow).collect(),
            },
            _ => self.clone(),
        }
    }
    fn type_name(&self) -> &str {
        match self {
            Self::Int(_) => "int64",
            Self::Integer { bits, unsigned, .. } => match (*bits, *unsigned) {
                (8, false) => "int8",
                (16, false) => "int16",
                (32, false) => "int32",
                (8, true) => "uint8",
                (16, true) => "uint16",
                (32, true) => "uint32",
                (64, true) => "uint64",
                _ => "int64",
            },
            Self::Float(_) => "float64",
            Self::Float32(_) => "float32",
            Self::Bool(_) => "bool",
            Self::String(_) => "string",
            Self::Char(_) => "char",
            Self::Unit => "()",
            Self::Null => "null",
            Self::Array(_) => "array",
            Self::Vec(_) => "List",
            Self::Slice(_) => "slice",
            Self::Struct { name, .. } => name,
            Self::Variant { enum_name, .. } => enum_name,
            Self::Range { .. } => "range",
            Self::Function(_) | Self::FunctionInstance(_) | Self::Closure(_) => "function",
            Self::Weak(_) => "Weak",
            Self::Task(_) => "Task",
            Self::Namespace(_) => "namespace",
        }
    }
}
impl Clone for Value {
    fn clone(&self) -> Self {
        match self {
            Self::Int(v) => Self::Int(*v),
            Self::Integer {
                value,
                bits,
                unsigned,
            } => Self::Integer {
                value: *value,
                bits: *bits,
                unsigned: *unsigned,
            },
            Self::Float(v) => Self::Float(*v),
            Self::Float32(v) => Self::Float32(*v),
            Self::Bool(v) => Self::Bool(*v),
            Self::String(v) => Self::String(v.clone()),
            Self::Char(v) => Self::Char(*v),
            Self::Unit => Self::Unit,
            Self::Null => Self::Null,
            Self::Array(v) => Self::Array(Rc::new(RefCell::new(v.borrow().clone()))),
            Self::Vec(v) => Self::Vec(v.clone()),
            Self::Slice(v) => Self::Slice(v.clone()),
            Self::Struct { name, fields } => Self::Struct {
                name: name.clone(),
                fields: fields.clone(),
            },
            Self::Variant {
                enum_name,
                name,
                values,
            } => Self::Variant {
                enum_name: enum_name.clone(),
                name: name.clone(),
                values: values.clone(),
            },
            Self::Range {
                start,
                end,
                inclusive,
            } => Self::Range {
                start: *start,
                end: *end,
                inclusive: *inclusive,
            },
            Self::Function(v) => Self::Function(v.clone()),
            Self::FunctionInstance(v) => Self::FunctionInstance(v.clone()),
            Self::Closure(v) => Self::Closure(v.clone()),
            Self::Weak(v) => Self::Weak(v.clone()),
            Self::Task(v) => Self::Task(v.clone()),
            Self::Namespace(v) => Self::Namespace(v.clone()),
        }
    }
}
fn format_value(v: &Value, f: &mut fmt::Formatter<'_>, depth: usize) -> fmt::Result {
    format_inner(v, f, depth, &mut BTreeSet::new())
}
fn collection_identity(v: &Value) -> Option<(usize, usize, usize)> {
    match v {
        Value::Array(s) => Some((Rc::as_ptr(s) as usize, 0, s.borrow().len())),
        Value::Vec(v) => {
            let (s, len) = v.backing();
            Some((Rc::as_ptr(&s) as usize, 0, len))
        }
        Value::Slice(s) => Some((Rc::as_ptr(&s.storage) as usize, s.start, s.len)),
        _ => None,
    }
}
fn format_inner(
    v: &Value,
    f: &mut fmt::Formatter<'_>,
    depth: usize,
    seen: &mut BTreeSet<(usize, usize, usize)>,
) -> fmt::Result {
    if depth > 64 {
        return f.write_str("<recursive value>");
    }
    let identity = collection_identity(v);
    if identity.is_some_and(|key| !seen.insert(key)) {
        return f.write_str("<cycle>");
    }
    let result = match v {
        Value::Int(v) => write!(f, "{v}"),
        Value::Integer {
            value,
            unsigned: true,
            ..
        } => write!(f, "{}", *value as u64),
        Value::Integer { value, .. } => write!(f, "{value}"),
        Value::Float(v) => write!(f, "{v}"),
        Value::Float32(v) => write!(f, "{v}"),
        Value::Bool(v) => write!(f, "{v}"),
        Value::String(v) => f.write_str(v),
        Value::Char(v) => write!(f, "{v}"),
        Value::Unit => f.write_str("()"),
        Value::Null => f.write_str("null"),
        Value::Vec(v) => {
            let (s, len) = v.backing();
            let data = s.borrow();
            f.write_str("[")?;
            for (i, v) in data.iter().take(len).enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                format_inner(v, f, depth + 1, seen)?;
            }
            f.write_str("]")
        }
        Value::Array(s) => {
            f.write_str("[")?;
            for (i, v) in s.borrow().iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                format_inner(v, f, depth + 1, seen)?;
            }
            f.write_str("]")
        }
        Value::Slice(s) => {
            let data = s.storage.borrow();
            f.write_str("[")?;
            if let Some(vs) = data.get(s.start..s.start + s.len) {
                for (i, v) in vs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    format_inner(v, f, depth + 1, seen)?;
                }
            }
            f.write_str("]")
        }
        Value::Struct { name, fields } => {
            write!(f, "{name} {{ ")?;
            for (i, (k, v)) in fields.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{k}: ")?;
                format_inner(v, f, depth + 1, seen)?;
            }
            f.write_str(" }")
        }
        Value::Variant { name, values, .. } => {
            f.write_str(name)?;
            if !values.is_empty() {
                f.write_str("(")?;
                for (i, v) in values.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    format_inner(v, f, depth + 1, seen)?;
                }
                f.write_str(")")?;
            }
            Ok(())
        }
        Value::Range {
            start,
            end,
            inclusive,
        } => {
            if let Some(v) = start {
                write!(f, "{v}")?;
            }
            f.write_str(if *inclusive { "..=" } else { ".." })?;
            if let Some(v) = end {
                write!(f, "{v}")?;
            }
            Ok(())
        }
        Value::Function(name) => write!(f, "<fn {name}>"),
        Value::FunctionInstance(value) => write!(f, "<fn {}>", value.name),
        Value::Closure(_) => f.write_str("<closure>"),
        Value::Weak(_) => f.write_str("<weak>"),
        Value::Task(_) => f.write_str("<task>"),
        Value::Namespace(n) => write!(f, "<namespace {n}>"),
    };
    if let Some(key) = identity {
        seen.remove(&key);
    }
    result
}
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format_value(self, f, 0)
    }
}
impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format_value(self, f, 0)
    }
}
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        values_equal(self, other, 0)
    }
}
fn integer(v: &Value) -> Option<(i64, u8, bool)> {
    match v {
        Value::Int(i) => Some((*i, 64, false)),
        Value::Integer {
            value,
            bits,
            unsigned,
        } => Some((*value, *bits, *unsigned)),
        _ => None,
    }
}
fn floating(v: &Value) -> Option<(f64, bool)> {
    match v {
        Value::Float(v) => Some((*v, false)),
        Value::Float32(v) => Some((*v as f64, true)),
        _ => None,
    }
}
fn truncate_integer(raw: i64, bits: u8, unsigned: bool) -> i64 {
    if bits == 64 {
        raw
    } else if unsigned {
        (raw as u64 & ((1u64 << bits) - 1)) as i64
    } else {
        let shift = 64 - bits;
        (raw << shift) >> shift
    }
}
fn integer_value(raw: i64, bits: u8, unsigned: bool) -> Value {
    let value = truncate_integer(raw, bits, unsigned);
    if bits == 64 && !unsigned {
        Value::Int(value)
    } else {
        Value::Integer {
            value,
            bits,
            unsigned,
        }
    }
}
fn read_value(value: &Value, copy: bool) -> Value {
    if copy { value.clone() } else { value.shallow() }
}
fn values_equal(a: &Value, b: &Value, depth: usize) -> bool {
    equal_inner(a, b, depth, &mut BTreeSet::new())
}
type CollectionIdentity = (usize, usize, usize);
type EqualitySeen = BTreeSet<(CollectionIdentity, CollectionIdentity)>;
fn equal_inner(a: &Value, b: &Value, depth: usize, seen: &mut EqualitySeen) -> bool {
    if depth > 64 {
        return false;
    }
    if let (Some((a, _, au)), Some((b, _, bu))) = (integer(a), integer(b)) {
        return if au == bu {
            a == b
        } else {
            a >= 0 && b >= 0 && a == b
        };
    }
    if let (Some((a, _)), Some((b, _))) = (floating(a), floating(b)) {
        return a == b;
    }
    if let (Some(a), Some(b)) = (collection_identity(a), collection_identity(b))
        && !seen.insert((a, b))
    {
        return true;
    }
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => a == b,
        (Value::Float(a), Value::Float(b)) => a == b,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::String(a), Value::String(b)) => a == b,
        (Value::Char(a), Value::Char(b)) => a == b,
        (Value::Unit, Value::Unit) | (Value::Null, Value::Null) => true,
        (Value::Array(_), Value::Array(_))
        | (Value::Vec(_), Value::Vec(_))
        | (Value::Slice(_), Value::Slice(_)) => {
            let aa = a.elements();
            let bb = b.elements();
            match (aa, bb) {
                (Some(a), Some(b)) => {
                    a.len() == b.len()
                        && a.iter()
                            .zip(&b)
                            .all(|(a, b)| equal_inner(a, b, depth + 1, seen))
                }
                _ => false,
            }
        }
        (
            Value::Struct {
                name: a,
                fields: af,
            },
            Value::Struct {
                name: b,
                fields: bf,
            },
        ) => {
            a == b
                && af.len() == bf.len()
                && af.iter().all(|(k, a)| {
                    bf.get(k)
                        .is_some_and(|b| equal_inner(a, b, depth + 1, seen))
                })
        }
        (
            Value::Variant {
                enum_name: a,
                name: an,
                values: av,
            },
            Value::Variant {
                enum_name: b,
                name: bn,
                values: bv,
            },
        ) => {
            a == b
                && an == bn
                && av.len() == bv.len()
                && av
                    .iter()
                    .zip(bv)
                    .all(|(a, b)| equal_inner(a, b, depth + 1, seen))
        }
        (
            Value::Range {
                start: a,
                end: b,
                inclusive: c,
            },
            Value::Range {
                start: x,
                end: y,
                inclusive: z,
            },
        ) => a == x && b == y && c == z,
        (Value::Function(a), Value::Function(b)) => a == b,
        (Value::Function(a), Value::FunctionInstance(b))
        | (Value::FunctionInstance(b), Value::Function(a)) => {
            *a == b.name && b.receiver.is_none() && b.types.is_empty()
        }
        (Value::FunctionInstance(a), Value::FunctionInstance(b)) => {
            a.name == b.name
                && a.types == b.types
                && match (&a.receiver, &b.receiver) {
                    (None, None) => true,
                    (Some(a), Some(b)) => values_equal(&a.value, &b.value, depth + 1),
                    _ => false,
                }
        }
        (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
        (Value::Weak(a), Value::Weak(b)) => a == b,
        (Value::Task(a), Value::Task(b)) => Rc::ptr_eq(&a.0, &b.0),
        _ => false,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Execution {
    pub stdout: String,
    pub stderr: String,
    pub value: Value,
    pub steps: u64,
}
/// Work and stack limits are independent: even small recursive programs must not
/// overflow the host stack. The hard call-depth ceiling is 16 in this evaluator.
#[derive(Debug, Clone)]
pub struct ExecutionOptions {
    pub instruction_limit: u64,
    pub call_depth_limit: usize,
}
impl Default for ExecutionOptions {
    fn default() -> Self {
        Self {
            instruction_limit: 1_000_000,
            call_depth_limit: 16,
        }
    }
}
pub fn execute(program: &Program) -> Result<Execution, Diagnostic> {
    execute_function(program, "main")
}
pub fn execute_function(program: &Program, name: &str) -> Result<Execution, Diagnostic> {
    execute_function_with_config(
        program,
        name,
        &BTreeMap::new(),
        &ExecutionOptions::default(),
    )
}
pub fn execute_with_resources(
    program: &Program,
    resources: &BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    execute_function_with_resources(program, "main", resources)
}
pub fn execute_function_with_resources(
    program: &Program,
    name: &str,
    resources: &BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    execute_function_with_config(program, name, resources, &ExecutionOptions::default())
}
pub fn execute_with_options(
    program: &Program,
    options: &ExecutionOptions,
) -> Result<Execution, Diagnostic> {
    execute_function_with_options(program, "main", options)
}
pub fn execute_function_with_options(
    program: &Program,
    name: &str,
    options: &ExecutionOptions,
) -> Result<Execution, Diagnostic> {
    execute_function_with_config(program, name, &BTreeMap::new(), options)
}
pub fn execute_function_with_config(
    program: &Program,
    name: &str,
    resources: &BTreeMap<String, Vec<u8>>,
    options: &ExecutionOptions,
) -> Result<Execution, Diagnostic> {
    let mut rt = Runtime::new(program, resources, options)?;
    let function =
        rt.functions.get(name).cloned().ok_or_else(|| {
            Diagnostic::new(format!("function `{name}` not found"), Span::default())
        })?;
    let value = rt
        .invoke(&function, vec![], None, function.span)
        .map_err(|s| rt.unhandled(s, function.span))?;
    let stdout = rt.output.take_stdout();
    let stderr = rt.output.take_stderr();
    Ok(Execution {
        stdout,
        stderr,
        value,
        steps: rt.steps,
    })
}

#[derive(Clone)]
struct Place {
    root: Cell,
    projections: Vec<Projection>,
    binding_depth: usize,
    writable: bool,
    ty: Option<Rc<Type>>,
}
#[derive(Clone)]
enum Projection {
    Field(Rc<str>),
    Index(usize),
}
#[derive(Clone)]
struct Binding {
    place: Place,
    borrowed: bool,
}
struct Environment {
    parent: Option<Rc<Environment>>,
    bindings: RefCell<BTreeMap<String, Binding>>,
}
impl Environment {
    fn new(parent: Option<Rc<Self>>) -> Rc<Self> {
        Rc::new(Self {
            parent,
            bindings: RefCell::new(BTreeMap::new()),
        })
    }
    fn lookup(self: &Rc<Self>, name: &str) -> Option<Binding> {
        let mut env: &Self = &**self;
        loop {
            if let Some(v) = env.bindings.borrow().get(name) {
                return Some(v.clone());
            }
            match env.parent.as_deref() {
                Some(parent) => env = parent,
                None => return None,
            }
        }
    }
    /// Borrow one binding through the lexical chain without cloning its Place.
    fn with_binding<R>(self: &Rc<Self>, name: &str, f: impl FnOnce(&Binding) -> R) -> Option<R> {
        let mut env: &Self = &**self;
        loop {
            {
                let bindings = env.bindings.borrow();
                if let Some(binding) = bindings.get(name) {
                    return Some(f(binding));
                }
            }
            match env.parent.as_deref() {
                Some(parent) => env = parent,
                None => return None,
            }
        }
    }
    fn contains(&self, name: &str) -> bool {
        let mut env: &Self = self;
        loop {
            if env.bindings.borrow().contains_key(name) {
                return true;
            }
            match env.parent.as_deref() {
                Some(parent) => env = parent,
                None => return false,
            }
        }
    }
    fn is_borrowed(&self, name: &str) -> bool {
        let mut env: &Self = self;
        loop {
            if let Some(binding) = env.bindings.borrow().get(name) {
                return binding.borrowed;
            }
            match env.parent.as_deref() {
                Some(parent) => env = parent,
                None => return false,
            }
        }
    }
}
enum CaptureWork<'a> {
    Expr(&'a Expr),
    Stmt(&'a Stmt),
    Block(&'a [Stmt], Vec<&'a str>),
    Enter(Vec<&'a str>),
    Exit,
    Bind(&'a str),
}
fn closure_free_variables<'a>(params: &'a [Parameter], body: &'a [Stmt]) -> BTreeSet<&'a str> {
    let mut scopes: Vec<BTreeSet<&str>> = vec![params.iter().map(|p| p.name.as_str()).collect()];
    let mut free = BTreeSet::new();
    let mut work = vec![CaptureWork::Block(body, vec![])];
    while let Some(step) = work.pop() {
        match step {
            CaptureWork::Enter(names) => scopes.push(names.into_iter().collect()),
            CaptureWork::Exit => {
                scopes.pop();
            }
            CaptureWork::Bind(name) => {
                scopes.last_mut().unwrap().insert(name);
            }
            CaptureWork::Block(body, names) => {
                work.push(CaptureWork::Exit);
                // Deferred free names bind at registration, not after later
                // declarations; mutable capture cells remain shared and late-read.
                work.extend(body.iter().rev().map(CaptureWork::Stmt));
                work.push(CaptureWork::Enter(names));
            }
            CaptureWork::Expr(expr) => {
                use ExprKind::*;
                match &expr.kind {
                    Path(path) if path.len() == 1 => {
                        let name = path[0].as_str();
                        if !scopes.iter().rev().any(|scope| scope.contains(name)) {
                            free.insert(name);
                        }
                    }
                    Array(values) | Vec(values) => {
                        work.extend(values.iter().rev().map(CaptureWork::Expr));
                    }
                    Struct { fields, .. } => {
                        work.extend(fields.iter().rev().map(|(_, e)| CaptureWork::Expr(e)));
                    }
                    Unary { expr, .. } | Try(expr) | Cast { expr, .. } => {
                        work.push(CaptureWork::Expr(expr));
                    }
                    Binary { left, right, .. } | Coalesce { left, right } => {
                        work.push(CaptureWork::Expr(right));
                        work.push(CaptureWork::Expr(left));
                    }
                    Call { callee, args, .. } => {
                        work.extend(args.iter().rev().map(|a| CaptureWork::Expr(&a.value)));
                        work.push(CaptureWork::Expr(callee));
                    }
                    Field { base, .. } | SafeField { base, .. } => {
                        work.push(CaptureWork::Expr(base));
                    }
                    Index { base, index } => {
                        work.push(CaptureWork::Expr(index));
                        work.push(CaptureWork::Expr(base));
                    }
                    Range { start, end, .. } => {
                        if let Some(end) = end {
                            work.push(CaptureWork::Expr(end));
                        }
                        if let Some(start) = start {
                            work.push(CaptureWork::Expr(start));
                        }
                    }
                    Closure { params, body, .. } => {
                        // Nested lambdas also require free outer names, but their
                        // own parameters and enclosing lambda locals shadow them.
                        work.push(CaptureWork::Block(
                            body,
                            params.iter().map(|p| p.name.as_str()).collect(),
                        ));
                    }
                    Spawn(body) => work.push(CaptureWork::Block(body, vec![])),
                    Int(_) | UInt(_) | Float(_) | Bool(_) | String(_) | Char(_) | Unit | Null
                    | Path(_) => {}
                }
            }
            CaptureWork::Stmt(stmt) => {
                use StmtKind::*;
                match &stmt.kind {
                    Let { name, value, .. } => {
                        // Initializers see the previous binding, not the new one.
                        work.push(CaptureWork::Bind(name));
                        work.push(CaptureWork::Expr(value));
                    }
                    Assign { target, value, .. } => {
                        work.push(CaptureWork::Expr(value));
                        work.push(CaptureWork::Expr(target));
                    }
                    Expr(expr) | Throw(expr) => work.push(CaptureWork::Expr(expr)),
                    Return(expr) => {
                        if let Some(expr) = expr {
                            work.push(CaptureWork::Expr(expr));
                        }
                    }
                    TryCatch {
                        body,
                        error,
                        catch_body,
                    } => {
                        work.push(CaptureWork::Block(catch_body, vec![error]));
                        work.push(CaptureWork::Block(body, vec![]));
                    }
                    If {
                        condition,
                        then_body,
                        else_body,
                    } => {
                        work.push(CaptureWork::Block(else_body, vec![]));
                        work.push(CaptureWork::Block(then_body, vec![]));
                        work.push(CaptureWork::Expr(condition));
                    }
                    While { condition, body } => {
                        work.push(CaptureWork::Block(body, vec![]));
                        work.push(CaptureWork::Expr(condition));
                    }
                    For {
                        name,
                        iterable,
                        body,
                    } => {
                        work.push(CaptureWork::Block(body, vec![name]));
                        work.push(CaptureWork::Expr(iterable));
                    }
                    CFor {
                        init,
                        condition,
                        step,
                        body,
                    } => {
                        work.push(CaptureWork::Exit);
                        if let Some(step) = step {
                            work.push(CaptureWork::Stmt(step));
                        }
                        work.push(CaptureWork::Block(body, vec![]));
                        if let Some(condition) = condition {
                            work.push(CaptureWork::Expr(condition));
                        }
                        if let Some(init) = init {
                            work.push(CaptureWork::Stmt(init));
                        }
                        work.push(CaptureWork::Enter(vec![]));
                    }
                    Loop(body) | Block(body) | Scope(body) | Defer(body) => {
                        work.push(CaptureWork::Block(body, vec![]));
                    }
                    Match { value, arms } => {
                        for arm in arms.iter().rev() {
                            let mut names = Vec::new();
                            let mut patterns = vec![&arm.pattern];
                            while let Some(pattern) = patterns.pop() {
                                match pattern {
                                    Pattern::Binding(name) if name != "_" => {
                                        names.push(name.as_str())
                                    }
                                    Pattern::Variant(_, values) => patterns.extend(values),
                                    _ => {}
                                }
                            }
                            work.push(CaptureWork::Block(&arm.body, names));
                        }
                        work.push(CaptureWork::Expr(value));
                    }
                    Break | Continue => {}
                }
            }
        }
    }
    free
}

enum Signal {
    Error(Diagnostic),
    Throw(Value, Span),
    Return(Value),
    Break(Span),
    Continue(Span),
}
type Eval<T> = Result<T, Signal>;
impl From<Diagnostic> for Signal {
    fn from(value: Diagnostic) -> Self {
        Self::Error(value)
    }
}
struct Frame {
    name: String,
    span: Span,
    return_type: Rc<Type>,
    types: BTreeMap<String, Type>,
}
/// Borrowed view of a callable body for invocation without rebuilding an AST
/// Function or cloning a closure body on every call.
#[derive(Clone, Copy)]
struct CallableRef<'a> {
    name: &'a str,
    params: &'a [Parameter],
    return_type: &'a Type,
    generics: &'a [GenericParam],
    body: &'a [Stmt],
    span: Span,
}
/// Top-level functions borrow the checked program instead of cloning its AST.
/// Methods need an owned copy only when owner and method generics are combined.
#[derive(Clone)]
enum FunctionEntry<'a> {
    Borrowed(&'a Function),
    Owned(Rc<Function>),
}
impl Deref for FunctionEntry<'_> {
    type Target = Function;
    fn deref(&self) -> &Function {
        match self {
            Self::Borrowed(function) => function,
            Self::Owned(function) => function,
        }
    }
}
/// Program definitions are borrowed; canonical standard records are owned once per runtime.
enum Definition<'a, T> {
    Borrowed(&'a T),
    Owned(Rc<T>),
}
impl<'a, T> Deref for Definition<'a, T> {
    type Target = T;
    fn deref(&self) -> &T {
        match self {
            Self::Borrowed(definition) => definition,
            Self::Owned(definition) => definition,
        }
    }
}
impl<'a, T> Clone for Definition<'a, T> {
    fn clone(&self) -> Self {
        match self {
            Self::Borrowed(definition) => Self::Borrowed(*definition),
            Self::Owned(definition) => Self::Owned(Rc::clone(definition)),
        }
    }
}
struct Runtime<'a> {
    functions: BTreeMap<String, FunctionEntry<'a>>,
    structs: BTreeMap<String, Definition<'a, StructDef>>,
    enums: BTreeMap<String, &'a EnumDef>,
    error_types: BTreeSet<String>,
    interfaces: BTreeMap<String, &'a InterfaceDef>,
    interface_implementations: Vec<(Type, Type)>,
    method_owner_generics: BTreeMap<String, usize>,
    aliases: BTreeMap<String, String>,
    resources: &'a BTreeMap<String, Vec<u8>>,
    options: &'a ExecutionOptions,
    output: crate::output::OutputState,
    steps: u64,
    frames: Vec<Frame>,
    task_groups: Vec<Rc<RefCell<RefTaskGroup>>>,
    expression_depth: usize,
    block_depth: usize,
    type_depth: std::cell::Cell<usize>,
}
#[derive(Clone)]
struct CallArg {
    value: Value,
    place: Option<Place>,
    mutable: bool,
}
impl<'a> Runtime<'a> {
    fn new(
        program: &'a Program,
        resources: &'a BTreeMap<String, Vec<u8>>,
        options: &'a ExecutionOptions,
    ) -> Result<Self, Diagnostic> {
        let mut r = Self {
            functions: BTreeMap::new(),
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            error_types: BTreeSet::new(),
            interfaces: BTreeMap::new(),
            interface_implementations: vec![],
            method_owner_generics: BTreeMap::new(),
            aliases: BTreeMap::new(),
            resources,
            options,
            output: crate::output::OutputState::new(),
            steps: 0,
            frames: vec![],
            task_groups: vec![],
            expression_depth: 0,
            block_depth: 0,
            type_depth: std::cell::Cell::new(0),
        };
        for record in crate::stdlib::RECORDS {
            let definition = Rc::new(record.definition(Span::default()));
            r.structs
                .insert(definition.name.clone(), Definition::Owned(definition));
        }
        for item in &program.items {
            match item {
                Item::Function(f) => {
                    let (name, span) = (f.name.clone(), f.span);
                    if r.functions
                        .insert(name.clone(), FunctionEntry::Borrowed(f))
                        .is_some()
                    {
                        return Err(Diagnostic::new(
                            format!("duplicate function `{name}`"),
                            span,
                        ));
                    }
                }
                Item::Struct(s) => {
                    if let Some(existing) = r.structs.get(&s.name) {
                        // A checked program already contains the canonical
                        // standard record declarations. Accept the linked copy
                        // only when its schema is identical; never let a
                        // source declaration silently replace a builtin schema.
                        let canonical = crate::stdlib::RECORDS.iter().any(|record| {
                            record.name == s.name
                                && existing.public == s.public
                                && existing.generics == s.generics
                                && existing.fields.len() == s.fields.len()
                                && existing.fields.iter().zip(&s.fields).all(|(a, b)| {
                                    a.name == b.name && a.public == b.public && a.ty == b.ty
                                })
                        });
                        if !canonical {
                            return Err(Diagnostic::new(
                                format!("duplicate struct `{}`", s.name),
                                s.span,
                            ));
                        }
                    } else {
                        r.structs.insert(s.name.clone(), Definition::Borrowed(s));
                    }
                }
                Item::Enum(e) => {
                    if r.enums.insert(e.name.clone(), e).is_some() {
                        return Err(Diagnostic::new(
                            format!("duplicate enum `{}`", e.name),
                            e.span,
                        ));
                    }
                }
                Item::Impl(i) => {
                    let Type::Named(target, _) = &i.target else {
                        return Err(Diagnostic::new(
                            "impl target not implemented: expected a named type",
                            i.span,
                        ));
                    };
                    if matches!(&i.interface, Some(Type::Named(n, _)) if n == "Error" || n == "std::Error")
                    {
                        r.error_types.insert(target.clone());
                    }
                    if let Some(interface) = &i.interface {
                        r.interface_implementations
                            .push((i.target.clone(), interface.clone()));
                    }
                    for f in &i.methods {
                        let mut f = f.clone();
                        let mut generics = i.generics.clone();
                        generics.extend(f.generics.clone());
                        f.generics = generics;
                        if let Some(receiver) = f.params.first_mut()
                            && receiver.name == "this"
                        {
                            receiver.ty = i.target.clone();
                        }
                        let key = format!("{target}::{}", f.name);
                        r.method_owner_generics
                            .insert(key.clone(), i.generics.len());
                        f.name = key.clone();
                        let span = f.span;
                        if r.functions.contains_key(&key) {
                            return Err(Diagnostic::new(format!("duplicate method `{key}`"), span));
                        }
                        r.functions.insert(key, FunctionEntry::Owned(Rc::new(f)));
                    }
                }
                Item::Use(u) => {
                    if let Some(last) = u.path.last() {
                        let alias = u.alias.as_ref().unwrap_or(last).clone();
                        if r.aliases.insert(alias.clone(), u.path.join("::")).is_some() {
                            return Err(Diagnostic::new(
                                format!("duplicate import alias `{alias}`"),
                                u.span,
                            ));
                        }
                    } else {
                        return Err(Diagnostic::new("empty import path", u.span));
                    }
                }
                Item::Interface(i) => {
                    if r.interfaces.insert(i.name.clone(), i).is_some() {
                        return Err(Diagnostic::new(
                            format!("duplicate interface `{}`", i.name),
                            i.span,
                        ));
                    }
                }
            }
        }
        Ok(r)
    }
    fn error(&self, message: impl Into<String>, span: Span) -> Signal {
        let mut message = message.into();
        if !self.frames.is_empty() {
            message.push_str("\ncall stack:");
            for f in self.frames.iter().rev() {
                message.push_str(&format!(
                    "\n  at {} ({}..{})",
                    f.name, f.span.start, f.span.end
                ));
            }
        }
        Signal::Error(Diagnostic::new(message, span))
    }
    fn unhandled(&mut self, s: Signal, span: Span) -> Diagnostic {
        match s {
            Signal::Error(d) => d,
            Signal::Throw(value, at) => match self.thrown_message(&value, at) {
                Ok(message) => Diagnostic::new(format!("uncaught Error: {message}"), at),
                Err(Signal::Error(diagnostic)) => diagnostic,
                Err(_) => Diagnostic::new(
                    "Error.message() failed while reporting an uncaught Error",
                    at,
                ),
            },
            Signal::Return(_) => Diagnostic::new("return outside a function", span),
            Signal::Break(s) => Diagnostic::new("break outside a loop", s),
            Signal::Continue(s) => Diagnostic::new("continue outside a loop", s),
        }
    }
    fn nesting_units(&self) -> usize {
        self.frames.len() + self.block_depth + self.expression_depth
    }
    fn tick(&mut self, span: Span) -> Eval<()> {
        if self.steps >= self.options.instruction_limit {
            return Err(self.error(
                format!(
                    "instruction limit ({}) exceeded",
                    self.options.instruction_limit
                ),
                span,
            ));
        }
        self.steps += 1;
        Ok(())
    }
    fn canonical(&self, path: &[String]) -> String {
        let Some(first) = path.first() else {
            let name = path.join("::");
            return crate::stdlib::record_contract(&name)
                .map(|record| record.name.to_owned())
                .unwrap_or(name);
        };
        if self.shadowed_type(first) || !self.aliases.contains_key(first) {
            let name = path.join("::");
            return crate::stdlib::record_contract(&name)
                .map(|record| record.name.to_owned())
                .unwrap_or(name);
        }
        let mut p = path.to_vec();
        let mut seen = BTreeSet::new();
        for _ in 0..32 {
            let Some(first) = p.first() else { break };
            if self.shadowed_type(first) {
                break;
            }
            let Some(alias) = self.aliases.get(first) else {
                break;
            };
            if !seen.insert(first.clone()) {
                break;
            };
            let mut next: Vec<String> = alias.split("::").map(str::to_owned).collect();
            next.extend_from_slice(&p[1..]);
            p = next;
        }
        let name = p.join("::");
        crate::stdlib::record_contract(&name)
            .map(|record| record.name.to_owned())
            .unwrap_or(name)
    }
    /// User declarations win over import aliases, including as a qualified root.
    fn shadowed_type(&self, name: &str) -> bool {
        self.structs.contains_key(name)
            || self.enums.contains_key(name)
            || self.interfaces.contains_key(name)
    }
    fn bind(
        &self,
        env: &Rc<Environment>,
        name: &str,
        value: Value,
        mutable: bool,
        ty: Option<Type>,
        span: Span,
    ) -> Eval<()> {
        if env.bindings.borrow().contains_key(name) {
            return Err(self.error(format!("duplicate local binding `{name}`"), span));
        }
        env.bindings.borrow_mut().insert(
            name.to_owned(),
            Binding {
                place: Place {
                    root: Rc::new(RefCell::new(value)),
                    projections: vec![],
                    binding_depth: 0,
                    writable: mutable,
                    ty: ty.map(Rc::new),
                },
                borrowed: false,
            },
        );
        Ok(())
    }
    fn read_place(&self, p: &Place, span: Span, copy: bool) -> Eval<Value> {
        if p.projections.is_empty() {
            let root = p.root.borrow();
            return Ok(read_value(&*root, copy));
        }
        let mut v = p.root.borrow().shallow();
        for projection in &p.projections {
            v = match projection {
                Projection::Field(n) => match &v {
                    Value::Struct { fields, .. } => fields
                        .get(&**n)
                        .map(Value::shallow)
                        .ok_or_else(|| self.error(format!("unknown field `{n}`"), span))?,
                    _ => return Err(self.error("field access requires a struct", span)),
                },
                Projection::Index(i) => self.index(&v, *i, span, false)?,
            };
        }
        Ok(if copy { v.clone() } else { v })
    }
    fn index(&self, v: &Value, i: usize, span: Span, copy: bool) -> Eval<Value> {
        match v {
            Value::Array(s) => s.borrow().get(i).map(|value| read_value(value, copy)),
            Value::Vec(v) => {
                let (s, len) = v.backing();
                if i < len {
                    s.borrow().get(i).map(|value| read_value(value, copy))
                } else {
                    None
                }
            }
            Value::Slice(s) => {
                if i < s.len {
                    s.storage
                        .borrow()
                        .get(s.start + i)
                        .map(|value| read_value(value, copy))
                } else {
                    None
                }
            }
            Value::String(s) => s.chars().nth(i).map(Value::Char),
            _ => return Err(self.error(format!("cannot index {}", v.type_name()), span)),
        }
        .ok_or_else(|| self.error(format!("index {i} out of bounds"), span))
    }
    fn resolve_place(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<Place> {
        if self.expression_depth >= 24 || self.nesting_units() >= 48 {
            return Err(self.error("place nesting limit exceeded", e.span));
        }
        self.expression_depth += 1;
        let result = self.resolve_place_inner(e, env);
        self.expression_depth -= 1;
        result
    }
    fn resolve_place_inner(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<Place> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => {
                env.with_binding(&p[0], |b| b.place.clone()).ok_or_else(|| {
                    self.error(
                        format!("`{}` is not a local storage location", p[0]),
                        e.span,
                    )
                })
            }
            ExprKind::Field { base, name } => {
                let mut p = self.resolve_place(base, env)?;
                p.ty = self
                    .field_type(&self.read_place(&p, e.span, false)?, name, p.ty.as_deref())
                    .map(Rc::new);
                p.projections
                    .push(Projection::Field(Rc::from(name.as_str())));
                self.read_place(&p, e.span, false)?;
                Ok(p)
            }
            ExprKind::Index { base, index } => {
                let mut p = self.resolve_place(base, env)?;
                let v = self.eval(index, env)?;
                let i = self.integer_index(&v, index.span)?;
                p.ty = self
                    .element_type(p.ty.as_deref(), &self.read_place(&p, e.span, false)?)
                    .map(Rc::new);
                p.projections.push(Projection::Index(i));
                self.read_place(&p, e.span, false)?;
                Ok(p)
            }
            _ => Err(self.error(
                "assignment or ref argument requires a storage location, not a temporary",
                e.span,
            )),
        }
    }
    fn rooted_local(mut e: &Expr, env: &Rc<Environment>) -> bool {
        loop {
            match &e.kind {
                ExprKind::Path(p) => return p.len() == 1 && env.contains(&p[0]),
                ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => e = base,
                _ => return false,
            }
        }
    }
    fn receiver(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<(Value, Option<Place>)> {
        if self.expression_depth >= 24 || self.nesting_units() >= 48 {
            return Err(self.error("receiver nesting limit exceeded", e.span));
        }
        self.expression_depth += 1;
        let result = self.receiver_inner(e, env);
        self.expression_depth -= 1;
        result
    }
    fn receiver_inner(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<(Value, Option<Place>)> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 && env.contains(&p[0]) => {
                let place = self.resolve_place(e, env)?;
                let value = self.read_place(&place, e.span, false)?;
                Ok((value, Some(place)))
            }
            ExprKind::Index { base, index } => {
                let (value, place) = self.receiver(base, env)?;
                let idx = self.eval(index, env)?;
                if let Value::Range {
                    start,
                    end,
                    inclusive,
                } = idx
                {
                    return Ok((self.slice(value, start, end, inclusive, e.span)?, None));
                }
                let i = self.integer_index(&idx, index.span)?;
                let element_ty =
                    self.element_type(place.as_ref().and_then(|p| p.ty.as_deref()), &value);
                let value = self.index(&value, i, e.span, false)?;
                let place = place.map(|mut p| {
                    p.ty = element_ty.map(Rc::new);
                    p.projections.push(Projection::Index(i));
                    p
                });
                Ok((value, place))
            }
            ExprKind::Field { base, name } if Self::rooted_local(base, env) => {
                let (value, place) = self.receiver(base, env)?;
                let field_ty =
                    self.field_type(&value, name, place.as_ref().and_then(|p| p.ty.as_deref()));
                let Value::Struct { fields, .. } = value else {
                    return Err(self.error("field access requires a struct", e.span));
                };
                let value = fields
                    .get(name)
                    .map(Value::shallow)
                    .ok_or_else(|| self.error(format!("unknown field `{name}`"), e.span))?;
                let place = place.map(|mut p| {
                    p.ty = field_ty.map(Rc::new);
                    p.projections
                        .push(Projection::Field(Rc::from(name.as_str())));
                    p
                });
                Ok((value, place))
            }
            _ => Ok((self.eval(e, env)?, None)),
        }
    }
    fn writable(&self, p: &Place, span: Span) -> Eval<()> {
        if p.writable || p.projections.len() > p.binding_depth {
            Ok(())
        } else {
            Err(self.error("cannot reassign const binding; use var", span))
        }
    }
    fn field_type(&self, v: &Value, name: &str, declared: Option<&Type>) -> Option<Type> {
        let Value::Struct {
            name: struct_name,
            fields,
        } = v
        else {
            return None;
        };
        if let Some(def) = self.structs.get(struct_name) {
            if def.generics.is_empty() {
                if let Some(field) = def.fields.iter().find(|f| f.name == name) {
                    let empty = BTreeMap::new();
                    let types = self.frames.last().map(|f| &f.types).unwrap_or(&empty);
                    return Some(Self::substitute(&field.ty, types, 0));
                }
            } else {
                let mut types = self.current_types();
                for generic in &def.generics {
                    types.remove(&generic.name);
                }
                if let Some(Type::Named(n, args)) = declared.map(|t| self.resolve_type(t))
                    && &n == struct_name
                {
                    for (generic, ty) in def.generics.iter().zip(args) {
                        types.insert(generic.name.clone(), ty);
                    }
                }
                let names = def.generics.iter().map(|g| g.name.clone()).collect();
                for field in &def.fields {
                    if let Some(value) = fields.get(&field.name) {
                        Self::infer_types(&field.ty, &self.value_type(value), &names, &mut types);
                    }
                }
                for generic in &def.generics {
                    types.entry(generic.name.clone()).or_insert(Type::Infer);
                }
                if let Some(field) = def.fields.iter().find(|f| f.name == name) {
                    return Some(Self::substitute(&field.ty, &types, 0));
                }
            }
        }
        fields.get(name).map(|v| self.value_type(v))
    }
    fn value_type(&self, v: &Value) -> Type {
        self.value_type_at(v, 0)
    }
    fn value_type_at(&self, v: &Value, depth: usize) -> Type {
        if depth >= 16 {
            return Type::Infer;
        }
        match v {
            Value::Unit => Type::Unit,
            Value::Null => Type::Nullable(Box::new(Type::Infer)),
            Value::Array(s) => {
                let data = s.borrow();
                Type::Array(
                    Box::new(
                        data.first()
                            .map(|v| self.value_type_at(v, depth + 1))
                            .unwrap_or(Type::Infer),
                    ),
                    data.len(),
                )
            }
            Value::Vec(v) => {
                let (s, len) = v.backing();
                let ty = v.inner.borrow().element_type.clone().unwrap_or_else(|| {
                    if len > 0 {
                        s.borrow()
                            .first()
                            .map(|v| self.value_type_at(v, depth + 1))
                            .unwrap_or(Type::Infer)
                    } else {
                        Type::Infer
                    }
                });
                Type::Named("List".into(), vec![ty])
            }
            Value::Slice(v) => Type::Slice(Box::new(
                v.storage
                    .borrow()
                    .get(v.start)
                    .filter(|_| v.len > 0)
                    .map(|v| self.value_type_at(v, depth + 1))
                    .unwrap_or(Type::Infer),
            )),
            Value::Weak(weak) => Type::Named("Weak".into(), vec![weak.target_type().clone()]),
            Value::Task(task) => {
                let state = task.0.borrow();
                Type::Named(
                    "Task".into(),
                    vec![state.result_type.clone().unwrap_or(Type::Infer)],
                )
            }
            Value::Function(name) => {
                if let Some(function) = self.functions.get(name) {
                    let unknown = function
                        .generics
                        .iter()
                        .map(|g| (g.name.clone(), Type::Infer))
                        .collect();
                    Type::Function(
                        FunctionType::from_function(function)
                            .map_types(|t| Self::substitute(t, &unknown, 0)),
                    )
                } else {
                    Type::Infer
                }
            }
            Value::FunctionInstance(instance) => {
                let unknown = self
                    .functions
                    .get(&instance.name)
                    .map(|function| {
                        function
                            .generics
                            .iter()
                            .filter(|g| !instance.types.contains_key(&g.name))
                            .map(|g| (g.name.clone(), Type::Infer))
                            .collect()
                    })
                    .unwrap_or_default();
                Type::Function(
                    instance
                        .signature
                        .map_types(|t| Self::substitute(t, &unknown, 0)),
                )
            }
            Value::Closure(closure) => Type::Function(
                FunctionType::from_parts(
                    &closure.params,
                    closure.return_type.clone(),
                    closure.throws,
                )
                .map_types(|t| Self::substitute(t, &closure.types, 0)),
            ),
            Value::Struct { name, fields } => {
                let mut types = BTreeMap::new();
                if let Some(def) = self.structs.get(name) {
                    if !def.generics.is_empty() {
                        let names = def.generics.iter().map(|g| g.name.clone()).collect();
                        for field in &def.fields {
                            if let Some(value) = fields.get(&field.name) {
                                Self::infer_types(
                                    &field.ty,
                                    &self.value_type_at(value, depth + 1),
                                    &names,
                                    &mut types,
                                );
                            }
                        }
                    }
                    Type::Named(
                        name.clone(),
                        def.generics
                            .iter()
                            .map(|g| types.get(&g.name).cloned().unwrap_or(Type::Infer))
                            .collect(),
                    )
                } else {
                    Type::named(name)
                }
            }
            _ => Type::named(v.type_name()),
        }
    }
    fn normalize_type(ty: &Type) -> Type {
        match ty {
            Type::Named(n, args) => Type::Named(
                match n.as_str() {
                    "int" => "int64".into(),
                    "float" => "float64".into(),
                    _ => n.clone(),
                },
                args.iter().map(Self::normalize_type).collect(),
            ),
            Type::Nullable(t) => Type::Nullable(Box::new(Self::normalize_type(t))),
            Type::Slice(t) => Type::Slice(Box::new(Self::normalize_type(t))),
            Type::Array(t, n) => Type::Array(Box::new(Self::normalize_type(t)), *n),
            Type::Function(f) => Type::Function(f.map_types(Self::normalize_type)),
            _ => ty.clone(),
        }
    }
    fn current_types(&self) -> BTreeMap<String, Type> {
        self.frames
            .last()
            .map(|f| f.types.clone())
            .unwrap_or_default()
    }
    fn substitute(ty: &Type, types: &BTreeMap<String, Type>, depth: usize) -> Type {
        if depth >= 32 {
            return Type::Infer;
        }
        match ty {
            Type::Named(n, args) if args.is_empty() && types.contains_key(n) => {
                let replacement = &types[n];
                if replacement == ty {
                    ty.clone()
                } else {
                    Self::substitute(replacement, types, depth + 1)
                }
            }
            Type::Named(n, args) => Type::Named(
                n.clone(),
                args.iter()
                    .map(|t| Self::substitute(t, types, depth + 1))
                    .collect(),
            ),
            Type::Nullable(t) => Type::Nullable(Box::new(Self::substitute(t, types, depth + 1))),
            Type::Slice(t) => Type::Slice(Box::new(Self::substitute(t, types, depth + 1))),
            Type::Array(t, n) => Type::Array(Box::new(Self::substitute(t, types, depth + 1)), *n),
            Type::Function(f) => {
                Type::Function(f.map_types(|t| Self::substitute(t, types, depth + 1)))
            }
            _ => ty.clone(),
        }
    }
    fn resolve_type(&self, ty: &Type) -> Type {
        let empty = BTreeMap::new();
        let types = self.frames.last().map(|f| &f.types).unwrap_or(&empty);
        self.resolve_record_type(&Self::substitute(ty, types, 0))
    }
    fn resolve_record_type(&self, ty: &Type) -> Type {
        match ty {
            Type::Named(name, args) => {
                let name = if !name.contains("::") && !self.aliases.contains_key(name.as_str()) {
                    crate::stdlib::record_contract(name)
                        .and_then(|record| crate::stdlib::record_contract(record.name))
                        .map(|record| record.name.to_owned())
                        .unwrap_or_else(|| name.clone())
                } else {
                    let canonical =
                        self.canonical(&name.split("::").map(str::to_owned).collect::<Vec<_>>());
                    crate::stdlib::record_contract(&canonical)
                        .map(|record| record.name.to_owned())
                        .unwrap_or_else(|| name.clone())
                };
                Type::Named(
                    name,
                    args.iter().map(|ty| self.resolve_record_type(ty)).collect(),
                )
            }
            Type::Nullable(inner) => Type::Nullable(Box::new(self.resolve_record_type(inner))),
            Type::Slice(inner) => Type::Slice(Box::new(self.resolve_record_type(inner))),
            Type::Array(inner, len) => Type::Array(Box::new(self.resolve_record_type(inner)), *len),
            Type::Function(function) => {
                Type::Function(function.map_types(|ty| self.resolve_record_type(ty)))
            }
            _ => ty.clone(),
        }
    }
    fn infer_types(
        formal: &Type,
        actual: &Type,
        names: &BTreeSet<String>,
        types: &mut BTreeMap<String, Type>,
    ) {
        match (formal, actual) {
            (Type::Named(n, args), actual) if args.is_empty() && names.contains(n) => {
                if !matches!(actual, Type::Infer)
                    && !matches!(actual, Type::Nullable(t) if matches!(**t, Type::Infer))
                {
                    types.entry(n.clone()).or_insert_with(|| actual.clone());
                }
            }
            (Type::Named(a, args), Type::Named(b, values)) if a == b => {
                for (arg, value) in args.iter().zip(values) {
                    Self::infer_types(arg, value, names, types);
                }
            }
            (Type::Function(a), Type::Function(b)) if a.params.len() == b.params.len() => {
                for (a, b) in a.params.iter().zip(&b.params) {
                    Self::infer_types(&a.ty, &b.ty, names, types);
                }
                Self::infer_types(&a.return_type, &b.return_type, names, types);
            }
            (Type::Nullable(a), Type::Nullable(b))
            | (Type::Slice(a), Type::Slice(b))
            | (Type::Array(a, _), Type::Array(b, _)) => Self::infer_types(a, b, names, types),
            (Type::Nullable(a), actual) => Self::infer_types(a, actual, names, types),
            (Type::Slice(a), Type::Array(b, _)) => Self::infer_types(a, b, names, types),
            (Type::Slice(a), Type::Named(n, args)) if n == "List" && args.len() == 1 => {
                Self::infer_types(a, &args[0], names, types)
            }
            _ => {}
        }
    }
    fn infer_interface_arguments(
        &self,
        formal: &Type,
        actual: &Type,
        names: &BTreeSet<String>,
        types: &mut BTreeMap<String, Type>,
        span: Span,
    ) -> Eval<()> {
        let Type::Named(interface_name, _) = formal else {
            return Ok(());
        };
        if !self.interfaces.contains_key(interface_name) {
            return Ok(());
        }
        let mut candidates = Vec::new();
        for (target, implemented) in &self.interface_implementations {
            let Type::Named(target_name, _) = target else {
                continue;
            };
            let Some(def) = self.structs.get(target_name) else {
                continue;
            };
            let target_names = def.generics.iter().map(|g| g.name.clone()).collect();
            let mut target_types = BTreeMap::new();
            Self::infer_types(target, actual, &target_names, &mut target_types);
            if !Self::same_storage_type(&Self::substitute(target, &target_types, 0), actual) {
                continue;
            }
            let instance = Self::substitute(implemented, &target_types, 0);
            let mut inferred = types.clone();
            Self::infer_types(formal, &instance, names, &mut inferred);
            if Self::same_storage_type(&Self::substitute(formal, &inferred, 0), &instance) {
                candidates.push(inferred);
            }
        }
        if candidates.len() > 1 {
            return Err(self.error("ambiguous generic interface inference", span));
        }
        if let Some(inferred) = candidates.pop() {
            *types = inferred;
        }
        Ok(())
    }
    fn capture_environment(
        &self,
        env: &Rc<Environment>,
        names: &BTreeSet<&str>,
        span: Span,
    ) -> Eval<Rc<Environment>> {
        let captured = Environment::new(None);
        for &name in names {
            // Globals/functions/imports are resolved by Runtime, not captured.
            let Some(binding) = env.lookup(name) else {
                continue;
            };
            if binding.borrowed {
                return Err(self.error(
                    "closures capturing ref parameter views are not implemented (views must not escape)",
                    span,
                ));
            }
            let binding = if binding.place.writable {
                binding
            } else {
                Binding {
                    place: Place {
                        root: Rc::new(RefCell::new(self.read_place(&binding.place, span, true)?)),
                        projections: vec![],
                        binding_depth: 0,
                        writable: false,
                        ty: binding.place.ty,
                    },
                    borrowed: false,
                }
            };
            captured
                .bindings
                .borrow_mut()
                .insert(name.to_owned(), binding);
        }
        Ok(captured)
    }
    fn field_value(&self, value: Value, name: &str, span: Span) -> Eval<Value> {
        match value {
            Value::Struct { mut fields, .. } => fields
                .remove(name)
                .ok_or_else(|| self.error(format!("unknown field `{name}`"), span)),
            Value::Null => Err(self.error("field access on null", span)),
            _ => Err(self.error("field access requires a struct", span)),
        }
    }
    fn thrown_message(&mut self, value: &Value, span: Span) -> Eval<String> {
        if let Value::Struct { fields, name } = value {
            if name == "Error"
                && let Some(Value::String(message)) = fields.get("message")
            {
                return Ok(message.clone());
            }
            if let Some(f) = self.functions.get(&format!("{name}::message")).cloned() {
                let args = vec![CallArg {
                    value: value.clone(),
                    place: None,
                    mutable: true,
                }];
                return match self.invoke(&f, args, None, span)? {
                    Value::String(message) => Ok(message),
                    _ => Err(self.error("Error.message() must return string", span)),
                };
            }
        }
        Err(self.error("Error implementation has no message() method", span))
    }
    fn element_type(&self, ty: Option<&Type>, v: &Value) -> Option<Type> {
        match ty {
            Some(Type::Array(t, _) | Type::Slice(t)) => Some(*t.clone()),
            Some(Type::Named(n, args)) if n == "List" => args.first().cloned(),
            _ => match self.value_type(v) {
                Type::Array(t, _) => Some(*t),
                Type::Named(n, args) if n == "List" => args.first().cloned(),
                _ => None,
            },
        }
    }
    fn preserve_numeric(&self, v: Value, old: &Value) -> Value {
        match old {
            Value::Integer { bits, unsigned, .. } => {
                if let Some((raw, _, _)) = integer(&v) {
                    integer_value(raw, *bits, *unsigned)
                } else {
                    v
                }
            }
            Value::Float32(_) => floating(&v)
                .map(|(f, _)| Value::Float32(f as f32))
                .unwrap_or(v),
            _ => v,
        }
    }
    fn write_place(&self, p: &Place, v: Value, span: Span) -> Eval<()> {
        self.writable(p, span)?;
        let v = if let Some(ty) = p.ty.as_deref() {
            self.coerce(v, ty, span)?
        } else {
            v
        };
        if p.projections.is_empty() {
            if matches!(&*p.root.borrow(), Value::Vec(_) | Value::Array(_))
                && matches!(v, Value::Slice(_))
            {
                return Err(self.error("cannot replace an Array/List binding with a View", span));
            }
            let v = self.preserve_numeric(v, &p.root.borrow());
            *p.root.borrow_mut() = v;
            return Ok(());
        }
        // Never hold a mutable cell borrow while traversing shared containers:
        // a vector may contain aliases to itself.
        let mut root = p.root.borrow().shallow();
        self.write_nested(&mut root, &p.projections, v, span)?;
        *p.root.borrow_mut() = root;
        Ok(())
    }
    fn write_nested(
        &self,
        target: &mut Value,
        path: &[Projection],
        value: Value,
        span: Span,
    ) -> Eval<()> {
        let Some((head, tail)) = path.split_first() else {
            *target = self.preserve_numeric(value, target);
            return Ok(());
        };
        match head {
            Projection::Field(name) => {
                let Value::Struct { fields, .. } = target else {
                    return Err(self.error("field assignment requires a struct", span));
                };
                let field = fields
                    .get_mut(&**name)
                    .ok_or_else(|| self.error(format!("unknown field `{name}`"), span))?;
                self.write_nested(field, tail, value, span)
            }
            Projection::Index(i) => {
                let (storage, i) = match target {
                    Value::Array(s) => (s.clone(), *i),
                    Value::Vec(v) => {
                        let (s, len) = v.backing();
                        if *i >= len {
                            return Err(self.error(format!("index {i} out of bounds"), span));
                        }
                        (s, *i)
                    }
                    Value::Slice(s) if *i < s.len => (s.storage.clone(), s.start + *i),
                    Value::Slice(_) => {
                        return Err(self.error(format!("index {i} out of bounds"), span));
                    }
                    _ => {
                        return Err(
                            self.error("index assignment requires an Array, List, or slice", span)
                        );
                    }
                };
                let mut child = storage
                    .borrow()
                    .get(i)
                    .map(Value::shallow)
                    .ok_or_else(|| self.error(format!("index {i} out of bounds"), span))?;
                self.write_nested(&mut child, tail, value, span)?;
                let mut data = storage.borrow_mut();
                let slot = data
                    .get_mut(i)
                    .ok_or_else(|| self.error(format!("index {i} out of bounds"), span))?;
                *slot = child;
                Ok(())
            }
        }
    }
    fn integer_index(&self, v: &Value, span: Span) -> Eval<usize> {
        match integer(v) {
            Some((i, _, unsigned)) => {
                let index = if unsigned {
                    usize::try_from(i as u64)
                } else {
                    usize::try_from(i)
                };
                index.map_err(|_| self.error("index must be a nonnegative integer", span))
            }
            None => Err(self.error("index must be an integer", span)),
        }
    }
    // Read types only: supplying RHS literal context must not execute or reorder it.
    fn error_property_type(&self, base: &Expr, env: &Rc<Environment>) -> bool {
        let Some(mut ty) = self.operand_hint(base, env) else {
            return false;
        };
        while let Type::Nullable(inner) = ty {
            ty = *inner;
        }
        matches!(ty, Type::Named(n, args) if n == "Error" && args.is_empty())
    }
    fn operand_hint(&self, e: &Expr, env: &Rc<Environment>) -> Option<Type> {
        match &e.kind {
            ExprKind::Int(_) => Some(Type::named("int64")),
            ExprKind::Float(_) => Some(Type::named("float64")),
            ExprKind::Path(path) if path.len() == 1 => env.with_binding(&path[0], |binding| {
                binding
                    .place
                    .ty
                    .as_deref()
                    .map(|ty| self.resolve_type(ty))
                    .filter(|ty| self.concrete_type(ty))
                    .or_else(|| Some(self.value_type(&binding.place.root.borrow())))
            })?,
            ExprKind::Cast { ty, .. } => Some(self.resolve_type(ty)),
            ExprKind::Unary { expr, .. } => self.operand_hint(expr, env),
            ExprKind::Binary { left, right, .. } => {
                if crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right, env)
                } else {
                    self.operand_hint(left, env)
                }
            }
            ExprKind::Index { base, .. } => match self.operand_hint(base, env)? {
                Type::Array(t, _) | Type::Slice(t) => Some(*t),
                Type::Named(n, args) if n == "List" => args.into_iter().next(),
                _ => None,
            },
            ExprKind::SafeField { base, name } => {
                let mut receiver = self.operand_hint(base, env)?;
                while let Type::Nullable(inner) = receiver {
                    receiver = *inner;
                }
                let Type::Named(n, args) = receiver else {
                    return None;
                };
                let definition = self.structs.get(&n)?;
                let types = definition
                    .generics
                    .iter()
                    .zip(args)
                    .map(|(g, t)| (g.name.clone(), t))
                    .collect();
                let field = definition.fields.iter().find(|f| f.name == *name)?;
                let ty = Self::substitute(&field.ty, &types, 0);
                Some(if matches!(ty, Type::Nullable(_)) {
                    ty
                } else {
                    Type::Nullable(Box::new(ty))
                })
            }
            ExprKind::Field { base, name } => {
                let Type::Named(n, args) = self.operand_hint(base, env)? else {
                    return None;
                };
                let definition = self.structs.get(&n)?;
                let types = definition
                    .generics
                    .iter()
                    .zip(args)
                    .map(|(g, ty)| (g.name.clone(), ty))
                    .collect();
                let field = definition.fields.iter().find(|f| f.name == *name)?;
                Some(Self::substitute(&field.ty, &types, 0))
            }
            ExprKind::Call {
                callee,
                type_args,
                args,
            } => {
                if let ExprKind::Field { base, name } = &callee.kind {
                    let receiver = self.operand_hint(base, env)?;
                    if let Type::Named(n, args) = receiver {
                        if n == "Weak" && name == "get" && args.len() == 1 {
                            return Some(Type::Nullable(Box::new(args[0].clone())));
                        }
                    }
                    return None;
                }
                let ExprKind::Path(path) = &callee.kind else {
                    return None;
                };
                if path.len() == 1 && env.contains(&path[0]) {
                    let Type::Function(f) = self.operand_hint(callee, env)? else {
                        return None;
                    };
                    return Some(*f.return_type);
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
                    )
                {
                    return Some(Type::named(&path[0]));
                }
                let function = self.functions.get(&self.canonical(path))?;
                let names = function.generics.iter().map(|g| g.name.clone()).collect();
                let mut types = function
                    .generics
                    .iter()
                    .zip(type_args)
                    .map(|(g, ty)| (g.name.clone(), self.resolve_type(ty)))
                    .collect();
                for (param, arg) in function.params.iter().zip(args) {
                    if let Some(actual) = self.operand_hint(&arg.value, env) {
                        Self::infer_types(&param.ty, &actual, &names, &mut types);
                    }
                }
                Some(Self::substitute(&function.return_type, &types, 0))
            }
            _ => None,
        }
    }
    fn eval_expected(&mut self, e: &Expr, ty: Option<&Type>, env: &Rc<Environment>) -> Eval<Value> {
        let resolved = ty.map(|t| self.resolve_type(t));
        if matches!(resolved.as_ref(), Some(Type::Slice(_))) {
            let (value, _) = self.receiver(e, env)?;
            Ok(value)
        } else {
            let value = self.eval_context_resolved(e, resolved.as_ref(), env)?;
            if let Some(ty) = resolved.as_ref() {
                let inner = if let Type::Nullable(inner) = ty {
                    &**inner
                } else {
                    ty
                };
                if matches!(inner, Type::Function(_))
                    && self.concrete_type(inner)
                    && !matches!(value, Value::Null)
                {
                    return self.coerce_resolved(value, ty, e.span);
                }
            }
            Ok(value)
        }
    }
    fn eval(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<Value> {
        self.eval_context(e, None, env)
    }
    fn eval_context(&mut self, e: &Expr, ty: Option<&Type>, env: &Rc<Environment>) -> Eval<Value> {
        let resolved = ty.map(|t| self.resolve_type(t));
        self.eval_context_resolved(e, resolved.as_ref(), env)
    }
    fn eval_context_resolved(
        &mut self,
        e: &Expr,
        ty: Option<&Type>,
        env: &Rc<Environment>,
    ) -> Eval<Value> {
        self.tick(e.span)?;
        if self.expression_depth >= 24 || self.nesting_units() >= 48 {
            return Err(self.error("expression nesting limit exceeded", e.span));
        }
        self.expression_depth += 1;
        let result = self.eval_inner(e, env, ty);
        self.expression_depth -= 1;
        result
    }
    fn eval_inner(
        &mut self,
        e: &Expr,
        env: &Rc<Environment>,
        expected: Option<&Type>,
    ) -> Eval<Value> {
        use ExprKind::*;
        let mut concrete = expected;
        while let Some(Type::Nullable(inner)) = concrete {
            concrete = Some(inner);
        }
        let numeric = concrete.filter(|t| {
            matches!(t, Type::Named(n, args) if args.is_empty()
            && matches!(n.as_str(), "int" | "int8" | "int16" | "int32" | "int64"
                | "uint8" | "uint16" | "uint32" | "uint64" | "float" | "float32" | "float64"))
        });
        match &e.kind {
            Int(v) => {
                let value = Value::Int(*v);
                if let Some(t @ Type::Named(n, _)) = numeric
                    && (n.starts_with("int") || n.starts_with("uint"))
                {
                    self.cast(value, t, e.span)
                } else {
                    Ok(value)
                }
            }
            UInt(v) => Ok(integer_value(*v as i64, 64, true)),
            Float(v) => {
                let value = Value::Float(*v);
                if let Some(t @ Type::Named(n, _)) = numeric
                    && n.starts_with("float")
                {
                    self.cast(value, t, e.span)
                } else {
                    Ok(value)
                }
            }
            Bool(v) => Ok(Value::Bool(*v)),
            String(v) => Ok(Value::String(v.clone())),
            Char(v) => Ok(Value::Char(*v)),
            Unit => Ok(Value::Unit),
            Null => Ok(Value::Null),
            Path(path) => self.path(path, env, e.span),
            Array(es) | Vec(es) => {
                let mut values = std::vec::Vec::with_capacity(es.len());
                let element = match concrete {
                    Some(Type::Array(t, _) | Type::Slice(t)) => Some(&**t),
                    Some(Type::Named(n, args)) if n == "List" => args.first(),
                    _ => None,
                };
                for x in es {
                    values.push(self.eval_expected(x, element, env)?);
                }
                Ok(if matches!(&e.kind, Array(_)) {
                    Value::Array(Rc::new(RefCell::new(values)))
                } else {
                    let element_type = values
                        .iter()
                        .find(|v| !matches!(v, Value::Null))
                        .map(|v| self.value_type(v))
                        .map(|ty| {
                            if values.iter().any(|v| matches!(v, Value::Null)) {
                                Type::Nullable(Box::new(ty))
                            } else {
                                ty
                            }
                        });
                    let vector = VectorValue::new(values);
                    vector.inner.borrow_mut().element_type = element_type;
                    Value::Vec(vector)
                })
            }
            Struct { name, fields } => {
                let name = self.canonical(name);
                if name == "Error" || name == "std::Error" {
                    if fields.len() != 1 || fields[0].0 != "message" {
                        return Err(self.error("Error requires the message field", e.span));
                    }
                    let message = self.eval(&fields[0].1, env)?;
                    let message = self.coerce(message, &Type::named("string"), e.span)?;
                    return Ok(Value::Struct {
                        name: "Error".into(),
                        fields: BTreeMap::from([("message".into(), message)]),
                    });
                }
                let def = self
                    .structs
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| self.error(format!("unknown struct `{name}`"), e.span))?;
                let mut result = BTreeMap::new();
                let mut types = self.current_types();
                let generic = !def.generics.is_empty();
                if generic {
                    for generic in &def.generics {
                        types.remove(&generic.name);
                    }
                    if let Some(Type::Named(context, args)) = concrete
                        && context == &name
                    {
                        types.extend(
                            def.generics
                                .iter()
                                .zip(args)
                                // An unbound callee generic is not constructor
                                // evidence. Let concrete field values infer it.
                                .filter(|(_, ty)| self.concrete_type(ty))
                                .map(|(g, ty)| (g.name.clone(), ty.clone())),
                        );
                    }
                }
                let names: BTreeSet<std::string::String> = if generic {
                    def.generics.iter().map(|g| g.name.clone()).collect()
                } else {
                    BTreeSet::new()
                };
                for (key, expr) in fields {
                    let field = def.fields.iter().find(|f| f.name == *key).ok_or_else(|| {
                        self.error(format!("unknown field `{name}.{key}`"), expr.span)
                    })?;
                    if result.contains_key(key) {
                        return Err(self.error(format!("duplicate field `{key}`"), expr.span));
                    }
                    let hint = Self::substitute(&field.ty, &types, 0);
                    let value = self.eval_expected(expr, Some(&hint), env)?;
                    if generic {
                        Self::infer_types(&field.ty, &self.value_type(&value), &names, &mut types);
                    }
                    result.insert(key.clone(), value);
                }
                if generic {
                    for generic in &def.generics {
                        types.entry(generic.name.clone()).or_insert(Type::Infer);
                    }
                }
                for field in &def.fields {
                    let value = result.remove(&field.name).ok_or_else(|| {
                        self.error(format!("missing field `{name}.{}`", field.name), e.span)
                    })?;
                    result.insert(
                        field.name.clone(),
                        self.coerce(value, &Self::substitute(&field.ty, &types, 0), e.span)?,
                    );
                }
                Ok(Value::Struct {
                    name,
                    fields: result,
                })
            }
            Unary { op, expr } => {
                let v = self.eval_expected(expr, numeric, env)?;
                match (op, v) {
                    (UnaryOp::Neg, Value::Int(i)) => Ok(Value::Int(i.wrapping_neg())),
                    (
                        UnaryOp::Neg,
                        Value::Integer {
                            value,
                            bits,
                            unsigned,
                        },
                    ) => Ok(integer_value(value.wrapping_neg(), bits, unsigned)),
                    (UnaryOp::Neg, Value::Float(f)) => Ok(Value::Float(-f)),
                    (UnaryOp::Neg, Value::Float32(f)) => Ok(Value::Float32(-f)),
                    (UnaryOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                    (UnaryOp::Not, Value::Int(i)) => Ok(Value::Int(!i)),
                    (
                        UnaryOp::Not,
                        Value::Integer {
                            value,
                            bits,
                            unsigned,
                        },
                    ) => Ok(integer_value(!value, bits, unsigned)),
                    _ => Err(self.error("invalid operand for unary operator", e.span)),
                }
            }
            Binary { op, left, right } => {
                let hint = if numeric.is_none()
                    && !matches!(op, BinaryOp::And | BinaryOp::Or)
                    && crate::check::numeric_literal_expr(left)
                    && !crate::check::numeric_literal_expr(right)
                {
                    self.operand_hint(right, env)
                } else {
                    None
                };
                let l = self.eval_expected(left, hint.as_ref().or(numeric), env)?;
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    let Value::Bool(b) = l else {
                        return Err(
                            self.error("logical operators require bool operands", left.span)
                        );
                    };
                    if (*op == BinaryOp::And && !b) || (*op == BinaryOp::Or && b) {
                        return Ok(Value::Bool(b));
                    }
                    let r = self.eval(right, env)?;
                    let Value::Bool(b) = r else {
                        return Err(
                            self.error("logical operators require bool operands", right.span)
                        );
                    };
                    return Ok(Value::Bool(b));
                }
                let numeric_hint = crate::check::numeric_literal_expr(right)
                    && matches!(
                        &l,
                        Value::Int(_) | Value::Integer { .. } | Value::Float(_) | Value::Float32(_)
                    );
                // Contextualize only numeric literal syntax. Typed values must
                // not be silently converted, and null comparisons must not
                // coerce null into the concrete non-null receiver type.
                let equality_callable = matches!(op, BinaryOp::Eq | BinaryOp::Ne)
                    && !matches!(right.kind, ExprKind::Null)
                    && matches!(
                        &l,
                        Value::Function(_) | Value::FunctionInstance(_) | Value::Closure(_)
                    );
                let operand_type = (numeric_hint || equality_callable).then(|| self.value_type(&l));
                let function_hint = equality_callable
                    && operand_type
                        .as_ref()
                        .is_some_and(|ty| matches!(ty, Type::Function(_)));
                let hint = if numeric_hint || function_hint {
                    operand_type.as_ref()
                } else {
                    None
                };
                let r = self.eval_expected(right, hint, env)?;
                self.binary(*op, l, r, e.span)
            }
            Call {
                callee,
                type_args,
                args,
            } => self.call(callee, type_args, args, env, e.span),
            Field { base, name } => {
                let (value, place) = self.receiver(base, env)?;
                if let Value::Namespace(namespace) = &value {
                    return self.path(&[namespace.clone(), name.clone()], env, e.span);
                }
                if matches!(value, Value::Null) {
                    return Err(self.error("field access on null", e.span));
                }
                if name == "message" && self.error_property_type(base, env) {
                    return self.thrown_message(&value, e.span).map(Value::String);
                }
                if let Value::Struct { fields, .. } = &value {
                    if let Some(field) = fields.get(name) {
                        return Ok(field.clone());
                    }
                }
                let key = format!("{}::{name}", value.type_name());
                if let Some(function) = self.functions.get(&key) {
                    // Like anonymous captures, method values cannot extend ref parameter views.
                    if let Some(root) = Self::expression_root(base) {
                        if env.is_borrowed(root) {
                            return Err(self.error(
                                "ref parameter views must not escape into a method value",
                                e.span,
                            ));
                        }
                    }
                    let receiver_type = place
                        .as_ref()
                        .and_then(|p| p.ty.as_deref().cloned())
                        .unwrap_or_else(|| self.value_type(&value));
                    let names = function.generics.iter().map(|g| g.name.clone()).collect();
                    let mut types = BTreeMap::new();
                    if let Some(first) = function.params.first() {
                        Self::infer_types(&first.ty, &receiver_type, &names, &mut types);
                    }
                    types.insert("Self".into(), receiver_type);
                    let mut signature = FunctionType::from_function(function)
                        .map_types(|t| Self::substitute(t, &types, 0));
                    if function.params.first().is_some_and(|p| p.name == "this") {
                        signature.params.remove(0);
                    }
                    return Ok(Value::FunctionInstance(Rc::new(NamedFunctionValue {
                        name: key,
                        types,
                        signature,
                        receiver: Some(CallArg {
                            value,
                            place,
                            mutable: true,
                        }),
                    })));
                }
                Err(self.error(format!("unknown field or method `{name}`"), e.span))
            }
            Index { base, index } => {
                // A range creates a view of the actual backing rather than a value
                // copy. Element reads still copy array/struct values.
                let (v, _) = self.receiver(base, env)?;
                let index = self.eval(index, env)?;
                match index {
                    Value::Range {
                        start,
                        end,
                        inclusive,
                    } => self.slice(v, start, end, inclusive, e.span),
                    vindex => {
                        let i = self.integer_index(&vindex, e.span)?;
                        self.index(&v, i, e.span, true)
                    }
                }
            }
            Range {
                start,
                end,
                inclusive,
            } => {
                let start = self.range_bound(start, env, e.span)?;
                let end = self.range_bound(end, env, e.span)?;
                Ok(Value::Range {
                    start,
                    end,
                    inclusive: *inclusive,
                })
            }
            Try(expr) => self.eval(expr, env),
            SafeField { base, name } => {
                let value = self.eval(base, env)?;
                if matches!(value, Value::Null) {
                    return Ok(Value::Null);
                }
                if name == "message" && self.error_property_type(base, env) {
                    return self.thrown_message(&value, e.span).map(Value::String);
                }
                self.field_value(value, name, e.span)
            }
            Coalesce { left, right } => {
                let value = self.eval(left, env)?;
                if matches!(value, Value::Null) {
                    let declared = self.operand_hint(left, env);
                    let hint = match declared.as_ref() {
                        Some(Type::Nullable(inner)) => Some(&**inner),
                        _ => concrete,
                    };
                    self.eval_expected(right, hint, env)
                } else {
                    Ok(value)
                }
            }
            Cast { expr, ty } => {
                let v = self.eval_expected(expr, Some(ty), env)?;
                self.cast(v, ty, e.span)
            }
            Closure {
                params,
                return_type,
                throws,
                body,
            } => {
                let names = closure_free_variables(params, body);
                Ok(Value::Closure(Rc::new(ClosureValue {
                    params: params.clone(),
                    return_type: return_type.clone(),
                    throws: *throws,
                    types: self.current_types(),
                    body: Rc::from(body.as_slice()),
                    environment: self.capture_environment(env, &names, e.span)?,
                })))
            }
            Spawn(body) => {
                let names = closure_free_variables(&[], body);
                let environment = self.capture_environment(env, &names, e.span)?;
                let group = self
                    .task_groups
                    .last()
                    .cloned()
                    .ok_or_else(|| self.error("spawn requires an active task owner", e.span))?;
                let state = Rc::new(RefCell::new(TaskState {
                    outcome: None,
                    observed: false,
                    expired: false,
                    result_type: None,
                }));
                group.borrow_mut().tasks.push(Rc::clone(&state));
                let closure = Value::Closure(Rc::new(ClosureValue {
                    params: std::vec::Vec::new(),
                    return_type: Type::Infer,
                    throws: false,
                    types: self.current_types(),
                    body: Rc::from(body.as_slice()),
                    environment,
                }));
                // Deterministic eager schedule: the body runs to completion now
                // and its business Error/result is stored in the Task handle.
                match self.call_value(closure, std::vec::Vec::new(), e.span) {
                    Ok(result) => {
                        let result_type = self.value_type(&result);
                        {
                            let mut state = state.borrow_mut();
                            state.result_type = Some(result_type);
                            state.outcome = Some(Ok(result));
                        }
                        Ok(Value::Task(TaskValue(state)))
                    }
                    Err(Signal::Throw(value, span)) => {
                        state.borrow_mut().outcome = Some(Err((value, span)));
                        Ok(Value::Task(TaskValue(state)))
                    }
                    Err(signal) => Err(signal),
                }
            }
        }
    }
    fn range_bound(
        &mut self,
        e: &Option<Box<Expr>>,
        env: &Rc<Environment>,
        span: Span,
    ) -> Eval<Option<i64>> {
        match e {
            None => Ok(None),
            Some(e) => match self.eval(e, env)?.as_int() {
                Some(i) => Ok(Some(i)),
                None => Err(self.error("range bounds must be integers", span)),
            },
        }
    }
    fn slice(
        &self,
        v: Value,
        start: Option<i64>,
        end: Option<i64>,
        inclusive: bool,
        span: Span,
    ) -> Eval<Value> {
        let (storage, offset, len) = match v {
            Value::Array(s) => {
                let len = s.borrow().len();
                (s, 0, len)
            }
            Value::Vec(v) => {
                let (s, len) = v.backing();
                (s, 0, len)
            }
            Value::Slice(s) => (s.storage, s.start, s.len),
            Value::String(s) => {
                let chars: Vec<char> = s.chars().collect();
                let (start, end) = self.slice_bounds(start, end, inclusive, chars.len(), span)?;
                return Ok(Value::String(chars[start..end].iter().collect()));
            }
            _ => return Err(self.error("range indexing requires a collection or string", span)),
        };
        let (start, end) = self.slice_bounds(start, end, inclusive, len, span)?;
        Ok(Value::Slice(SliceValue {
            storage,
            start: offset + start,
            len: end - start,
        }))
    }
    fn slice_bounds(
        &self,
        start: Option<i64>,
        end: Option<i64>,
        inclusive: bool,
        len: usize,
        span: Span,
    ) -> Eval<(usize, usize)> {
        let start = match start {
            Some(i) => usize::try_from(i)
                .map_err(|_| self.error("slice start must be nonnegative", span))?,
            None => 0,
        };
        let end = match end {
            Some(i) => {
                let end = usize::try_from(i)
                    .map_err(|_| self.error("slice end must be nonnegative", span))?;
                if inclusive {
                    end.checked_add(1)
                        .ok_or_else(|| self.error("slice end overflow", span))?
                } else {
                    end
                }
            }
            None if inclusive => {
                return Err(self.error("inclusive slice requires an end bound", span));
            }
            None => len,
        };
        if start > end || end > len {
            return Err(self.error(
                format!("slice range {start}..{end} out of bounds for length {len}"),
                span,
            ));
        }
        Ok((start, end))
    }
    fn path(&self, path: &[String], env: &Rc<Environment>, span: Span) -> Eval<Value> {
        if path.len() == 1
            && let Some(value) =
                env.with_binding(&path[0], |b| self.read_place(&b.place, span, true))
        {
            return value;
        }
        let name = self.canonical(path);
        if self.functions.contains_key(&name) || Self::is_builtin(&name) {
            return Ok(Value::Function(name));
        }
        if let Some((en, variant, arity)) = self.variant_info(&name) {
            return if arity == 0 {
                Ok(Value::Variant {
                    enum_name: en,
                    name: variant,
                    values: vec![],
                })
            } else {
                Ok(Value::Function(name))
            };
        }
        if Self::is_namespace(&name)
            || self.structs.contains_key(&name)
            || self.enums.contains_key(&name)
        {
            return Ok(Value::Namespace(name));
        }
        Err(self.error(format!("unknown name `{name}`"), span))
    }
    fn is_namespace(n: &str) -> bool {
        crate::stdlib::is_namespace(n)
    }

    fn builtin_name(n: &str) -> &str {
        n.strip_prefix("std::").unwrap_or(n)
    }
    fn is_builtin(n: &str) -> bool {
        crate::stdlib::is_standard_callable(n)
            || matches!(
                Self::builtin_name(n),
                "len"
                    | "clone"
                    | "int"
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
    }
    fn variant_info(&self, path: &str) -> Option<(String, String, usize)> {
        let (en, n) = path.rsplit_once("::").unwrap_or(("", path));
        self.enums
            .get(en)
            .and_then(|e| e.variants.iter().find(|v| v.name == n))
            .map(|v| (en.into(), n.into(), v.payload.len()))
    }
    fn expression_root(e: &Expr) -> Option<&str> {
        match &e.kind {
            ExprKind::Path(p) if p.len() == 1 => Some(&p[0]),
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => {
                Self::expression_root(base)
            }
            _ => None,
        }
    }
    fn instantiated_params(&self, function: &Function, type_args: &[Type]) -> Vec<Parameter> {
        let owner_count = self
            .method_owner_generics
            .get(&function.name)
            .copied()
            .unwrap_or(0);
        // Static-form method calls (`Type.method[...]`) supply owner and method
        // generics together; instance-form calls supply method generics only.
        let skip = if type_args.len() == function.generics.len() {
            0
        } else {
            owner_count
        };
        let types = function
            .generics
            .iter()
            .skip(skip)
            .zip(type_args)
            .map(|(g, ty)| (g.name.clone(), self.resolve_type(ty)))
            .collect();
        function
            .params
            .iter()
            .map(|p| Parameter {
                name: p.name.clone(),
                ty: Self::substitute(&p.ty, &types, 0),
                mutable: p.mutable,
                span: p.span,
            })
            .collect()
    }
    fn callable_params(&self, value: &Value, span: Span, type_args: &[Type]) -> Vec<Parameter> {
        match value {
            Value::Function(name) => self
                .functions
                .get(name)
                .map(|f| self.instantiated_params(f, type_args))
                .unwrap_or_default(),
            Value::FunctionInstance(f) => f
                .signature
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| Parameter {
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    mutable: p.mutable,
                    span,
                })
                .collect(),
            Value::Closure(c) => c.params.clone(),
            _ => vec![],
        }
    }
    fn callable_generics(&self, value: &Value) -> BTreeSet<String> {
        match value {
            Value::Function(name) => self
                .functions
                .get(name)
                .map(|f| f.generics.iter().map(|g| g.name.clone()).collect())
                .unwrap_or_default(),
            _ => BTreeSet::new(),
        }
    }
    fn arguments(&mut self, args: &[Argument], env: &Rc<Environment>) -> Eval<Vec<CallArg>> {
        self.arguments_expected(args, env, &[])
    }
    fn arguments_expected(
        &mut self,
        args: &[Argument],
        env: &Rc<Environment>,
        params: &[Parameter],
    ) -> Eval<Vec<CallArg>> {
        self.arguments_generic(args, env, params, &BTreeSet::new())
    }
    fn arguments_generic(
        &mut self,
        args: &[Argument],
        env: &Rc<Environment>,
        params: &[Parameter],
        names: &BTreeSet<String>,
    ) -> Eval<Vec<CallArg>> {
        let mut types = BTreeMap::new();
        let mut result = Vec::with_capacity(args.len());
        for (index, a) in args.iter().enumerate() {
            if a.mutable {
                let p = self.resolve_place(&a.value, env)?;
                self.writable(&p, a.value.span)?;
                let value = self.read_place(&p, a.value.span, true)?;
                if !names.is_empty()
                    && let Some(param) = params.get(index)
                {
                    let actual =
                        p.ty.as_deref()
                            .map(|ty| self.resolve_type(ty))
                            .unwrap_or_else(|| self.value_type(&value));
                    Self::infer_types(&param.ty, &actual, names, &mut types);
                }
                result.push(CallArg {
                    value,
                    place: Some(p),
                    mutable: true,
                })
            } else {
                let hint = params
                    .get(index)
                    .map(|p| Self::substitute(&p.ty, &types, 0));
                let value = self.eval_expected(&a.value, hint.as_ref(), env)?;
                if !names.is_empty()
                    && let Some(param) = params.get(index)
                {
                    Self::infer_types(&param.ty, &self.value_type(&value), names, &mut types);
                }
                result.push(CallArg {
                    value,
                    place: None,
                    mutable: false,
                })
            }
        }
        Ok(result)
    }
    fn call_arguments(
        &mut self,
        value: &Value,
        args: &[Argument],
        env: &Rc<Environment>,
        params: &[Parameter],
        span: Span,
    ) -> Eval<Vec<CallArg>> {
        use crate::stdlib::{Builtin, Signature as S};
        if let Value::Function(name) = value
            && !self.functions.contains_key(name)
            && let Some(builtin) = Builtin::from_name(name)
        {
            let signature = builtin.signature();
            if args.len() != signature.arity() {
                return Err(self.error("wrong number of builtin arguments", span));
            }
            if args.iter().any(|arg| arg.mutable) {
                return Err(self.error("builtin does not accept ref arguments", span));
            }
            let mut result: Vec<CallArg> = Vec::new();
            for (index, arg) in args.iter().enumerate() {
                let hint = match signature {
                    S::Assert => Some(Type::named("bool")),
                    S::Same | S::NumericSame(_) if index > 0 => {
                        Some(self.value_type(&result[0].value))
                    }
                    S::Strings(_, _) => Some(Type::named("string")),
                    S::Join if index == 0 => Some(Type::Slice(Box::new(Type::named("string")))),
                    S::Join => Some(Type::named("string")),
                    _ => None,
                };
                let literal = match hint.as_ref() {
                    Some(Type::Named(name, _))
                        if matches!(signature, S::NumericSame(_))
                            && matches!(name.as_str(), "float" | "float32" | "float64") =>
                    {
                        crate::stdlib::float_literal(
                            &arg.value,
                            if name == "float32" { 32 } else { 64 },
                        )
                    }
                    _ => None,
                };
                let mut value =
                    self.eval_expected(literal.as_ref().unwrap_or(&arg.value), hint.as_ref(), env)?;
                if signature == S::Join && index == 0 {
                    // Materialize the View before evaluating the separator,
                    // just like the VM Cast at this argument boundary. List
                    // growth in the second argument must not change its range.
                    value = self.coerce(value, hint.as_ref().unwrap(), arg.value.span)?;
                }
                result.push(CallArg {
                    value,
                    place: None,
                    mutable: false,
                });
            }
            return Ok(result);
        }
        if let Value::Function(name) = value
            && !self.functions.contains_key(name)
            && let Some(call) = crate::stdlib::StandardCall::from_name(name)
        {
            let contract = call.contract();
            contract
                .check_shape(args.len(), args.iter().any(|arg| arg.mutable), 0)
                .map_err(|error| self.error(error.to_string(), span))?;
            use crate::stdlib::ParameterConstraint as P;
            let mut result: Vec<CallArg> = Vec::new();
            let mut collection_element = None;
            for (arg, constraint) in args.iter().zip(contract.parameters) {
                let seed = result.get(1).map(|arg| self.value_type(&arg.value));
                let hint = constraint.type_hint().or_else(|| {
                    constraint.callback_hint(
                        collection_element.as_ref().unwrap_or(&Type::Infer),
                        seed.as_ref(),
                    )
                });
                let value = match constraint {
                    P::CollectionView => {
                        let (value, place) = self.receiver(&arg.value, env)?;
                        let declared = place
                            .as_ref()
                            .and_then(|place| place.ty.as_deref().cloned())
                            .or_else(|| self.operand_hint(&arg.value, env));
                        // An untyped View's first element is not an exact T:
                        // it may be null, or hide nulls later in its range.
                        collection_element = self.element_type(declared.as_ref(), &value);
                        self.standard_view(value, arg.value.span)?
                    }
                    P::ByteView | P::StringView => {
                        let value =
                            if matches!(arg.value.kind, ExprKind::Array(_) | ExprKind::Vec(_)) {
                                self.eval_context(&arg.value, hint.as_ref(), env)?
                            } else {
                                self.eval_expected(&arg.value, hint.as_ref(), env)?
                            };
                        let ty = self.value_type(&value);
                        let element = match &ty {
                            Type::Slice(element) | Type::Array(element, _) => Some(&**element),
                            Type::Named(name, arguments) if name == "List" => arguments.first(),
                            _ => None,
                        };
                        let expected = Type::named(if *constraint == P::ByteView {
                            "uint8"
                        } else {
                            "string"
                        });
                        if element
                            .is_some_and(|element| *element != Type::Infer && *element != expected)
                        {
                            return Err(
                                self.error("host View element type mismatch", arg.value.span)
                            );
                        }
                        self.standard_view(value, arg.value.span)?
                    }
                    _ => self.eval_expected(&arg.value, hint.as_ref(), env)?,
                };
                result.push(CallArg {
                    value,
                    place: None,
                    mutable: false,
                });
            }
            return Ok(result);
        }
        self.arguments_generic(args, env, params, &self.callable_generics(value))
    }
    fn call(
        &mut self,
        callee: &Expr,
        type_args: &[Type],
        args: &[Argument],
        env: &Rc<Environment>,
        span: Span,
    ) -> Eval<Value> {
        if type_args.iter().any(|t| matches!(t, Type::Dyn(_))) {
            return Err(self.error("dynamic interface calls not implemented", span));
        }
        if let ExprKind::Field { base, name } = &callee.kind {
            let (receiver, place) = self.receiver(base, env)?;
            if let Value::Namespace(n) = receiver {
                let path = format!("{n}::{name}");
                let value = self.path(&[path], env, callee.span)?;
                let params = self.callable_params(&value, span, type_args);
                let args = self.call_arguments(&value, args, env, &params, span)?;
                return self.call_value_typed(value, args, type_args, span);
            }
            if let Value::Task(task) = &receiver
                && name == "wait"
            {
                if !type_args.is_empty() {
                    return Err(self.error("wait does not accept generic arguments", span));
                }
                let args = self.arguments(args, env)?;
                self.arity(&args, 0, span)?;
                self.no_mut(&args, span)?;
                return self.wait_task(task.clone(), span);
            }
            let method_key = format!("{}::{name}", receiver.type_name());
            if let Some(f) = self.functions.get(&method_key).cloned() {
                let Some(first) = f.params.first() else {
                    return Err(self.error(
                        "static method must be called with Type::method syntax",
                        span,
                    ));
                };
                if first.name != "this" {
                    return Err(self.error("method has no implicit this parameter", span));
                }
                let mut arguments = vec![CallArg {
                    value: receiver,
                    place,
                    mutable: first.mutable,
                }];
                let params = self.instantiated_params(&f, type_args);
                let names = f.generics.iter().map(|g| g.name.clone()).collect();
                arguments.extend(self.arguments_generic(args, env, &params[1..], &names)?);
                return self.invoke_typed(&f, arguments, None, type_args, BTreeMap::new(), span);
            }
            if !matches!(&receiver, Value::Struct { name: n, .. } if n == "Error" && name == "message")
                && let Value::Struct { fields, .. } = &receiver
                && let Some(value) = fields.get(name)
            {
                let value = value.clone();
                let params = self.callable_params(&value, span, type_args);
                let args = self.call_arguments(&value, args, env, &params, span)?;
                return self.call_value_typed(value, args, type_args, span);
            }
            let args = self.arguments(args, env)?;
            return self.collection_method(receiver, place, name, args, span);
        }
        let value = self.eval(callee, env)?;
        let params = self.callable_params(&value, span, type_args);
        let args = self.call_arguments(&value, args, env, &params, span)?;
        self.call_value_typed(value, args, type_args, span)
    }
    fn wait_task(&mut self, task: TaskValue, span: Span) -> Eval<Value> {
        let mut state = task.0.borrow_mut();
        if state.expired {
            return Err(self.error("task handle has expired", span));
        }
        let outcome = state.outcome.clone();
        match outcome {
            Some(Ok(value)) => Ok(value),
            Some(Err((value, error_span))) => {
                state.observed = true;
                Err(Signal::Throw(value, error_span))
            }
            None => Err(self.error("task wait on incomplete task", span)),
        }
    }
    fn call_value(&mut self, value: Value, args: Vec<CallArg>, span: Span) -> Eval<Value> {
        self.call_value_typed(value, args, &[], span)
    }
    fn call_value_typed(
        &mut self,
        value: Value,
        args: Vec<CallArg>,
        type_args: &[Type],
        span: Span,
    ) -> Eval<Value> {
        match value {
            Value::Function(name) => {
                if let Some(f) = self.functions.get(&name).cloned() {
                    return self.invoke_typed(&f, args, None, type_args, BTreeMap::new(), span);
                }
                if let Some((enum_name, name, arity)) = self.variant_info(&name) {
                    self.arity(&args, arity, span)?;
                    self.no_mut(&args, span)?;
                    let mut values = Vec::new();
                    for a in args {
                        values.push(a.value);
                    }
                    return Ok(Value::Variant {
                        enum_name,
                        name,
                        values,
                    });
                }
                if let Some(call) = crate::stdlib::StandardCall::from_name(&name) {
                    call.contract()
                        .check_shape(
                            args.len(),
                            args.iter().any(|arg| arg.mutable),
                            type_args.len(),
                        )
                        .map_err(|error| self.error(error.to_string(), span))?;
                } else if !type_args.is_empty() && Self::is_builtin(&name) {
                    return Err(self.error("builtin does not accept generic arguments", span));
                }
                self.builtin(&name, args, span)
            }
            value @ Value::Variant { .. } if matches!(&value,Value::Variant {values,..} if values.is_empty()) =>
            {
                self.arity(&args, 0, span)?;
                self.no_mut(&args, span)?;
                Ok(value)
            }
            Value::FunctionInstance(instance) => {
                let function = self
                    .functions
                    .get(&instance.name)
                    .cloned()
                    .ok_or_else(|| self.error("named callable function is missing", span))?;
                if !type_args.is_empty() {
                    return Err(
                        self.error("function value does not accept generic arguments", span)
                    );
                }
                let mut arguments = Vec::new();
                if let Some(receiver) = &instance.receiver {
                    arguments.push(receiver.clone());
                }
                arguments.extend(args);
                self.invoke_typed(
                    &function,
                    arguments,
                    None,
                    &[],
                    instance.types.clone(),
                    span,
                )
            }
            Value::Closure(c) => {
                let body: &[Stmt] = &c.body;
                let view = CallableRef {
                    name: "<closure>",
                    params: c.params.as_slice(),
                    return_type: &c.return_type,
                    generics: &[],
                    body,
                    span,
                };
                self.invoke_typed_view(
                    &view,
                    args,
                    Some(c.environment.clone()),
                    type_args,
                    c.types.clone(),
                    span,
                )
            }
            _ => Err(self.error("attempted to call a non-function value", span)),
        }
    }
    fn invoke(
        &mut self,
        f: &Function,
        args: Vec<CallArg>,
        capture: Option<Rc<Environment>>,
        span: Span,
    ) -> Eval<Value> {
        self.invoke_typed(f, args, capture, &[], BTreeMap::new(), span)
    }
    fn invoke_typed(
        &mut self,
        f: &Function,
        args: Vec<CallArg>,
        capture: Option<Rc<Environment>>,
        type_args: &[Type],
        types: BTreeMap<String, Type>,
        span: Span,
    ) -> Eval<Value> {
        let body: &[Stmt] = &f.body;
        let view = CallableRef {
            name: &f.name,
            params: &f.params,
            return_type: &f.return_type,
            generics: &f.generics,
            body,
            span: f.span,
        };
        self.invoke_typed_view(&view, args, capture, type_args, types, span)
    }
    fn invoke_typed_view(
        &mut self,
        f: &CallableRef<'_>,
        args: Vec<CallArg>,
        capture: Option<Rc<Environment>>,
        type_args: &[Type],
        mut types: BTreeMap<String, Type>,
        span: Span,
    ) -> Eval<Value> {
        self.tick(span)?;
        if self.frames.len() >= self.options.call_depth_limit.min(16) {
            return Err(self.error("call depth limit exceeded", span));
        }
        self.arity(&args, f.params.len(), span)?;
        if !type_args.is_empty() {
            let owner_count = self.method_owner_generics.get(f.name).copied().unwrap_or(0);
            let skip = if type_args.len() == f.generics.len() {
                0
            } else if type_args.len() == f.generics.len().saturating_sub(owner_count) {
                owner_count
            } else {
                return Err(self.error("generic argument count mismatch", span));
            };
            for (generic, ty) in f.generics.iter().skip(skip).zip(type_args) {
                types.insert(generic.name.clone(), self.resolve_type(ty));
            }
        }
        let names: BTreeSet<std::string::String> =
            f.generics.iter().map(|g| g.name.clone()).collect();
        for (param, arg) in f.params.iter().zip(&args) {
            let is_this = param.name == "this";
            let needs_interface = matches!(
                &param.ty,
                Type::Named(name, _) if self.interfaces.contains_key(name)
            );
            if names.is_empty() && !is_this && !needs_interface {
                continue;
            }
            let actual_type = if arg.mutable && !is_this {
                arg.place
                    .as_ref()
                    .and_then(|p| p.ty.as_deref())
                    .map(|ty| self.resolve_type(ty))
                    .filter(|ty| !matches!(ty, Type::Infer))
                    .unwrap_or_else(|| self.value_type(&arg.value))
            } else if is_this {
                arg.place
                    .as_ref()
                    .and_then(|p| p.ty.as_deref())
                    .map(|ty| self.resolve_type(ty))
                    .filter(
                        |ty| matches!(ty, Type::Named(name, _) if name == arg.value.type_name()),
                    )
                    .unwrap_or_else(|| self.value_type(&arg.value))
            } else {
                self.value_type(&arg.value)
            };
            if is_this {
                types.insert("Self".into(), actual_type.clone());
            }
            self.infer_interface_arguments(&param.ty, &actual_type, &names, &mut types, span)?;
            Self::infer_types(&param.ty, &actual_type, &names, &mut types);
        }
        for generic in f.generics {
            types.entry(generic.name.clone()).or_insert(Type::Infer);
        }
        self.frames.push(Frame {
            name: f.name.to_owned(),
            span,
            return_type: Rc::new(f.return_type.clone()),
            types,
        });
        let result = self.invoke_frame(f, args, capture, span);
        self.frames.pop();
        result
    }
    fn invoke_frame(
        &mut self,
        f: &CallableRef<'_>,
        args: Vec<CallArg>,
        capture: Option<Rc<Environment>>,
        span: Span,
    ) -> Eval<Value> {
        let env = Environment::new(capture);
        for (p, a) in f.params.iter().zip(args) {
            let ty = self.resolve_type(&p.ty);
            if p.name == "this" {
                if !matches!(&a.value, Value::Struct { .. }) {
                    return Err(self.error("this requires a struct receiver", p.span));
                }
                if let Some(mut place) = a.place {
                    place.writable = false;
                    place.binding_depth = place.projections.len();
                    place.ty = Some(Rc::new(ty));
                    env.bindings.borrow_mut().insert(
                        p.name.clone(),
                        Binding {
                            place,
                            borrowed: false,
                        },
                    );
                } else {
                    self.bind(&env, &p.name, a.value, false, Some(ty), p.span)?;
                }
                continue;
            }
            if p.mutable != a.mutable {
                return Err(self.error(
                    format!(
                        "parameter `{}` {} an explicit ref argument",
                        p.name,
                        if p.mutable {
                            "requires"
                        } else {
                            "does not accept"
                        }
                    ),
                    span,
                ));
            }
            if p.mutable {
                let mut place = a
                    .place
                    .ok_or_else(|| self.error("ref argument requires caller storage", span))?;
                self.writable(&place, span)?;
                let actual_type = place
                    .ty
                    .as_deref()
                    .map(|t| self.resolve_type(t))
                    .filter(|t| !matches!(t, Type::Infer))
                    .unwrap_or_else(|| self.value_type(&a.value));
                if !matches!(ty, Type::Infer) && !Self::same_storage_type(&actual_type, &ty) {
                    return Err(self.error("ref parameter type must match caller storage", span));
                }
                // Validate the value only after the invariant storage type
                // check, so a rejected alias never coerces shared backing.
                self.coerce_resolved(a.value, &ty, p.span)?;
                place.ty = Some(Rc::new(ty));
                if env
                    .bindings
                    .borrow_mut()
                    .insert(
                        p.name.clone(),
                        Binding {
                            place,
                            borrowed: true,
                        },
                    )
                    .is_some()
                {
                    return Err(self.error("duplicate parameter name", p.span));
                }
            } else {
                let value = self.coerce_resolved(a.value, &ty, p.span)?;
                self.bind(&env, &p.name, value, true, Some(ty), p.span)?;
            }
        }
        let owner = Rc::new(RefCell::new(RefTaskGroup::default()));
        self.task_groups.push(Rc::clone(&owner));
        let result = self.block_group(f.body, &env, Some(owner));
        match result {
            Err(Signal::Return(v)) => self.coerce(v, f.return_type, f.span),
            Ok(()) if matches!(f.return_type, Type::Unit | Type::Infer) => Ok(Value::Unit),
            Ok(()) => Err(self.error(
                format!("function `{}` ended without an explicit return", f.name),
                f.span,
            )),
            Err(Signal::Break(s)) => Err(self.error("break outside a loop", s)),
            Err(Signal::Continue(s)) => Err(self.error("continue outside a loop", s)),
            Err(s) => Err(s),
        }
    }
    fn arity(&self, args: &[CallArg], n: usize, span: Span) -> Eval<()> {
        if args.len() == n {
            Ok(())
        } else {
            Err(self.error(format!("expected {n} arguments, got {}", args.len()), span))
        }
    }
    fn no_mut(&self, args: &[CallArg], span: Span) -> Eval<()> {
        if args.iter().any(|a| a.mutable) {
            Err(self.error(
                "this builtin/constructor does not accept ref arguments",
                span,
            ))
        } else {
            Ok(())
        }
    }
    fn condition(&mut self, e: &Expr, env: &Rc<Environment>) -> Eval<bool> {
        match self.eval(e, env)? {
            Value::Bool(b) => Ok(b),
            _ => Err(self.error("condition must be bool", e.span)),
        }
    }
    fn block(&mut self, body: &[Stmt], parent: &Rc<Environment>) -> Eval<()> {
        self.block_group(body, parent, None)
    }
    fn block_group(
        &mut self,
        body: &[Stmt],
        parent: &Rc<Environment>,
        group: Option<Rc<RefCell<RefTaskGroup>>>,
    ) -> Eval<()> {
        if self.block_depth >= 24 || self.nesting_units() >= 48 {
            return Err(self.error(
                "block nesting limit exceeded",
                body.first().map(|s| s.span).unwrap_or_default(),
            ));
        }
        self.block_depth += 1;
        let result = self.block_inner(body, parent, group);
        self.block_depth -= 1;
        result
    }
    fn block_inner(
        &mut self,
        body: &[Stmt],
        parent: &Rc<Environment>,
        group: Option<Rc<RefCell<RefTaskGroup>>>,
    ) -> Eval<()> {
        let env = Environment::new(Some(parent.clone()));
        let mut defers = Vec::new();
        let mut result = Ok(());
        for s in body {
            if let StmtKind::Defer(body) = &s.kind {
                self.tick(s.span)?;
                let captured = Environment::new(None);
                {
                    let mut bindings = captured.bindings.borrow_mut();
                    for name in closure_free_variables(&[], body) {
                        if let Some(binding) = env.lookup(name) {
                            bindings.insert(name.to_owned(), binding);
                        }
                    }
                }
                defers.push((body, s.span, captured));
            } else if let Err(signal) = self.statement(s, &env) {
                result = Err(signal);
                break;
            }
        }
        // Task groups finish before the owning block's deferred cleanup runs.
        if let Some(group) = group {
            if let Some(position) = self
                .task_groups
                .iter()
                .rposition(|active| Rc::ptr_eq(active, &group))
            {
                self.task_groups.remove(position);
            }
            let cancel = matches!(&result, Err(Signal::Throw(..) | Signal::Error(_)));
            if let Some((value, span)) = finalize_ref_group(&group, cancel)
                && !cancel
            {
                result = Err(Signal::Throw(value, span));
            }
        }
        for (body, span, captured) in defers.into_iter().rev() {
            match self.block(body, &captured) {
                Ok(()) => {}
                Err(Signal::Return(_) | Signal::Break(_) | Signal::Continue(_)) => {
                    result = Err(self.error("defer body cannot return, break, or continue", span))
                }
                Err(s) => result = Err(s),
            }
        }
        result
    }
    fn statement(&mut self, s: &Stmt, env: &Rc<Environment>) -> Eval<()> {
        self.tick(s.span)?;
        use StmtKind::*;
        match &s.kind {
            Let {name,mutable,ty,value}=>{let v=self.eval_expected(value,ty.as_ref(),env)?;let v=if let Some(ty)=ty {self.coerce(v,ty,s.span)?}else{v};self.bind(env,name,v,*mutable,ty.clone(),s.span)},
            Assign {target,op,value}=>{let p=self.resolve_place(target,env)?;self.writable(&p,target.span)?;let old=if op.is_some() {Some(self.read_place(&p,target.span,true)?)}else{None};let v=self.eval_expected(value,p.ty.as_deref(),env)?;let v=if let (Some(op),Some(old))=(op,old) {self.binary(*op,old,v,s.span)?}else{v};
                self.write_place(&p,v,s.span)},
            Expr(e)=>{self.eval(e,env)?;Ok(())},Return(e)=>{let value=if let Some(e)=e {let ty=self.frames.last().map(|f| Rc::clone(&f.return_type));self.eval_expected(e,ty.as_deref(),env)?}else{Value::Unit};Err(Signal::Return(value))},
            Throw(e) => { let value = self.eval(e, env)?; let value = self.coerce(value, &Type::named("Error"), e.span)?; Err(Signal::Throw(value, e.span)) },
            TryCatch { body, error, catch_body } => {
                match self.block(body, env) {
                    Err(Signal::Throw(value, _)) => {
                        let local = Environment::new(Some(env.clone()));
                        self.bind(&local, error, value, false, Some(Type::named("Error")), s.span)?;
                        self.block(catch_body, &local)
                    }
                    result => result,
                }
            },
            If {condition,then_body,else_body}=>{if self.condition(condition,env)? {self.block(then_body,env)}else{self.block(else_body,env)}},
            While {condition,body}=>{loop {self.tick(s.span)?;if !self.condition(condition,env)? {break}match self.block(body,env) {Ok(())|Err(Signal::Continue(_))=>{},Err(Signal::Break(_))=>break,Err(s)=>return Err(s)}}Ok(())},
            Loop(body)=>{loop {self.tick(s.span)?;match self.block(body,env) {Ok(())|Err(Signal::Continue(_))=>{},Err(Signal::Break(_))=>break,Err(s)=>return Err(s)}}Ok(())},
            For {name,iterable,body}=>{let value=self.eval(iterable,env)?;self.for_loop(name,value,body,env,s.span)},
            CFor { init, condition, step, body } => {
                let local = Environment::new(Some(env.clone()));
                if let Some(init) = init { self.statement(init, &local)?; }
                loop {
                    self.tick(s.span)?;
                    if let Some(condition) = condition {
                        if !self.condition(condition, &local)? { break; }
                    }
                    match self.block(body, &local) {
                        Ok(()) | Err(Signal::Continue(_)) => {},
                        Err(Signal::Break(_)) => break,
                        Err(signal) => return Err(signal),
                    }
                    if let Some(step) = step { self.statement(step, &local)?; }
                }
                Ok(())
            },
            Break=>Err(Signal::Break(s.span)),Continue=>Err(Signal::Continue(s.span)),Block(body)=>self.block(body,env),
            Scope(body) => {
                let group = Rc::new(RefCell::new(RefTaskGroup::default()));
                self.task_groups.push(Rc::clone(&group));
                self.block_group(body, env, Some(group))
            },
            Defer(_)=>Err(self.error("defer must occur in a lexical block",s.span)),
            Match {value,arms}=>{let value=self.eval(value,env)?;for arm in arms {let mut bindings=BTreeMap::new();if self.match_pattern(&arm.pattern,&value,&mut bindings,arm.span,0)? {let local=Environment::new(Some(env.clone()));for (n,v) in bindings {self.bind(&local,&n,v,false,None,arm.span)?}return self.block(&arm.body,&local)}}Err(self.error("non-exhaustive match: no arm matched",s.span))},
        }
    }
    fn iteration(
        &mut self,
        name: &str,
        value: Value,
        body: &[Stmt],
        env: &Rc<Environment>,
        span: Span,
    ) -> Eval<bool> {
        self.tick(span)?;
        let local = Environment::new(Some(env.clone()));
        self.bind(&local, name, value, false, None, span)?;
        match self.block(body, &local) {
            Ok(()) | Err(Signal::Continue(_)) => Ok(true),
            Err(Signal::Break(_)) => Ok(false),
            Err(s) => Err(s),
        }
    }
    fn for_loop(
        &mut self,
        name: &str,
        value: Value,
        body: &[Stmt],
        env: &Rc<Environment>,
        span: Span,
    ) -> Eval<()> {
        match value {
            Value::Range {
                start,
                end,
                inclusive,
            } => {
                let Some(end) = end else {
                    return Err(self.error(
                        "unbounded for ranges are not implemented; use loop/while",
                        span,
                    ));
                };
                let mut n = start.unwrap_or(0);
                while if inclusive { n <= end } else { n < end } {
                    if !self.iteration(name, Value::Int(n), body, env, span)? {
                        break;
                    }
                    let Some(next) = n.checked_add(1) else { break };
                    n = next;
                }
                Ok(())
            }
            Value::String(s) => {
                for c in s.chars() {
                    if !self.iteration(name, Value::Char(c), body, env, span)? {
                        break;
                    }
                }
                Ok(())
            }
            v => {
                let values = v.elements().ok_or_else(|| {
                    self.error("for requires a range, collection, or string", span)
                })?;
                for v in values {
                    if !self.iteration(name, v, body, env, span)? {
                        break;
                    }
                }
                Ok(())
            }
        }
    }
    fn match_pattern(
        &self,
        p: &Pattern,
        v: &Value,
        bindings: &mut BTreeMap<String, Value>,
        span: Span,
        depth: usize,
    ) -> Eval<bool> {
        if depth >= 48 || self.nesting_units() + depth >= 48 {
            return Err(self.error("pattern nesting limit exceeded", span));
        }
        match p {
            Pattern::Wildcard => Ok(true),
            Pattern::Binding(n) => {
                if n == "_" {
                    return Ok(true);
                }
                if bindings.insert(n.clone(), v.clone()).is_some() {
                    return Err(self.error(format!("duplicate pattern binding `{n}`"), span));
                }
                Ok(true)
            }
            // Match mathematical values, not the signed interpretation of a
            // uint64 bit pattern. Keep as_int's other callers unchanged.
            Pattern::Int(n) => Ok(match v {
                Value::Integer {
                    value,
                    unsigned: true,
                    ..
                } => *n >= 0 && (*value as u64) == (*n as u64),
                Value::Int(value) | Value::Integer { value, .. } => value == n,
                _ => false,
            }),
            Pattern::Bool(n) => Ok(matches!(v,Value::Bool(i) if i==n)),
            Pattern::String(n) => Ok(matches!(v,Value::String(i) if i==n)),
            Pattern::Variant(path, patterns) => {
                let Value::Variant {
                    enum_name,
                    name,
                    values,
                } = v
                else {
                    return Ok(false);
                };
                let canonical = self.canonical(path);
                let (en, n) = canonical
                    .rsplit_once("::")
                    .unwrap_or(("", canonical.as_str()));
                if n != name || (!en.is_empty() && en != enum_name) {
                    return Ok(false);
                }
                if patterns.len() != values.len() {
                    return Err(self.error("variant pattern payload arity mismatch", span));
                }
                for (p, v) in patterns.iter().zip(values) {
                    if !self.match_pattern(p, v, bindings, span, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    fn binary(&self, op: BinaryOp, left: Value, right: Value, span: Span) -> Eval<Value> {
        use BinaryOp::*;
        if matches!(op, Eq | Ne) {
            let equal = values_equal(&left, &right, 0);
            return Ok(Value::Bool(if op == Eq { equal } else { !equal }));
        }
        if let (Some((a, ab, au)), Some((b, bb, bu))) = (integer(&left), integer(&right)) {
            let (bits, unsigned) = if matches!(left, Value::Integer { .. }) {
                (ab, au)
            } else {
                (bb, bu)
            };
            if matches!(left, Value::Integer { .. })
                && matches!(right, Value::Integer { .. })
                && (ab, au) != (bb, bu)
            {
                return Err(self.error("integer operand widths must match", span));
            }
            let a = truncate_integer(a, bits, unsigned);
            let b = truncate_integer(b, bits, unsigned);
            let order = if unsigned {
                (a as u64).cmp(&(b as u64))
            } else {
                a.cmp(&b)
            };
            let raw = match op {
                Add => a.wrapping_add(b),
                Sub => a.wrapping_sub(b),
                Mul => a.wrapping_mul(b),
                Div | Rem if b == 0 => return Err(self.error("division by zero", span)),
                Div if unsigned => ((a as u64) / (b as u64)) as i64,
                Rem if unsigned => ((a as u64) % (b as u64)) as i64,
                Div => a.wrapping_div(b),
                Rem => a.wrapping_rem(b),
                Lt => return Ok(Value::Bool(order.is_lt())),
                Le => return Ok(Value::Bool(!order.is_gt())),
                Gt => return Ok(Value::Bool(order.is_gt())),
                Ge => return Ok(Value::Bool(!order.is_lt())),
                BitAnd => a & b,
                BitOr => a | b,
                BitXor => a ^ b,
                Shl => a.wrapping_shl((b as u32) % bits as u32),
                Shr if unsigned => ((a as u64).wrapping_shr((b as u32) % bits as u32)) as i64,
                Shr => a.wrapping_shr((b as u32) % bits as u32),
                _ => return Err(self.error("invalid integer operator", span)),
            };
            return Ok(integer_value(raw, bits, unsigned));
        }
        if let (Some((a, af)), Some((b, bf))) = (floating(&left), floating(&right)) {
            if af || bf {
                let (a, b) = (a as f32, b as f32);
                return Ok(match op {
                    Add => Value::Float32(a + b),
                    Sub => Value::Float32(a - b),
                    Mul => Value::Float32(a * b),
                    Div | Rem if b == 0.0 => return Err(self.error("division by zero", span)),
                    Div => Value::Float32(a / b),
                    Rem => Value::Float32(a % b),
                    Lt => Value::Bool(a < b),
                    Le => Value::Bool(a <= b),
                    Gt => Value::Bool(a > b),
                    Ge => Value::Bool(a >= b),
                    _ => return Err(self.error("invalid float operator", span)),
                });
            }
            return Ok(match op {
                Add => Value::Float(a + b),
                Sub => Value::Float(a - b),
                Mul => Value::Float(a * b),
                Div | Rem if b == 0.0 => return Err(self.error("division by zero", span)),
                Div => Value::Float(a / b),
                Rem => Value::Float(a % b),
                Lt => Value::Bool(a < b),
                Le => Value::Bool(a <= b),
                Gt => Value::Bool(a > b),
                Ge => Value::Bool(a >= b),
                _ => return Err(self.error("invalid float operator", span)),
            });
        }
        match (left,right) {
            (Value::String(a),Value::String(b))=>Ok(match op {Add=>Value::String(a+&b),Lt=>Value::Bool(a<b),Le=>Value::Bool(a<=b),Gt=>Value::Bool(a>b),Ge=>Value::Bool(a>=b),_=>return Err(self.error("invalid string operator",span))}),
            (Value::Char(a),Value::Char(b))=>Ok(match op {Lt=>Value::Bool(a<b),Le=>Value::Bool(a<=b),Gt=>Value::Bool(a>b),Ge=>Value::Bool(a>=b),_=>return Err(self.error("invalid char operator",span))}),
            _=>Err(self.error("operator operands must have matching supported types (no implicit numeric conversion)",span)),
        }
    }
    fn cast(&self, value: Value, ty: &Type, span: Span) -> Eval<Value> {
        let Type::Named(name, args) = ty else {
            return self.coerce(value, ty, span);
        };
        if !args.is_empty() {
            return self.coerce(value, ty, span);
        }
        let signed = match name.as_str() {
            "int" | "int64" => Some(64),
            "int32" => Some(32),
            "int16" => Some(16),
            "int8" => Some(8),
            _ => None,
        };
        let unsigned = match name.as_str() {
            "uint64" => Some(64),
            "uint32" => Some(32),
            "uint16" => Some(16),
            "uint8" => Some(8),
            _ => None,
        };
        if let Some(bits) = signed.or(unsigned) {
            // Integers retain width and signedness in a 64-bit bit pattern.
            // Narrow casts truncate; float-to-int follows Rust's defined
            // saturating conversion before the width truncation.
            let raw = match value {
                Value::Int(i) | Value::Integer { value: i, .. } => i as u64,
                Value::Float32(f) => {
                    if unsigned.is_some() {
                        f as u64
                    } else {
                        (f as i64) as u64
                    }
                }
                Value::Float(f) => {
                    if unsigned.is_some() {
                        f as u64
                    } else {
                        (f as i64) as u64
                    }
                }
                Value::Char(c) => c as u64,
                _ => return Err(self.error("integer cast requires a number or char", span)),
            };
            let truncated = if bits == 64 {
                raw as i64
            } else if signed.is_some() {
                let shift = 64 - bits;
                ((raw << shift) as i64) >> shift
            } else {
                (raw & ((1u64 << bits) - 1)) as i64
            };
            return Ok(integer_value(truncated, bits, unsigned.is_some()));
        }
        match name.as_str() {
            "float32" => {
                let value = match value {
                    Value::Int(i) => i as f32,
                    Value::Integer {
                        value,
                        unsigned: true,
                        ..
                    } => value as u64 as f32,
                    Value::Integer { value, .. } => value as f32,
                    Value::Float(f) => f as f32,
                    Value::Float32(f) => f,
                    _ => return Err(self.error("float cast requires a number", span)),
                };
                Ok(Value::Float32(value))
            }
            "float" | "float64" => {
                let value = match value {
                    Value::Int(i) => i as f64,
                    Value::Integer {
                        value,
                        unsigned: true,
                        ..
                    } => value as u64 as f64,
                    Value::Integer { value, .. } => value as f64,
                    Value::Float(f) => f,
                    Value::Float32(f) => f as f64,
                    _ => return Err(self.error("float cast requires a number", span)),
                };
                Ok(Value::Float(value))
            }
            "char" => match value {
                Value::Char(c) => Ok(Value::Char(c)),
                Value::Int(i) | Value::Integer { value: i, .. } => u32::try_from(i)
                    .ok()
                    .and_then(char::from_u32)
                    .map(Value::Char)
                    .ok_or_else(|| self.error("invalid Unicode scalar value", span)),
                _ => Err(self.error("char cast requires an integer", span)),
            },
            "string" => match value {
                Value::String(s) => Ok(Value::String(s)),
                Value::Char(c) => Ok(Value::String(c.to_string())),
                _ => Err(self.error(
                    "cast to string not implemented; use output formatting",
                    span,
                )),
            },
            _ => self.coerce(value, ty, span),
        }
    }
    fn coerce_elements(
        &self,
        storage: &Storage,
        start: usize,
        len: usize,
        ty: &Type,
        span: Span,
    ) -> Eval<()> {
        let values = storage
            .borrow()
            .get(start..start + len)
            .ok_or_else(|| self.error("invalid collection backing range", span))?
            .iter()
            .map(Value::shallow)
            .collect::<Vec<_>>();
        let mut result = Vec::new();
        for v in values {
            result.push(self.coerce_resolved(v, ty, span)?)
        }
        for (i, v) in result.into_iter().enumerate() {
            storage.borrow_mut()[start + i] = v;
        }
        Ok(())
    }
    fn concrete_type(&self, ty: &Type) -> bool {
        match ty {
            Type::Infer => false,
            Type::Named(n, args) => {
                (self.structs.contains_key(n)
                    || self.enums.contains_key(n)
                    || self.interfaces.contains_key(n)
                    || matches!(
                        n.as_str(),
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
                    ))
                    && args.iter().all(|t| self.concrete_type(t))
            }
            Type::Nullable(t) | Type::Array(t, _) | Type::Slice(t) => self.concrete_type(t),
            Type::Function(f) => {
                f.params.iter().all(|p| self.concrete_type(&p.ty))
                    && self.concrete_type(&f.return_type)
            }
            _ => true,
        }
    }
    fn callable_return_compatible(expected: &Type, actual: &Type) -> bool {
        match (expected, actual) {
            (Type::Infer, _) | (_, Type::Infer) => true,
            (Type::Nullable(e), Type::Nullable(a)) => Self::callable_return_compatible(e, a),
            (Type::Nullable(e), a) => Self::callable_return_compatible(e, a),
            (Type::Function(e), Type::Function(a)) => Self::callable_signature_compatible(e, a),
            _ => Self::same_storage_type(expected, actual),
        }
    }
    fn callable_signature_compatible(expected: &FunctionType, actual: &FunctionType) -> bool {
        expected.params.len() == actual.params.len()
            && expected.params.iter().zip(&actual.params).all(|(e, a)| {
                e.mutable == a.mutable
                    && (matches!(e.ty, Type::Infer)
                        || matches!(a.ty, Type::Infer)
                        || Self::same_storage_type(&e.ty, &a.ty))
            })
            && Self::callable_return_compatible(&expected.return_type, &actual.return_type)
            && (expected.throws || !actual.throws)
    }
    fn coerce_callable(&self, value: Value, expected: &FunctionType, span: Span) -> Eval<Value> {
        match value {
            Value::Function(name) => {
                let function = self
                    .functions
                    .get(&name)
                    .ok_or_else(|| self.error("expected a declared callable", span))?;
                self.instantiate_named(function, None, BTreeMap::new(), expected, span)
            }
            Value::FunctionInstance(instance) => {
                let function = self
                    .functions
                    .get(&instance.name)
                    .ok_or_else(|| self.error("named callable is missing", span))?;
                if function.generics.iter().all(|g| {
                    instance
                        .types
                        .get(&g.name)
                        .is_some_and(|t| self.concrete_type(t))
                }) && !Self::callable_signature_compatible(expected, &instance.signature)
                {
                    return Err(self.error("callable type mismatch", span));
                }
                self.instantiate_named(
                    function,
                    instance.receiver.clone(),
                    instance.types.clone(),
                    expected,
                    span,
                )
            }
            Value::Closure(closure) => {
                if closure.params.len() != expected.params.len() {
                    return Err(self.error("callable parameter count mismatch", span));
                }
                let mut params = closure.params.clone();
                for (p, hint) in params.iter_mut().zip(&expected.params) {
                    if p.mutable != hint.mutable {
                        return Err(self.error("callable ref mode mismatch", span));
                    }
                    p.ty = Self::substitute(&p.ty, &closure.types, 0);
                    if p.ty == Type::Infer {
                        p.ty = hint.ty.clone();
                    }
                }
                let mut ret = Self::substitute(&closure.return_type, &closure.types, 0);
                if ret == Type::Infer {
                    ret = (*expected.return_type).clone();
                }
                let signature = FunctionType::from_parts(&params, ret.clone(), closure.throws);
                if !Self::callable_signature_compatible(expected, &signature) {
                    return Err(self.error("callable type mismatch", span));
                }
                if params == closure.params && ret == closure.return_type {
                    return Ok(Value::Closure(closure));
                }
                Ok(Value::Closure(Rc::new(ClosureValue {
                    params,
                    return_type: ret,
                    throws: closure.throws,
                    types: closure.types.clone(),
                    body: Rc::clone(&closure.body),
                    environment: closure.environment.clone(),
                })))
            }
            _ => Err(self.error("expected a callable value", span)),
        }
    }
    fn instantiate_named(
        &self,
        function: &Function,
        receiver: Option<CallArg>,
        mut types: BTreeMap<String, Type>,
        expected: &FunctionType,
        span: Span,
    ) -> Eval<Value> {
        let skip = usize::from(receiver.is_some());
        if function.params.len() - skip != expected.params.len() {
            return Err(self.error("callable parameter count mismatch", span));
        }
        let names = function
            .generics
            .iter()
            .filter(|g| !types.contains_key(&g.name))
            .map(|g| g.name.clone())
            .collect();
        for (param, hint) in function.params[skip..].iter().zip(&expected.params) {
            Self::infer_types(&param.ty, &hint.ty, &names, &mut types);
        }
        // Parameters constrain identity first; covariant return context must not overwrite them.
        let names = function
            .generics
            .iter()
            .filter(|g| !types.contains_key(&g.name))
            .map(|g| g.name.clone())
            .collect();
        Self::infer_types(
            &function.return_type,
            &expected.return_type,
            &names,
            &mut types,
        );
        if function
            .generics
            .iter()
            .any(|g| !types.get(&g.name).is_some_and(|t| self.concrete_type(t)))
        {
            return Err(self.error(
                "generic function value requires a concrete function type context",
                span,
            ));
        }
        let mut signature =
            FunctionType::from_function(function).map_types(|t| Self::substitute(t, &types, 0));
        if skip > 0 {
            signature.params.remove(0);
        }
        if !Self::callable_signature_compatible(expected, &signature) {
            return Err(self.error("callable type mismatch", span));
        }
        // Keep a declared context (including nullable return and effects) without losing monomorphization.
        if self.concrete_type(&Type::Function(expected.clone())) {
            signature = expected.clone();
        }
        Ok(Value::FunctionInstance(Rc::new(NamedFunctionValue {
            name: function.name.clone(),
            types,
            signature,
            receiver,
        })))
    }
    fn coerce(&self, value: Value, ty: &Type, span: Span) -> Eval<Value> {
        let depth = self.type_depth.get();
        if depth >= 32 || self.nesting_units() + depth >= 48 {
            return Err(self.error("type coercion nesting limit exceeded", span));
        }
        self.type_depth.set(depth + 1);
        let resolved = self.resolve_type(ty);
        let result = self.coerce_inner(value, &resolved, span);
        self.type_depth.set(depth);
        result
    }
    fn coerce_resolved(&self, value: Value, ty: &Type, span: Span) -> Eval<Value> {
        let depth = self.type_depth.get();
        if depth >= 32 || self.nesting_units() + depth >= 48 {
            return Err(self.error("type coercion nesting limit exceeded", span));
        }
        self.type_depth.set(depth + 1);
        let result = self.coerce_inner(value, ty, span);
        self.type_depth.set(depth);
        result
    }
    fn coerce_inner(&self, value: Value, ty: &Type, span: Span) -> Eval<Value> {
        match ty {
            Type::Infer => Ok(value),
            Type::Function(signature) => self.coerce_callable(value, signature, span),
            Type::Nullable(element) => {
                if matches!(value, Value::Null) {
                    Ok(value)
                } else {
                    self.coerce_resolved(value, element, span)
                }
            }
            Type::Unit if matches!(value, Value::Unit) => Ok(value),
            Type::Unit => Err(self.error("expected unit value", span)),
            Type::Dyn(_) => Err(self.error("dynamic interface values not implemented", span)),
            Type::Array(element, n) => {
                let values = value.elements().ok_or_else(|| {
                    self.error("expected fixed-array-compatible collection", span)
                })?;
                if values.len() != *n {
                    return Err(self.error("array length mismatch", span));
                }
                let values = values
                    .into_iter()
                    .map(|v| self.coerce_resolved(v, element, span))
                    .collect::<Eval<Vec<_>>>()?;
                Ok(Value::Array(Rc::new(RefCell::new(values))))
            }
            Type::Slice(element) => {
                let (storage, start, len) = match value {
                    Value::Slice(s) => (s.storage, s.start, s.len),
                    Value::Array(s) => {
                        let len = s.borrow().len();
                        (s, 0, len)
                    }
                    Value::Vec(v) => {
                        let (s, len) = v.backing();
                        (s, 0, len)
                    }
                    _ => return Err(self.error("expected View-compatible collection", span)),
                };
                self.coerce_elements(&storage, start, len, element, span)?;
                Ok(Value::Slice(SliceValue {
                    storage,
                    start,
                    len,
                }))
            }
            Type::Named(name, args) => match name.as_str() {
                "int" | "int64" | "int32" | "int16" | "int8" | "uint64" | "uint32" | "uint16"
                | "uint8"
                    if integer(&value).is_some() =>
                {
                    if args.is_empty() {
                        self.cast(value, ty, span)
                    } else {
                        self.cast(value, &Type::named(name), span)
                    }
                }
                "float" | "float64" | "float32" if floating(&value).is_some() => {
                    if args.is_empty() {
                        self.cast(value, ty, span)
                    } else {
                        self.cast(value, &Type::named(name), span)
                    }
                }
                "bool" if matches!(value, Value::Bool(_)) => Ok(value),
                "string" if matches!(value, Value::String(_)) => Ok(value),
                "char" if matches!(value, Value::Char(_)) => Ok(value),
                "List" if matches!(value, Value::Vec(_)) && args.len() == 1 => {
                    if let Value::Vec(v) = &value {
                        let (storage, len) = v.backing();
                        self.coerce_elements(&storage, 0, len, &args[0], span)?;
                        v.inner.borrow_mut().element_type = Some(args[0].clone());
                    }
                    Ok(value)
                }
                "Weak" => {
                    if args.len() != 1 {
                        return Err(self.error("Weak requires exactly one type argument", span));
                    }
                    let Value::Weak(weak) = value else {
                        return Err(self.error("expected Weak managed reference", span));
                    };
                    if !Self::weak_type_compatible(weak.target_type(), &args[0]) {
                        return Err(self.error("Weak target type mismatch", span));
                    }
                    let target_type = Self::refine_weak_type(weak.target_type(), &args[0]);
                    Ok(Value::Weak(weak.with_target_type(target_type)))
                }
                "Task" | "__taskThrows" => {
                    if args.len() != 1 {
                        return Err(self.error("Task requires exactly one type argument", span));
                    }
                    if !matches!(&value, Value::Task(_)) {
                        return Err(self.error("expected Task handle", span));
                    }
                    Ok(value)
                }
                "Error" | "std::Error" => {
                    if matches!(&value, Value::Struct { name, fields } if (name == "Error" && matches!(fields.get("message"), Some(Value::String(_)))) || self.error_types.contains(name))
                    {
                        Ok(value)
                    } else {
                        Err(self.error(
                            "throw requires an Error value or a struct implementing Error",
                            span,
                        ))
                    }
                }
                _ if self.interfaces.contains_key(name) => {
                    if args.len() != self.interfaces[name].generics.len() {
                        return Err(self.error("interface generic argument count mismatch", span));
                    }
                    let actual = self.value_type(&value);
                    let implemented =
                        self.interface_implementations
                            .iter()
                            .any(|(target, interface)| {
                                let Type::Named(target_name, _) = target else {
                                    return false;
                                };
                                if value.type_name() != target_name {
                                    return false;
                                }
                                let Some(def) = self.structs.get(target_name) else {
                                    return false;
                                };
                                let mut bindings = BTreeMap::new();
                                if !def.generics.is_empty() {
                                    let names =
                                        def.generics.iter().map(|g| g.name.clone()).collect();
                                    Self::infer_types(target, &actual, &names, &mut bindings);
                                }
                                let target = Self::substitute(target, &bindings, 0);
                                let interface = Self::substitute(interface, &bindings, 0);
                                Self::same_storage_type(&target, &actual)
                                    && Self::same_storage_type(&interface, ty)
                            });
                    if implemented {
                        // Keep the concrete value: method lookup uses its actual
                        // struct name, while the declared binding carries the interface.
                        Ok(value)
                    } else {
                        Err(self.error(
                            format!("{} does not implement {name}", value.type_name()),
                            span,
                        ))
                    }
                }
                _ if self.structs.contains_key(name) => {
                    let Value::Struct {
                        name: actual,
                        fields,
                    } = value
                    else {
                        return Err(self.error(format!("expected {name}"), span));
                    };
                    if &actual != name {
                        return Err(self.error(format!("expected {name}, got {actual}"), span));
                    }
                    let def = &self.structs[name];
                    if args.len() != def.generics.len() {
                        return Err(self.error("struct generic argument count mismatch", span));
                    }
                    let mut result = BTreeMap::new();
                    let mut types = self.current_types();
                    for (generic, ty) in def.generics.iter().zip(args) {
                        types.insert(generic.name.clone(), ty.clone());
                    }
                    for field in &def.fields {
                        let value = fields.get(&field.name).ok_or_else(|| {
                            self.error(format!("missing field `{name}.{}`", field.name), span)
                        })?;
                        result.insert(
                            field.name.clone(),
                            self.coerce(
                                value.clone(),
                                &Self::substitute(&field.ty, &types, 0),
                                span,
                            )?,
                        );
                    }
                    Ok(Value::Struct {
                        name: actual,
                        fields: result,
                    })
                }
                _ if self.enums.contains_key(name) && value.type_name() == name => Ok(value),
                "int" | "int64" | "int32" | "int16" | "int8" | "uint64" | "uint32" | "uint16"
                | "uint8" | "float" | "float64" | "float32" | "bool" | "string" | "char"
                | "List" => {
                    Err(self.error(format!("expected {name}, got {}", value.type_name()), span))
                }
                _ => Err(self.error(format!("unknown runtime type `{name}`"), span)),
            },
        }
    }
    fn same_storage_type(left: &Type, right: &Type) -> bool {
        fn normalized(ty: &Type) -> Type {
            match ty {
                Type::Named(name, args) => Type::Named(
                    match name.as_str() {
                        "int" => "int64",
                        "float" => "float64",
                        other => other,
                    }
                    .into(),
                    args.iter().map(normalized).collect(),
                ),
                Type::Array(t, n) => Type::Array(Box::new(normalized(t)), *n),
                Type::Slice(t) => Type::Slice(Box::new(normalized(t))),
                Type::Nullable(t) => Type::Nullable(Box::new(normalized(t))),
                Type::Function(f) => Type::Function(f.map_types(normalized)),
                other => other.clone(),
            }
        }
        normalized(left) == normalized(right)
    }
    fn make_weak(&self, value: &Value, span: Span) -> Eval<Value> {
        use crate::stdlib::WeakTargetKind as K;
        let kind = match value {
            Value::Vec(_) => K::List,
            Value::Slice(_) => K::View,
            Value::Closure(_) => K::AnonymousClosure,
            Value::Function(_) | Value::FunctionInstance(_) => K::NamedCallable,
            _ => K::Other,
        };
        if !kind.is_supported() {
            return Err(self.error(
                format!(
                    "weak requires a managed List, View, or Closure; {} is not supported",
                    value.type_name()
                ),
                span,
            ));
        }
        let target = match value {
            Value::Vec(v) => WeakTarget::List(Rc::downgrade(&v.inner)),
            Value::Slice(v) => WeakTarget::View {
                storage: Rc::downgrade(&v.storage),
                start: v.start,
                len: v.len,
            },
            Value::Closure(v) => WeakTarget::Closure(Rc::downgrade(v)),
            _ => unreachable!("validated managed weak target"),
        };
        Ok(Value::Weak(WeakValue::new(target, self.value_type(value))))
    }
    fn weak_type_compatible(actual: &Type, expected: &Type) -> bool {
        match (actual, expected) {
            (Type::Infer, _) | (_, Type::Infer) => true,
            (Type::Named(a, aa), Type::Named(b, bb)) => {
                Self::normalize_type(&Type::named(a)) == Self::normalize_type(&Type::named(b))
                    && aa.len() == bb.len()
                    && aa
                        .iter()
                        .zip(bb)
                        .all(|(a, b)| Self::weak_type_compatible(a, b))
            }
            (Type::Function(actual), Type::Function(expected)) => {
                Self::callable_signature_compatible(expected, actual)
            }
            (Type::Nullable(a), Type::Nullable(b)) | (Type::Slice(a), Type::Slice(b)) => {
                Self::weak_type_compatible(a, b)
            }
            (Type::Array(a, n), Type::Array(b, m)) => n == m && Self::weak_type_compatible(a, b),
            _ => actual == expected,
        }
    }
    fn refine_weak_type(actual: &Type, expected: &Type) -> Type {
        match (actual, expected) {
            (Type::Infer, expected) => expected.clone(),
            (Type::Named(name, aa), Type::Named(_, bb)) => Type::Named(
                name.clone(),
                aa.iter()
                    .zip(bb)
                    .map(|(a, b)| Self::refine_weak_type(a, b))
                    .collect(),
            ),
            (Type::Function(a), Type::Function(b)) => Type::Function(FunctionType {
                params: a
                    .params
                    .iter()
                    .zip(&b.params)
                    .map(|(a, b)| FunctionParameter {
                        ty: Self::refine_weak_type(&a.ty, &b.ty),
                        mutable: a.mutable,
                    })
                    .collect(),
                return_type: if matches!(*b.return_type, Type::Infer) {
                    a.return_type.clone()
                } else {
                    b.return_type.clone()
                },
                throws: b.throws,
            }),
            (Type::Nullable(a), Type::Nullable(b)) => {
                Type::Nullable(Box::new(Self::refine_weak_type(a, b)))
            }
            (Type::Slice(a), Type::Slice(b)) => Type::Slice(Box::new(Self::refine_weak_type(a, b))),
            (Type::Array(a, n), Type::Array(b, _)) => {
                Type::Array(Box::new(Self::refine_weak_type(a, b)), *n)
            }
            _ => actual.clone(),
        }
    }
    fn builtin(&mut self, name: &str, args: Vec<CallArg>, span: Span) -> Eval<Value> {
        self.no_mut(&args, span)?;
        let name = Self::builtin_name(name);
        if let Some(call) = crate::stdlib::StandardCall::from_name(name) {
            return self.standard_call(call, args, span);
        }
        match name {
            "int" | "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32"
            | "uint64" | "float" | "float32" | "float64" | "char" => {
                self.arity(&args, 1, span)?;
                self.cast(args[0].value.clone(), &Type::named(name), span)
            }
            "len" => {
                self.arity(&args, 1, span)?;
                self.length(&args[0].value, span)
            }
            "clone" => {
                self.arity(&args, 1, span)?;
                self.deep_clone(&args[0].value, &mut BTreeSet::new(), span, 0)
            }
            _ => Err(self.error(format!("builtin `{name}` not implemented"), span)),
        }
    }
    fn standard_call(
        &mut self,
        call: crate::stdlib::StandardCall,
        args: Vec<CallArg>,
        span: Span,
    ) -> Eval<Value> {
        use crate::stdlib::StandardCall as S;
        call.contract()
            .check_shape(args.len(), args.iter().any(|arg| arg.mutable), 0)
            .map_err(|error| self.error(error.to_string(), span))?;
        match call {
            S::Builtin(builtin) => self.standard_builtin(builtin, args, span),
            S::Host(call) => self.host_call(call, args, span),
            S::Weak => self.make_weak(&args[0].value, span),
            S::Error => {
                let message = self.coerce(
                    args.into_iter().next().unwrap().value,
                    &Type::named("string"),
                    span,
                )?;
                Ok(Value::Struct {
                    name: "Error".into(),
                    fields: BTreeMap::from([("message".into(), message)]),
                })
            }
            S::Panic => Err(self.error(format!("panic: {}", args[0].value), span)),
            S::ReadText | S::ReadResourceText => {
                let Value::String(key) = &args[0].value else {
                    return Err(self.error("readText requires a string key/path", span));
                };
                let result = if call == S::ReadText {
                    crate::stdlib::host::fs::read_text(key)
                } else {
                    match self.resources.get(key) {
                        Some(bytes) => {
                            crate::stdlib::host::io::copy_bytes(bytes).and_then(|bytes| {
                                String::from_utf8(bytes).map_err(|error| {
                                    crate::stdlib::host::HostFailure::Business(error.to_string())
                                })
                            })
                        }
                        None => Err(crate::stdlib::host::HostFailure::Business(format!(
                            "resource `{key}` not found"
                        ))),
                    }
                };
                result
                    .map(Value::String)
                    .map_err(|error| self.host_failure(error, span))
            }
        }
    }
    fn standard_view(&self, value: Value, span: Span) -> Eval<Value> {
        match value {
            Value::Slice(view) => Ok(Value::Slice(view)),
            Value::Array(storage) => {
                let len = storage
                    .try_borrow()
                    .map_err(|_| self.error("host Array backing is borrowed", span))?
                    .len();
                Ok(Value::Slice(SliceValue {
                    storage,
                    start: 0,
                    len,
                }))
            }
            Value::Vec(list) => {
                let list = list
                    .inner
                    .try_borrow()
                    .map_err(|_| self.error("host List header is borrowed", span))?;
                let (storage, len) = (list.storage.clone(), list.len);
                Ok(Value::Slice(SliceValue {
                    storage,
                    start: 0,
                    len,
                }))
            }
            _ => Err(self.error("host builtin requires View-compatible collection", span)),
        }
    }
    fn host_copy_value(&self, value: &Value, span: Span) -> Eval<Value> {
        use crate::stdlib::host::io::copy_text;
        let text = |text: &str| copy_text(text).map_err(|error| self.host_failure(error, span));
        Ok(match value {
            Value::String(value) => Value::String(text(value)?),
            Value::Function(name) => Value::Function(text(name)?),
            Value::Namespace(name) => Value::Namespace(text(name)?),
            // Aggregate copying, Rc headers and type metadata still use the
            // reference value representation; this is not universal OOM safety.
            value => value.clone(),
        })
    }
    fn host_elements(&self, value: &Value, span: Span) -> Eval<Vec<Value>> {
        let (storage, start, len) = match value {
            Value::Array(storage) => {
                let len = storage
                    .try_borrow()
                    .map_err(|_| self.error("host Array backing is borrowed", span))?
                    .len();
                (storage.clone(), 0, len)
            }
            Value::Vec(list) => {
                let list = list
                    .inner
                    .try_borrow()
                    .map_err(|_| self.error("host List header is borrowed", span))?;
                (list.storage.clone(), 0, list.len)
            }
            Value::Slice(view) => (view.storage.clone(), view.start, view.len),
            _ => return Err(self.error("host builtin requires a collection", span)),
        };
        let end = start
            .checked_add(len)
            .ok_or_else(|| self.error("host collection range overflow", span))?;
        let data = storage
            .try_borrow()
            .map_err(|_| self.error("host collection backing is borrowed", span))?;
        let data = data
            .get(start..end)
            .ok_or_else(|| self.error("host collection backing range is invalid", span))?;
        let mut values = Vec::new();
        values.try_reserve_exact(data.len()).map_err(|error| {
            self.host_failure(crate::stdlib::host::HostFailure::allocation(error), span)
        })?;
        for value in data {
            values.push(self.host_copy_value(value, span)?);
        }
        Ok(values)
    }
    /// Shared host bridge; not a native helper ABI or evidence that checker/VM
    /// support these exports. Blocking isolation awaits the task runtime.
    fn host_call(
        &mut self,
        call: crate::stdlib::host::call::HostCall,
        args: Vec<CallArg>,
        span: Span,
    ) -> Eval<Value> {
        use crate::stdlib::host::{HostFailure, call::HostCall as H, fs, number, stdio};
        call.contract()
            .check_shape(args.len(), args.iter().any(|arg| arg.mutable), 0)
            .map_err(|error| self.error(error.to_string(), span))?;
        if matches!(
            call,
            H::CollectionAny
                | H::CollectionAll
                | H::CollectionFind
                | H::CollectionFold
                | H::CollectionSorted
        ) {
            return self.standard_collection_call(call, args, span);
        }
        let text = |index: usize| -> Eval<&str> {
            match &args[index].value {
                Value::String(text) => Ok(text),
                _ => Err(self.error("host builtin requires string arguments", span)),
            }
        };
        let result: Result<Value, HostFailure> = match call {
            H::ReadBytes => fs::read_bytes(text(0)?).and_then(|bytes| {
                let mut values = Vec::new();
                values
                    .try_reserve_exact(bytes.len())
                    .map_err(HostFailure::allocation)?;
                values.extend(
                    bytes
                        .into_iter()
                        .map(|byte| integer_value(byte as i64, 8, true)),
                );
                let vector = VectorValue::new(values);
                vector.inner.borrow_mut().element_type = Some(Type::named("uint8"));
                Ok(Value::Vec(vector))
            }),
            H::WriteText => fs::write_text(text(0)?, text(1)?).map(|()| Value::Unit),
            H::WriteBytes => {
                let values = self.host_elements(&args[1].value, span)?;
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(values.len())
                    .map_err(|error| self.host_failure(HostFailure::allocation(error), span))?;
                for value in values {
                    let Value::Integer {
                        value,
                        bits: 8,
                        unsigned: true,
                    } = value
                    else {
                        return Err(self.error("writeBytes requires View[uint8]", span));
                    };
                    bytes.push(
                        u8::try_from(value)
                            .map_err(|_| self.error("byte value is out of uint8 range", span))?,
                    );
                }
                fs::write_bytes(text(0)?, &bytes).map(|()| Value::Unit)
            }
            H::CreateDir => fs::create_dir(text(0)?).map(|()| Value::Unit),
            H::CreateDirAll => fs::create_dir_all(text(0)?).map(|()| Value::Unit),
            H::RemoveFile => fs::remove_file(text(0)?).map(|()| Value::Unit),
            H::RemoveDir => fs::remove_dir(text(0)?).map(|()| Value::Unit),
            H::ReadDir => fs::read_dir(text(0)?).and_then(|names| {
                let mut values = Vec::new();
                values
                    .try_reserve_exact(names.len())
                    .map_err(HostFailure::allocation)?;
                values.extend(names.into_iter().map(Value::String));
                let vector = VectorValue::new(values);
                vector.inner.borrow_mut().element_type = Some(Type::named("string"));
                Ok(Value::Vec(vector))
            }),
            H::ParseInt8 | H::ParseInt16 | H::ParseInt32 | H::ParseInt64 => {
                let crate::stdlib::ResultConstraint::Int { bits, .. } = call.contract().result
                else {
                    unreachable!("signed parsing result")
                };
                number::parse_int(text(0)?, bits).map(|value| integer_value(value, bits, false))
            }
            H::ParseUInt8 | H::ParseUInt16 | H::ParseUInt32 | H::ParseUInt64 => {
                let crate::stdlib::ResultConstraint::Int { bits, .. } = call.contract().result
                else {
                    unreachable!("unsigned parsing result")
                };
                number::parse_uint(text(0)?, bits)
                    .map(|value| integer_value(value as i64, bits, true))
            }
            H::ParseFloat32 => number::parse_float32(text(0)?).map(Value::Float32),
            H::ParseFloat64 => number::parse_float(text(0)?).map(Value::Float),
            H::EnvGet => crate::stdlib::host::environment::get(text(0)?)
                .map(|value| value.map(Value::String).unwrap_or(Value::Null)),
            H::EnvCwd => crate::stdlib::host::environment::cwd().map(Value::String),
            H::EnvArgs => crate::stdlib::host::environment::args().and_then(|names| {
                let mut values = Vec::new();
                values
                    .try_reserve_exact(names.len())
                    .map_err(HostFailure::allocation)?;
                values.extend(names.into_iter().map(Value::String));
                let vector = VectorValue::new(values);
                vector.inner.borrow_mut().element_type = Some(Type::named("string"));
                Ok(Value::Vec(vector))
            }),
            H::UnixMillis => crate::stdlib::host::time::unix_millis().map(Value::Int),
            H::MonotonicMillis => crate::stdlib::host::time::monotonic_millis()
                .map(|value| integer_value(value as i64, 64, true)),
            H::ProcessRun => {
                let values = self.host_elements(&args[1].value, span)?;
                let mut argv = Vec::new();
                argv.try_reserve_exact(values.len())
                    .map_err(|error| self.host_failure(HostFailure::allocation(error), span))?;
                for value in values {
                    let Value::String(value) = value else {
                        return Err(self.error("process.run requires View[string] arguments", span));
                    };
                    argv.push(value);
                }
                crate::stdlib::host::process::run(text(0)?, &argv).map(|output| Value::Struct {
                    name: crate::stdlib::PROCESS_OUTPUT_RECORD.name.into(),
                    fields: BTreeMap::from([
                        (
                            "code".into(),
                            output
                                .code
                                .map(|code| Value::Int(code as i64))
                                .unwrap_or(Value::Null),
                        ),
                        ("success".into(), Value::Bool(output.success)),
                        ("stdout".into(), Value::String(output.stdout)),
                        ("stderr".into(), Value::String(output.stderr)),
                    ]),
                })
            }
            H::Flush => self
                .output
                .flush()
                .map(|()| Value::Unit)
                .map_err(HostFailure::from),
            H::EPrint | H::EPrintln => match args.first() {
                Some(argument) => self
                    .output
                    .write_display(
                        crate::output::OutputStream::Stderr,
                        &argument.value,
                        call == H::EPrintln,
                        None,
                    )
                    .map(|()| Value::Unit)
                    .map_err(HostFailure::from),
                None => Err(HostFailure::Diagnostic("eprint requires a value".into())),
            },
            H::ReadLine => {
                stdio::read_line().map(|value| value.map(Value::String).unwrap_or(Value::Null))
            }
            H::ReadText => stdio::read_text().map(Value::String),
            H::CollectionAny
            | H::CollectionAll
            | H::CollectionFind
            | H::CollectionFold
            | H::CollectionSorted => unreachable!("handled collection host call"),
            H::FormatNumber => {
                let formatted = match &args[0].value {
                    Value::Int(value) => number::format_int(*value),
                    Value::Integer {
                        value,
                        unsigned: true,
                        ..
                    } => number::format_uint(*value as u64),
                    Value::Integer { value, .. } => number::format_int(*value),
                    Value::Float(value) => number::format_float(*value),
                    Value::Float32(value) => number::format_float32(*value),
                    _ => return Err(self.error("num.format requires numeric input", span)),
                };
                formatted.map(Value::String)
            }
        };
        result.map_err(|failure| self.host_failure(failure, span))
    }
    fn standard_collection_call(
        &mut self,
        call: crate::stdlib::HostCall,
        args: Vec<CallArg>,
        span: Span,
    ) -> Eval<Value> {
        use crate::stdlib::HostCall as H;
        use crate::stdlib::host::collection as algorithms;
        let mut values = self.host_elements(&args[0].value, span)?;
        let callback_index = call
            .contract()
            .callback_argument()
            .expect("collection callback index");
        let callback = self.host_copy_value(&args[callback_index].value, span)?;
        if !matches!(
            callback,
            Value::Function(_) | Value::FunctionInstance(_) | Value::Closure(_)
        ) {
            return Err(self.error("collection builtin requires a callable", span));
        }
        let Type::Function(actual) = self.value_type(&callback) else {
            return Err(self.error("collection callable signature is unavailable", span));
        };
        // Call-argument context already checked T when known. Do not infer T
        // again from a snapshot's first value (notably nullable/empty Views).
        let element = actual
            .params
            .last()
            .map(|param| param.ty.clone())
            .unwrap_or(Type::Infer);
        let seed = if call == H::CollectionFold {
            let seed = self.value_type(&args[1].value);
            Some(if self.concrete_type(&seed) {
                seed
            } else {
                actual
                    .params
                    .first()
                    .map(|param| param.ty.clone())
                    .unwrap_or(seed)
            })
        } else {
            None
        };
        let expected = call.contract().parameters[callback_index]
            .callback_hint(&element, seed.as_ref())
            .expect("collection callable contract");
        let Type::Function(expected) = expected else {
            unreachable!("callback function hint")
        };
        if !Self::callable_signature_compatible(&expected, &actual) {
            return Err(self.error("collection callback signature/type/ref mode mismatch", span));
        }
        match call {
            H::CollectionAny => algorithms::any(&values, |value| {
                self.collection_predicate(&callback, &[value], span)
            })
            .map(Value::Bool),
            H::CollectionAll => algorithms::all(&values, |value| {
                self.collection_predicate(&callback, &[value], span)
            })
            .map(Value::Bool),
            H::CollectionFind => {
                let index = algorithms::find_index(&values, |value| {
                    self.collection_predicate(&callback, &[value], span)
                })?;
                Ok(index
                    .map(|index| values.swap_remove(index))
                    .unwrap_or(Value::Null))
            }
            H::CollectionFold => {
                let seed = self.host_copy_value(&args[1].value, span)?;
                let result_type = self.value_type(&seed);
                algorithms::fold(&values, seed, |seed, value| {
                    let mut args = Vec::new();
                    args.try_reserve_exact(2).map_err(|error| {
                        self.host_failure(crate::stdlib::host::HostFailure::allocation(error), span)
                    })?;
                    args.push(CallArg {
                        value: seed,
                        place: None,
                        mutable: false,
                    });
                    args.push(CallArg {
                        value: self.host_copy_value(value, span)?,
                        place: None,
                        mutable: false,
                    });
                    let callback = self.host_copy_value(&callback, span)?;
                    let result = self.call_value(callback, args, span)?;
                    self.coerce(result, &result_type, span)
                })
            }
            H::CollectionSorted => {
                let element = actual
                    .params
                    .first()
                    .map(|param| param.ty.clone())
                    .filter(|ty| self.concrete_type(ty))
                    .or_else(|| values.first().map(|value| self.value_type(value)));
                let mut order = algorithms::sorted_indices(values.len(), |left, right| {
                    self.collection_predicate(&callback, &[&values[left], &values[right]], span)
                })
                .map_err(|failure| match failure {
                    algorithms::SortFailure::Host(failure) => self.host_failure(failure, span),
                    algorithms::SortFailure::Callback(signal) => signal,
                })?;
                algorithms::apply_order(&mut values, &mut order, |value| {
                    std::mem::replace(value, Value::Unit)
                })
                .map_err(|error| self.host_failure(error, span))?;
                let vector = VectorValue::new(values);
                vector.inner.borrow_mut().element_type = element;
                Ok(Value::Vec(vector))
            }
            _ => unreachable!("collection helper opcode"),
        }
    }
    fn collection_predicate(
        &mut self,
        callback: &Value,
        values: &[&Value],
        span: Span,
    ) -> Eval<bool> {
        self.tick(span)?;
        let mut args = Vec::new();
        args.try_reserve_exact(values.len()).map_err(|error| {
            self.host_failure(crate::stdlib::host::HostFailure::allocation(error), span)
        })?;
        for value in values {
            args.push(CallArg {
                value: self.host_copy_value(value, span)?,
                place: None,
                mutable: false,
            });
        }
        let callback = self.host_copy_value(callback, span)?;
        let result = self.call_value(callback, args, span)?;
        match result {
            Value::Bool(result) => Ok(result),
            _ => Err(self.error("collection predicate/comparator must return bool", span)),
        }
    }
    fn host_failure(&self, failure: crate::stdlib::host::HostFailure, span: Span) -> Signal {
        match failure {
            crate::stdlib::host::HostFailure::Business(message) => Signal::Throw(
                Value::Struct {
                    name: "Error".into(),
                    fields: BTreeMap::from([("message".into(), Value::String(message))]),
                },
                span,
            ),
            crate::stdlib::host::HostFailure::Diagnostic(message) => self.error(message, span),
        }
    }
    fn standard_builtin(
        &mut self,
        builtin: crate::stdlib::Builtin,
        args: Vec<CallArg>,
        span: Span,
    ) -> Eval<Value> {
        use crate::stdlib::Builtin as B;
        self.arity(&args, builtin.signature().arity(), span)?;
        let first = &args[0].value;
        let number = |value: &Value| -> Eval<f64> {
            match value {
                Value::Int(i) => Ok(*i as f64),
                Value::Integer {
                    value, unsigned, ..
                } => Ok(if *unsigned {
                    *value as u64 as f64
                } else {
                    *value as f64
                }),
                Value::Float(f) => Ok(*f),
                Value::Float32(f) => Ok(*f as f64),
                _ => Err(self.error("math builtin requires numeric input", span)),
            }
        };
        let text = |index: usize| -> Eval<&str> {
            match &args[index].value {
                Value::String(text) => Ok(text),
                _ => Err(self.error("string builtin requires string arguments", span)),
            }
        };
        Ok(match builtin {
            B::Print | B::Println => {
                let result = self.output.write_display(
                    crate::output::OutputStream::Stdout,
                    first,
                    builtin == B::Println,
                    None,
                );
                if let Err(failure) = result {
                    return Err(self.error(failure.message(), span));
                }
                Value::Unit
            }
            B::Assert => {
                if !matches!(first, Value::Bool(true)) {
                    return Err(self.error("assertion failed", span));
                }
                Value::Unit
            }
            B::AssertEq => {
                if !values_equal(first, &args[1].value, 0) {
                    return Err(self.error(
                        format!(
                            "assert_eq failed: left = {}, right = {}",
                            first, args[1].value
                        ),
                        span,
                    ));
                }
                Value::Unit
            }
            B::Abs => match first {
                Value::Int(i) => Value::Int(i.wrapping_abs()),
                Value::Integer {
                    value,
                    bits,
                    unsigned,
                } => integer_value(
                    if *unsigned {
                        *value
                    } else {
                        value.wrapping_abs()
                    },
                    *bits,
                    *unsigned,
                ),
                Value::Float(f) => Value::Float(f.abs()),
                Value::Float32(f) => Value::Float32(f.abs()),
                _ => return Err(self.error("math.abs requires a number", span)),
            },
            B::Min | B::Max => {
                let second = &args[1].value;
                if !Self::same_storage_type(&self.value_type(first), &self.value_type(second)) {
                    return Err(self.error(
                        "math operands must have exactly the same numeric type",
                        span,
                    ));
                }
                let min = builtin == B::Min;
                match (first, second) {
                    (Value::Float(a), Value::Float(b)) => {
                        Value::Float(if min { a.min(*b) } else { a.max(*b) })
                    }
                    (Value::Float32(a), Value::Float32(b)) => {
                        Value::Float32(if min { a.min(*b) } else { a.max(*b) })
                    }
                    _ => {
                        let (a, _, unsigned) = integer(first).ok_or_else(|| {
                            self.error("math builtin requires numeric input", span)
                        })?;
                        let (b, _, _) = integer(second).ok_or_else(|| {
                            self.error("math builtin requires numeric input", span)
                        })?;
                        let order = if unsigned {
                            (a as u64).cmp(&(b as u64))
                        } else {
                            a.cmp(&b)
                        };
                        if if min { order.is_le() } else { order.is_ge() } {
                            first.clone()
                        } else {
                            second.clone()
                        }
                    }
                }
            }
            B::IsFinite => Value::Bool(number(first)?.is_finite()),
            B::IsNaN => Value::Bool(number(first)?.is_nan()),
            B::Pow => Value::Float(number(first)?.powf(number(&args[1].value)?)),
            B::Atan2 => {
                let y = number(first)?;
                let x = number(&args[1].value)?;
                Value::Float(y.atan2(x))
            }
            B::Sqrt
            | B::Floor
            | B::Ceil
            | B::Round
            | B::Sin
            | B::Cos
            | B::Tan
            | B::Asin
            | B::Acos
            | B::Atan
            | B::Exp
            | B::Log
            | B::Log10
            | B::Log2
            | B::Sinh
            | B::Cosh
            | B::Tanh
            | B::Trunc => {
                let op = crate::stdlib::scalar::FloatUnary::from_builtin(builtin)
                    .expect("unary float builtin");
                Value::Float(op.apply(number(first)?))
            }
            B::Contains | B::StartsWith | B::EndsWith => {
                let op = crate::stdlib::scalar::TextPredicate::from_builtin(builtin)
                    .expect("text predicate builtin");
                Value::Bool(op.apply(text(0)?, text(1)?))
            }
            B::IndexOf => {
                let source = text(0)?;
                let needle = text(1)?;
                let index = if needle.is_empty() {
                    0
                } else {
                    match source.find(needle) {
                        Some(offset) => source[..offset].chars().count() as i64,
                        None => -1,
                    }
                };
                Value::Int(index)
            }
            B::LastIndexOf => {
                let source = text(0)?;
                let needle = text(1)?;
                let index = if needle.is_empty() {
                    source.chars().count() as i64
                } else {
                    match source.rfind(needle) {
                        Some(offset) => source[..offset].chars().count() as i64,
                        None => -1,
                    }
                };
                Value::Int(index)
            }
            B::Trim => Value::String(text(0)?.trim().into()),
            B::TrimStart => Value::String(text(0)?.trim_start().into()),
            B::TrimEnd => Value::String(text(0)?.trim_end().into()),
            B::ToLower => Value::String(text(0)?.to_lowercase()),
            B::ToUpper => Value::String(text(0)?.to_uppercase()),
            B::Replace => Value::String(text(0)?.replace(text(1)?, text(2)?)),
            B::Split => Value::Vec(VectorValue::new(
                text(0)?
                    .split(text(1)?)
                    .map(|s| Value::String(s.into()))
                    .collect(),
            )),
            B::Chars => {
                let source = text(0)?;
                let mut values = Vec::new();
                values
                    .try_reserve_exact(source.chars().count())
                    .map_err(|_| self.error("collection allocation failed", span))?;
                values.extend(source.chars().map(Value::Char));
                let vector = VectorValue::new(values);
                vector.inner.borrow_mut().element_type = Some(Type::named("char"));
                Value::Vec(vector)
            }
            B::Join => {
                let values = first
                    .elements()
                    .ok_or_else(|| self.error("join requires View[string]", span))?;
                let separator = text(1)?;
                let mut joined = String::new();
                for (index, value) in values.iter().enumerate() {
                    let Value::String(part) = value else {
                        return Err(self.error("join requires View[string]", span));
                    };
                    if index != 0 {
                        joined.push_str(separator);
                    }
                    joined.push_str(part);
                }
                Value::String(joined)
            }
        })
    }
    fn length(&self, v: &Value, span: Span) -> Eval<Value> {
        let len = match v {
            Value::Array(s) => s.borrow().len(),
            Value::Vec(v) => v.inner.borrow().len,
            Value::Slice(s) => s.len,
            Value::String(s) => s.chars().count(),
            _ => return Err(self.error("len requires an Array, List, slice, or string", span)),
        };
        i64::try_from(len)
            .map(Value::Int)
            .map_err(|_| self.error("collection length exceeds int range", span))
    }
    fn collection_method(
        &mut self,
        v: Value,
        place: Option<Place>,
        name: &str,
        args: Vec<CallArg>,
        span: Span,
    ) -> Eval<Value> {
        self.no_mut(&args, span)?;
        match name {
            "message" if matches!(&v, Value::Struct { name, .. } if name == "Error") => {
                self.arity(&args, 0, span)?;
                self.field_value(v, "message", span)
            }
            "map" | "filter" => {
                self.arity(&args, 1, span)?;
                let mut callback = args.into_iter().next().unwrap().value;
                if !matches!(
                    callback,
                    Value::Function(_) | Value::FunctionInstance(_) | Value::Closure(_)
                ) {
                    return Err(self.error("map/filter require a function callback", span));
                }
                let values = v
                    .elements()
                    .ok_or_else(|| self.error("map/filter require a List, Array, or View", span))?;
                if let Some(element) =
                    self.element_type(place.as_ref().and_then(|p| p.ty.as_deref()), &v)
                {
                    callback = self.coerce_callable(
                        callback,
                        &FunctionType {
                            params: vec![FunctionParameter {
                                ty: element,
                                mutable: false,
                            }],
                            return_type: Box::new(if name == "filter" {
                                Type::named("bool")
                            } else {
                                Type::Infer
                            }),
                            throws: true,
                        },
                        span,
                    )?;
                }
                let mut result = Vec::new();
                for value in values {
                    self.tick(span)?;
                    if name == "map" {
                        let mapped = self.call_value(
                            callback.clone(),
                            vec![CallArg {
                                value,
                                place: None,
                                mutable: false,
                            }],
                            span,
                        )?;
                        result.push(mapped);
                    } else {
                        let mapped = self.call_value(
                            callback.clone(),
                            vec![CallArg {
                                value: value.clone(),
                                place: None,
                                mutable: false,
                            }],
                            span,
                        )?;
                        if let Value::Bool(keep) = mapped {
                            if keep {
                                result.push(value);
                            }
                        } else {
                            return Err(self.error("filter callback must return bool", span));
                        }
                    }
                }
                let vector = VectorValue::new(result);
                vector.inner.borrow_mut().element_type = if name == "filter" {
                    self.element_type(place.as_ref().and_then(|p| p.ty.as_deref()), &v)
                } else {
                    let (storage, len) = vector.backing();
                    if len == 0 {
                        None
                    } else {
                        storage.borrow().first().map(|v| self.value_type(v))
                    }
                };
                Ok(Value::Vec(vector))
            }
            "len" => {
                self.arity(&args, 0, span)?;
                self.length(&v, span)
            }
            "isEmpty" => {
                self.arity(&args, 0, span)?;
                let len = self.length(&v, span)?;
                Ok(Value::Bool(len == Value::Int(0)))
            }
            "clone" => {
                self.arity(&args, 0, span)?;
                self.deep_clone(&v, &mut BTreeSet::new(), span, 0)
            }
            "push" => {
                self.arity(&args, 1, span)?;

                let Value::Vec(s) = v else {
                    return Err(
                        self.error("push requires List; slices and arrays cannot grow", span)
                    );
                };
                let value = args
                    .into_iter()
                    .next()
                    .ok_or_else(|| self.error("missing push argument", span))?
                    .value;
                let element_ty = s.inner.borrow().element_type.clone().or_else(|| {
                    match place.as_ref().and_then(|p| p.ty.as_deref()) {
                        Some(Type::Named(n, args)) if n == "List" => args.first().cloned(),
                        _ => None,
                    }
                });
                let value = if let Some(ty) = element_ty {
                    self.coerce(value, &ty, span)?
                } else {
                    value
                };
                let (storage, len) = s.backing();
                let capacity = storage.borrow().capacity();
                if len == capacity {
                    let mut data = Vec::new();
                    data.try_reserve(len.saturating_mul(2).max(1))
                        .map_err(|_| self.error("List growth allocation failed", span))?;
                    data.extend(storage.borrow().iter().take(len).map(Value::shallow));
                    data.push(value);
                    let mut state = s.inner.borrow_mut();
                    state.storage = Rc::new(RefCell::new(data));
                    state.len = len + 1;
                } else {
                    let mut data = storage.borrow_mut();
                    if len < data.len() {
                        data[len] = value
                    } else {
                        data.push(value)
                    }
                    s.inner.borrow_mut().len = len + 1;
                }
                Ok(Value::Unit)
            }
            "pop" => {
                self.arity(&args, 0, span)?;

                let Value::Vec(s) = v else {
                    return Err(self.error("pop requires List", span));
                };
                let (storage, len) = s.backing();
                if len == 0 {
                    Ok(Value::Null)
                } else {
                    let value = storage
                        .borrow()
                        .get(len - 1)
                        .cloned()
                        .ok_or_else(|| self.error("invalid List backing", span))?;
                    s.inner.borrow_mut().len = len - 1;
                    Ok(value)
                }
            }
            "get" if matches!(v, Value::Weak(_)) => {
                self.arity(&args, 0, span)?;
                let Value::Weak(weak) = v else { unreachable!() };
                Ok(weak.get())
            }
            "get" => {
                self.arity(&args, 1, span)?;
                let i = self.integer_index(&args[0].value, span)?;
                let len = self.length(&v, span)?.as_int().unwrap_or(0);
                if i as u128 >= len as u128 {
                    Ok(Value::Null)
                } else {
                    self.index(&v, i, span, true)
                }
            }
            _ => Err(self.error(
                format!("method `{}`.`{name}` not implemented", v.type_name()),
                span,
            )),
        }
    }
    fn deep_clone(
        &mut self,
        v: &Value,
        seen: &mut BTreeSet<usize>,
        span: Span,
        depth: usize,
    ) -> Eval<Value> {
        self.tick(span)?;
        if depth >= 48 || self.nesting_units() + depth >= 48 {
            return Err(self.error("clone nesting limit exceeded", span));
        }
        match v {
            Value::Array(s) => {
                let key = Rc::as_ptr(s) as usize;
                if !seen.insert(key) {
                    return Err(
                        self.error("deep clone of cyclic collections not implemented", span)
                    );
                }
                let values = s.borrow().iter().map(Value::shallow).collect::<Vec<_>>();
                let mut result = Vec::with_capacity(values.len());
                for value in values {
                    result.push(self.deep_clone(&value, seen, span, depth + 1)?)
                }
                seen.remove(&key);
                Ok(Value::Array(Rc::new(RefCell::new(result))))
            }
            Value::Vec(v) => {
                let (s, len) = v.backing();
                let key = Rc::as_ptr(&s) as usize;
                if !seen.insert(key) {
                    return Err(
                        self.error("deep clone of cyclic collections not implemented", span)
                    );
                }
                let values = s
                    .borrow()
                    .iter()
                    .take(len)
                    .map(Value::shallow)
                    .collect::<Vec<_>>();
                let mut result = Vec::new();
                for value in values {
                    result.push(self.deep_clone(&value, seen, span, depth + 1)?)
                }
                seen.remove(&key);
                let result = VectorValue::new(result);
                result.inner.borrow_mut().element_type = v.inner.borrow().element_type.clone();
                Ok(Value::Vec(result))
            }
            Value::Slice(s) => {
                let key = Rc::as_ptr(&s.storage) as usize;
                if !seen.insert(key) {
                    return Err(self.error("deep clone of cyclic slices not implemented", span));
                }
                let values = s
                    .storage
                    .borrow()
                    .get(s.start..s.start + s.len)
                    .ok_or_else(|| self.error("slice backing range invalid", span))?
                    .iter()
                    .map(Value::shallow)
                    .collect::<Vec<_>>();
                let mut result = Vec::new();
                for value in values {
                    result.push(self.deep_clone(&value, seen, span, depth + 1)?)
                }
                seen.remove(&key);
                let len = result.len();
                Ok(Value::Slice(SliceValue {
                    storage: Rc::new(RefCell::new(result)),
                    start: 0,
                    len,
                }))
            }
            Value::Struct { name, fields } => {
                let mut result = BTreeMap::new();
                for (n, v) in fields {
                    result.insert(n.clone(), self.deep_clone(v, seen, span, depth + 1)?);
                }
                Ok(Value::Struct {
                    name: name.clone(),
                    fields: result,
                })
            }
            Value::Variant {
                enum_name,
                name,
                values,
            } => {
                let mut result = Vec::new();
                for v in values {
                    result.push(self.deep_clone(v, seen, span, depth + 1)?)
                }
                Ok(Value::Variant {
                    enum_name: enum_name.clone(),
                    name: name.clone(),
                    values: result,
                })
            }
            _ => Ok(v.clone()),
        }
    }
}
