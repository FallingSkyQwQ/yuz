use super::{ir::*, verify};
mod collection;
mod host;
use crate::ast::{BinaryOp, Diagnostic, Span, UnaryOp};
use crate::output::{OutputState, OutputStream};
use std::{
    cell::{Cell, RefCell},
    fmt,
    mem::size_of,
    ops::Deref,
    rc::{Rc, Weak},
};

type Storage = Rc<HeapStorage>;
const RC_HEADER_BYTES: usize = 2 * size_of::<usize>();
// Recycled activation buffers avoid per-call allocation churn, while a bounded
// slot capacity keeps one unusually wide frame from remaining resident.
const FRAME_POOL_LIMIT: usize = 64;
const FRAME_POOL_MAX_REGISTERS: usize = 256;
const ARGUMENT_RETAIN: usize = 64;

/// A shared counter only, not an allocation registry. Receipts keep it alive
/// after execution, including while a returned Value or inspection alias lives.
/// Reusing it across runs shares live-memory observations across those runs.
#[derive(Clone, Debug, Default)]
pub struct MemoryStats {
    counters: Rc<MemoryCounters>,
}
#[derive(Debug, Default)]
struct MemoryCounters {
    live_bytes: Cell<usize>,
    peak_live_bytes: Cell<usize>,
    live_allocations: Cell<usize>,
}
impl MemoryStats {
    pub fn live_bytes(&self) -> usize {
        self.counters.live_bytes.get()
    }
    pub fn peak_live_bytes(&self) -> usize {
        self.counters.peak_live_bytes.get()
    }
    pub fn live_allocations(&self) -> usize {
        self.counters.live_allocations.get()
    }
}

/// One ticket per backing allocation, embedded in its last-owner Rc payload.
/// No cloned tickets, tracing, weak registry or work on element access.
#[derive(Debug)]
struct Receipt {
    counters: Rc<MemoryCounters>,
    bytes: usize,
    heap_limit: Option<usize>,
}
impl Receipt {
    fn reserve(
        stats: &MemoryStats,
        bytes: usize,
        heap_limit: Option<usize>,
        span: Span,
    ) -> Result<Self, Diagnostic> {
        let counters = &stats.counters;
        let live = counters
            .live_bytes
            .get()
            .checked_add(bytes)
            .ok_or_else(|| error("allocation size overflow", span))?;
        check_limit(live, heap_limit, "live heap allocation", span)?;
        let allocations = counters
            .live_allocations
            .get()
            .checked_add(1)
            .ok_or_else(|| error("live allocation count overflow", span))?;
        counters.live_bytes.set(live);
        counters
            .peak_live_bytes
            .set(counters.peak_live_bytes.get().max(live));
        counters.live_allocations.set(allocations);
        Ok(Self {
            counters: Rc::clone(counters),
            bytes,
            heap_limit,
        })
    }
    // try_reserve_exact can provide more capacity than requested. Account for
    // the actual buffer capacity before publishing it; failure drops both.
    fn resize(&mut self, bytes: usize, span: Span) -> Result<(), Diagnostic> {
        let live = self
            .counters
            .live_bytes
            .get()
            .checked_sub(self.bytes)
            .and_then(|n| n.checked_add(bytes))
            .ok_or_else(|| error("allocation size overflow", span))?;
        check_limit(live, self.heap_limit, "live heap allocation", span)?;
        self.counters.live_bytes.set(live);
        self.counters
            .peak_live_bytes
            .set(self.counters.peak_live_bytes.get().max(live));
        self.bytes = bytes;
        Ok(())
    }
}
impl Drop for Receipt {
    fn drop(&mut self) {
        self.counters
            .live_bytes
            .set(self.counters.live_bytes.get() - self.bytes);
        self.counters
            .live_allocations
            .set(self.counters.live_allocations.get() - 1);
    }
}
#[derive(Debug)]
pub struct HeapStorage {
    // Data drops before its receipt, including all nested element owners.
    data: RefCell<Vec<Value>>,
    _receipt: Receipt,
}
impl Deref for HeapStorage {
    type Target = RefCell<Vec<Value>>;
    fn deref(&self) -> &Self::Target {
        &self.data
    }
}

/// Immutable string backing. VM-created strings carry a live allocation
/// receipt; externally constructed native strings remain native-owned.
/// Deref preserves ordinary str inspection and Rc handles remain clonable.
#[derive(Debug)]
pub struct HeapString {
    data: String,
    _receipt: Option<Receipt>,
}
impl HeapString {
    pub fn new(data: impl Into<String>) -> Self {
        Self {
            data: data.into(),
            _receipt: None,
        }
    }
}
impl From<String> for HeapString {
    fn from(data: String) -> Self {
        Self::new(data)
    }
}
impl From<&str> for HeapString {
    fn from(data: &str) -> Self {
        Self::new(data)
    }
}
impl Deref for HeapString {
    type Target = str;
    fn deref(&self) -> &str {
        &self.data
    }
}
impl AsRef<str> for HeapString {
    fn as_ref(&self) -> &str {
        &self.data
    }
}
impl PartialEq for HeapString {
    fn eq(&self, other: &Self) -> bool {
        self.data == other.data
    }
}
impl Eq for HeapString {}
impl PartialOrd for HeapString {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for HeapString {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.data.cmp(&other.data)
    }
}
impl fmt::Display for HeapString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.data)
    }
}

/// A location handle: an immutable projection tree rooted at a shared cell.
/// Cloning a handle is shallow; resolving projections follows current values.
#[derive(Clone, Debug)]
pub struct PlaceValue(Rc<Place>);
#[derive(Debug)]
enum Place {
    Root(Rc<RefCell<Value>>),
    Field { base: PlaceValue, field: u32 },
    Index { base: PlaceValue, index: usize },
}
impl PlaceValue {
    fn root(value: Value) -> Self {
        Self(Rc::new(Place::Root(Rc::new(RefCell::new(value)))))
    }
    fn field(base: PlaceValue, field: u32) -> Self {
        Self(Rc::new(Place::Field { base, field }))
    }
    fn index(base: PlaceValue, index: usize) -> Self {
        Self(Rc::new(Place::Index { base, index }))
    }
    fn same(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

/// Cloning a public value clones handles. Bytecode Copy/arguments/returns/index
/// use a separate, bounded value-copy operation for arrays (slices alias).
#[derive(Clone)]
pub enum Value {
    Unit,
    Null,
    Bool(bool),
    Char(char),
    /// Low `bits` contain the bit pattern; signed values are sign-extended only
    /// when interpreted, compared, cast or formatted.
    Int {
        value: u64,
        bits: u8,
        signed: bool,
    },
    Float32(f32),
    Float64(f64),
    String(Rc<HeapString>),
    /// Standard language error; diagnostics never use this representation.
    Error(Rc<HeapString>),
    Struct(Rc<StructValue>),
    Enum(Rc<EnumValue>),
    List(Rc<HeapList>),
    Array(ArrayValue),
    Slice(Rc<SliceValue>),
    /// Non-owning reference to a List header or View backing range.
    Weak(WeakValue),
    /// Owner/group-bound structured concurrency task handle.
    Task(TaskValue),
    /// Named function, bound method or closure value.
    Function(Rc<CallableValue>),
    /// Compiler-internal storage location handle, never a language value.
    Place(PlaceValue),
}
#[derive(Clone, Debug)]
struct BoundReceiver {
    snapshot: Value,
    place: Option<PlaceValue>,
}
#[derive(Clone, Debug)]
enum CallableKind {
    Named {
        function: FunctionId,
        name: String,
        receiver: Option<BoundReceiver>,
    },
    Closure {
        function: FunctionId,
        captures: Vec<Value>,
    },
}
#[derive(Debug)]
pub struct CallableValue {
    kind: CallableKind,
    signature: CallableType,
    _receipt: Receipt,
}
#[derive(Debug)]
struct StructLayout {
    ty: ValueType,
    name: String,
    fields: Vec<StructField>,
    display_order: Vec<usize>,
}
#[derive(Clone, Debug)]
pub struct StructValue {
    layout: Rc<StructLayout>,
    storage: Storage,
}
#[derive(Debug)]
struct EnumLayout {
    ty: ValueType,
    variants: Vec<EnumVariant>,
}
#[derive(Clone, Debug)]
pub struct EnumValue {
    layout: Rc<EnumLayout>,
    tag: u32,
    storage: Storage,
}
#[derive(Debug)]
pub struct HeapList {
    storage: RefCell<Storage>,
    len: Cell<usize>,
    _receipt: Receipt,
}
#[derive(Clone, Debug)]
pub struct ArrayValue {
    storage: Storage,
}
#[derive(Clone, Debug)]
pub struct SliceValue {
    storage: Storage,
    start: usize,
    len: usize,
}
/// A non-owning managed reference. View references preserve their backing
/// storage and exact range; List references follow their shared header.
/// The metadata lives behind one shared handle so Value slots stay compact.
#[derive(Clone, Debug)]
pub struct WeakValue(Rc<WeakInner>);
#[derive(Debug)]
struct WeakInner {
    target: WeakTarget,
    target_type: ValueType,
}
#[derive(Clone, Debug)]
enum WeakTarget {
    List(Weak<HeapList>),
    View {
        storage: Weak<HeapStorage>,
        start: usize,
        len: usize,
    },
    Closure(Weak<CallableValue>),
}
impl WeakValue {
    fn new(target: WeakTarget, target_type: ValueType) -> Self {
        Self(Rc::new(WeakInner {
            target,
            target_type,
        }))
    }
    #[inline]
    fn target_type(&self) -> &ValueType {
        &self.0.target_type
    }
    pub fn get(&self) -> Value {
        match &self.0.target {
            WeakTarget::List(list) => list.upgrade().map(Value::List),
            WeakTarget::View {
                storage,
                start,
                len,
            } => storage.upgrade().map(|storage| {
                Value::Slice(Rc::new(SliceValue {
                    storage,
                    start: *start,
                    len: *len,
                }))
            }),
            WeakTarget::Closure(closure) => closure.upgrade().map(Value::Function),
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
/// Eagerly completed task cell shared by handle copies. `observed` records a
/// successful `wait()` of the business failure so group/owner exit does not
/// rethrow it; `expired` rejects handles after their owner/group finishes.
#[derive(Clone)]
pub struct TaskValue(Rc<TaskState>);
struct TaskState {
    outcome: RefCell<Option<Result<Value, (Value, Span)>>>,
    observed: Cell<bool>,
    expired: Cell<bool>,
    result_type: ValueType,
    throws: bool,
}
struct TaskGroup {
    tasks: Vec<Rc<TaskState>>,
    finalized: bool,
}
type GroupRef = Rc<RefCell<TaskGroup>>;
fn finish_task_group(group: &GroupRef, cancel: bool) -> Option<(Value, Span)> {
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
        let task_state = &*task;
        if !cancel && failure.is_none() && !task_state.observed.get() && !task_state.expired.get() {
            if let Some(Err((value, span))) = &*task_state.outcome.borrow() {
                failure = Some((value.clone(), *span));
            }
        }
        task_state.expired.set(true);
    }
    failure
}
impl Value {
    pub fn as_int(&self) -> Option<i64> {
        match self {
            Self::Int {
                value,
                bits,
                signed,
            } => Some(if *signed {
                signed_value(*value, *bits)
            } else {
                *value as i64
            }),
            _ => None,
        }
    }
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Int { value, .. } => Some(*value),
            _ => None,
        }
    }
    pub fn as_float(&self) -> Option<f64> {
        match self {
            Self::Float32(v) => Some(*v as f64),
            Self::Float64(v) => Some(*v),
            _ => None,
        }
    }
    /// Read-only inspection handles. Language value copies use the separate VM
    /// copy operation; inspection cannot mutate private field storage.
    pub fn fields(&self) -> Option<Vec<(String, Value)>> {
        let Self::Struct(value) = self else {
            return None;
        };
        let data = value.storage.try_borrow().ok()?;
        Some(
            value
                .layout
                .fields
                .iter()
                .zip(data.iter())
                .map(|(field, value)| (field.name.clone(), value.clone()))
                .collect(),
        )
    }
    /// Stable discriminant and read-only inspection handles; bytecode payload
    /// reads use the VM's value-copy operation rather than these handle clones.
    pub fn variant(&self) -> Option<(u32, Vec<Value>)> {
        let Self::Enum(value) = self else {
            return None;
        };
        Some((value.tag, value.storage.try_borrow().ok()?.to_vec()))
    }
    /// Inspection snapshot of element handles; no backing mutation is exposed.
    pub fn elements(&self) -> Option<Vec<Value>> {
        let (storage, start, len) = collection(self)?;
        let data = storage.try_borrow().ok()?;
        Some(data.get(start..start.checked_add(len)?)?.to_vec())
    }
}
type ValueIdentity = (u8, usize, usize, usize);
fn value_identity(value: &Value) -> Option<ValueIdentity> {
    match value {
        Value::List(list) => Some((0, Rc::as_ptr(list) as usize, 0, 0)),
        Value::Array(array) => Some((1, Rc::as_ptr(&array.storage) as usize, 0, 0)),
        Value::Slice(slice) => Some((
            2,
            Rc::as_ptr(&slice.storage) as usize,
            slice.start,
            slice.len,
        )),
        Value::Struct(structure) => Some((3, Rc::as_ptr(&structure.storage) as usize, 0, 0)),
        Value::Enum(value) => Some((
            4,
            Rc::as_ptr(&value.storage) as usize,
            value.tag as usize,
            0,
        )),
        _ => None,
    }
}
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        values_equal(self, other, 0, &mut std::collections::BTreeSet::new())
    }
}
fn values_equal(
    left: &Value,
    right: &Value,
    depth: usize,
    seen: &mut std::collections::BTreeSet<(ValueIdentity, ValueIdentity)>,
) -> bool {
    if depth > 64 {
        return false;
    }
    if let (Some(a), Some(b)) = (value_identity(left), value_identity(right))
        && !seen.insert((a, b))
    {
        return true;
    }
    match (left, right) {
        (Value::Unit, Value::Unit) | (Value::Null, Value::Null) => true,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Char(a), Value::Char(b)) => a == b,
        (
            Value::Int {
                value: a,
                bits: ab,
                signed: as_,
            },
            Value::Int {
                value: b,
                bits: bb,
                signed: bs,
            },
        ) => a == b && ab == bb && as_ == bs,
        (Value::Float32(a), Value::Float32(b)) => a == b,
        (Value::Float64(a), Value::Float64(b)) => a == b,
        (Value::String(a), Value::String(b)) | (Value::Error(a), Value::Error(b)) => a == b,
        (Value::Enum(a), Value::Enum(b)) => {
            if a.layout.ty != b.layout.ty || a.tag != b.tag {
                return false;
            }
            let (Ok(a_data), Ok(b_data)) = (a.storage.try_borrow(), b.storage.try_borrow()) else {
                return false;
            };
            a_data.len() == b_data.len()
                && a_data
                    .iter()
                    .zip(b_data.iter())
                    .all(|(a, b)| values_equal(a, b, depth + 1, seen))
        }
        (Value::Struct(a), Value::Struct(b)) => {
            if a.layout.ty != b.layout.ty {
                return false;
            }
            let (Ok(a_data), Ok(b_data)) = (a.storage.try_borrow(), b.storage.try_borrow()) else {
                return false;
            };
            a_data.len() == b_data.len()
                && a_data
                    .iter()
                    .zip(b_data.iter())
                    .all(|(a, b)| values_equal(a, b, depth + 1, seen))
        }
        (Value::List(_), Value::List(_))
        | (Value::Array(_), Value::Array(_))
        | (Value::Slice(_), Value::Slice(_)) => {
            let (Some((a, ai, an)), Some((b, bi, bn))) = (collection(left), collection(right))
            else {
                return false;
            };
            if an != bn {
                return false;
            }
            let (Ok(a_data), Ok(b_data)) = (a.try_borrow(), b.try_borrow()) else {
                return false;
            };
            let (Some(a_values), Some(b_values)) = (
                a_data.get(ai..ai.saturating_add(an)),
                b_data.get(bi..bi.saturating_add(bn)),
            ) else {
                return false;
            };
            a_values
                .iter()
                .zip(b_values.iter())
                .all(|(a, b)| values_equal(a, b, depth + 1, seen))
        }
        (Value::Weak(a), Value::Weak(b)) => a == b,
        (Value::Task(a), Value::Task(b)) => Rc::ptr_eq(&a.0, &b.0),
        (Value::Function(a), Value::Function(b)) => match (&a.kind, &b.kind) {
            (CallableKind::Closure { .. }, CallableKind::Closure { .. }) => Rc::ptr_eq(a, b),
            (
                CallableKind::Named {
                    function: fa,
                    receiver: ra,
                    ..
                },
                CallableKind::Named {
                    function: fb,
                    receiver: rb,
                    ..
                },
            ) => {
                fa == fb
                    && match (ra, rb) {
                        (None, None) => true,
                        (Some(a), Some(b)) => {
                            values_equal(&a.snapshot, &b.snapshot, depth + 1, seen)
                        }
                        _ => false,
                    }
            }
            _ => false,
        },
        (Value::Place(a), Value::Place(b)) => a.same(b),
        _ => false,
    }
}
fn format_value_inner(
    value: &Value,
    f: &mut fmt::Formatter<'_>,
    depth: usize,
    seen: &mut std::collections::BTreeSet<ValueIdentity>,
) -> fmt::Result {
    if depth > 64 {
        return f.write_str("<recursive value>");
    }
    let identity = value_identity(value);
    if let Some(identity) = identity
        && !seen.insert(identity)
    {
        return f.write_str("<cycle>");
    }
    let result = match value {
        Value::Unit => f.write_str("()"),
        Value::Null => f.write_str("null"),
        Value::Bool(v) => write!(f, "{v}"),
        Value::Char(v) => write!(f, "{v}"),
        Value::Int {
            value,
            bits,
            signed,
        } => {
            if *signed {
                write!(f, "{}", signed_value(*value, *bits))
            } else {
                write!(f, "{value}")
            }
        }
        Value::Float32(v) => write!(f, "{v}"),
        Value::Float64(v) => write!(f, "{v}"),
        Value::String(v) => f.write_str(v),
        Value::Error(v) => write!(f, "Error {{ message: {v} }}"),
        Value::Enum(value) => {
            let Some(variant) = value.layout.variants.get(value.tag as usize) else {
                return Err(fmt::Error);
            };
            let data = value.storage.try_borrow().map_err(|_| fmt::Error)?;
            if data.len() != variant.payload.len() {
                return Err(fmt::Error);
            }
            f.write_str(&variant.name)?;
            if !data.is_empty() {
                f.write_str("(")?;
                for (index, value) in data.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    format_value_inner(value, f, depth + 1, seen)?;
                }
                f.write_str(")")?;
            }
            Ok(())
        }
        Value::Struct(value) => {
            let data = value.storage.try_borrow().map_err(|_| fmt::Error)?;
            write!(f, "{} {{ ", value.layout.name)?;
            for (i, &index) in value.layout.display_order.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                write!(f, "{}: ", value.layout.fields[index].name)?;
                format_value_inner(data.get(index).ok_or(fmt::Error)?, f, depth + 1, seen)?;
            }
            f.write_str(" }")
        }
        Value::Place(_) => f.write_str("<place>"),
        Value::Weak(_) => f.write_str("<weak>"),
        Value::Task(_) => f.write_str("<task>"),
        Value::Function(value) => match &value.kind {
            CallableKind::Closure { .. } => f.write_str("<closure>"),
            CallableKind::Named { name, .. } => write!(f, "<fn {name}>"),
        },
        Value::List(_) | Value::Array(_) | Value::Slice(_) => {
            let (storage, start, len) = collection(value).ok_or(fmt::Error)?;
            let data = storage.try_borrow().map_err(|_| fmt::Error)?;
            let end = start.checked_add(len).ok_or(fmt::Error)?;
            f.write_str("[")?;
            for (i, v) in data.get(start..end).ok_or(fmt::Error)?.iter().enumerate() {
                if i > 0 {
                    f.write_str(", ")?;
                }
                format_value_inner(v, f, depth + 1, seen)?;
            }
            f.write_str("]")
        }
    };
    if let Some(identity) = identity {
        seen.remove(&identity);
    }
    result
}
impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        format_value_inner(self, f, 0, &mut std::collections::BTreeSet::new())
    }
}
#[derive(Debug, Clone, PartialEq)]
pub struct Execution {
    pub stdout: String,
    pub stderr: String,
    pub value: Value,
    pub steps: u64,
}
/// Optional embedding/test resource policies. None means no artificial quota;
/// overflow, allocation failure, bytecode and storage checks are unconditional.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct ResourceLimits {
    pub heap_bytes: Option<usize>,
    pub collection_elements: Option<usize>,
    pub string_bytes: Option<usize>,
    pub output_bytes: Option<usize>,
    pub live_slots: Option<usize>,
    pub control_records: Option<usize>,
}
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Options {
    /// VM activations live in a fallibly grown vector, not recursive host calls.
    pub call_depth_limit: Option<usize>,
    pub limits: ResourceLimits,
}
/// Optional trusted native implementation of a verified call. `None` must
/// decline before executing callee effects; `Err` is terminal, never replayed.
/// A native implementation reports its work in `executed_steps`, initialized
/// to zero for each call and accumulated saturatingly into the VM step count
/// (callee instructions only: the VM already counted the Call instruction).
/// Native allocations and side effects remain the dispatcher's responsibility.
pub trait NativeDispatcher {
    fn call(
        &mut self,
        module: &Module,
        function: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic>;
    /// Observe an actual VM callee entry, including managed functions which
    /// must never be offered to the native ABI. The module entry is excluded.
    fn on_vm_entry(&mut self, _module: &Module, _function: FunctionId) {}
    /// Offered at a backward jump/branch immediately before the target loop
    /// header executes. `None` means continue in the VM. `Some(value)` means
    /// native execution continued from the target loop header through function
    /// return; the VM must complete the current frame return without replay or
    /// re-running effects. Native work is reported in `executed_steps` and
    /// accumulated saturatingly, including on error.
    fn osr(
        &mut self,
        _module: &Module,
        _function: FunctionId,
        _target: u32,
        _registers: &[Option<Value>],
        _executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        Ok(None)
    }
    /// Notify a native dispatcher of the number of VM frames enclosing the
    /// function it is about to invoke, plus the execution's configured logical
    /// call-depth limit. Built-in LLVM dispatchers use this to enforce the same
    /// limit across native recursive calls. The default implementation is a
    /// no-op for trusted custom dispatchers.
    fn set_vm_depth(&mut self, _base_depth: usize, _call_depth_limit: Option<usize>) {}
    /// Whether this dispatcher's native invocations represent logical VM frames
    /// for the configured call-depth limit. When true the VM performs the
    /// ordinary call-depth check before offering a Call even if it succeeds
    /// natively. Custom dispatchers default to false so existing trusted native
    /// hooks keep their own depth policy.
    fn enforces_call_depth(&self) -> bool {
        false
    }
    /// Whether this dispatcher implements the native managed ABI for
    /// by-value aggregate types (non-generic inline Struct/Enum with native
    /// scalar/String fields/payloads). Trusted custom dispatchers default to
    /// false, preserving the managed-only classification for those types.
    fn supports_aggregate_abi(&self) -> bool {
        false
    }
}

// Count native work even on error; terminal failures must not replay the callee.
fn dispatch_native(
    native: &mut dyn NativeDispatcher,
    module: &Module,
    function: FunctionId,
    args: &[Value],
    steps: &mut u64,
) -> Result<Option<Value>, Diagnostic> {
    let mut executed_steps = 0;
    let result = native.call(module, function, args, &mut executed_steps);
    *steps = steps.saturating_add(executed_steps);
    result
}

// Count native OSR work even on error; terminal failures must not replay.
fn dispatch_osr(
    native: &mut dyn NativeDispatcher,
    module: &Module,
    function: FunctionId,
    target: u32,
    registers: &[Option<Value>],
    steps: &mut u64,
) -> Result<Option<Value>, Diagnostic> {
    let mut executed_steps = 0;
    let result = native.osr(module, function, target, registers, &mut executed_steps);
    *steps = steps.saturating_add(executed_steps);
    result
}

fn try_osr(
    module: &Module,
    dispatcher: &mut Option<&mut dyn NativeDispatcher>,
    frame: &Frame,
    target: u32,
    current_pc: usize,
    steps: &mut u64,
    frame_depth: usize,
    call_depth_limit: Option<usize>,
) -> Result<Option<Value>, Diagnostic> {
    if target as usize > current_pc
        || !frame.controls.is_empty()
        || !frame.task_groups.is_empty()
        || frame.host_operation.is_some()
    {
        return Ok(None);
    }
    let Some(native) = dispatcher.as_deref_mut() else {
        return Ok(None);
    };
    // OSR continues the existing VM frame at depth frame_depth, so its native
    // kernel's base depth is the number of frames enclosing that frame.
    native.set_vm_depth(frame_depth.saturating_sub(1), call_depth_limit);
    dispatch_osr(
        native,
        module,
        frame.function as FunctionId,
        target,
        &frame.registers,
        steps,
    )
}

fn error(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(format!("VM: {}", message.into()), span)
}
fn check_limit(
    value: usize,
    limit: Option<usize>,
    what: &str,
    span: Span,
) -> Result<(), Diagnostic> {
    if let Some(limit) = limit
        && value > limit
    {
        return Err(error(
            format!("{what} exceeds configured limit {limit}"),
            span,
        ));
    }
    Ok(())
}
#[inline]
fn mask(bits: u8) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else if bits == 0 {
        0
    } else {
        (1u64 << bits) - 1
    }
}
#[inline]
fn signed_value(raw: u64, bits: u8) -> i64 {
    if bits >= 64 {
        raw as i64
    } else if bits == 0 {
        0
    } else {
        ((raw << (64 - bits)) as i64) >> (64 - bits)
    }
}
#[inline]
fn int(raw: u64, bits: u8, signed: bool) -> Value {
    Value::Int {
        value: raw & mask(bits),
        bits,
        signed,
    }
}
#[inline]
fn collection(value: &Value) -> Option<(Storage, usize, usize)> {
    match value {
        Value::List(list) => {
            let storage = Rc::clone(&*list.storage.try_borrow().ok()?);
            let len = list.len.get();
            Some((storage, 0, len))
        }
        Value::Array(a) => Some((Rc::clone(&a.storage), 0, a.storage.try_borrow().ok()?.len())),
        Value::Slice(s) => Some((Rc::clone(&s.storage), s.start, s.len)),
        _ => None,
    }
}
#[inline]
fn index(value: &Value, span: Span) -> Result<usize, Diagnostic> {
    let Value::Int {
        value,
        bits,
        signed,
    } = value
    else {
        if matches!(value, Value::Place(_)) {
            return Err(error(
                "index requires integer, not a reference/location",
                span,
            ));
        }
        return Err(error("index is not integer", span));
    };
    if *signed && signed_value(*value, *bits) < 0 {
        return Err(error("negative index or slice bound", span));
    }
    usize::try_from(*value).map_err(|_| error("index exceeds platform range", span))
}
fn value_concrete_type(value: &Value) -> Option<&ValueType> {
    match value {
        Value::Struct(value) => Some(&value.layout.ty),
        Value::Enum(value) => Some(&value.layout.ty),
        _ => None,
    }
}
fn interface_candidate<'a>(
    value: &Value,
    candidates: &'a [InterfaceCandidate],
    span: Span,
) -> Result<&'a InterfaceCandidate, Diagnostic> {
    let Some(concrete) = value_concrete_type(value) else {
        return Err(error(
            "interface dispatch requires a concrete struct or enum value",
            span,
        ));
    };
    candidates
        .iter()
        .find(|candidate| &candidate.concrete == concrete)
        .ok_or_else(|| {
            error(
                "interface dispatch has no matching concrete implementation",
                span,
            )
        })
}
fn coerce_interface_value(
    value: &Value,
    source: &ValueType,
    target: &ValueType,
    budget: &mut Budget,
    span: Span,
) -> Result<Value, Diagnostic> {
    match (source, target) {
        (ValueType::Nullable(source), ValueType::Nullable(target)) => {
            if matches!(value, Value::Null) {
                Ok(Value::Null)
            } else {
                coerce_interface_value(value, source, target, budget, span)
            }
        }
        (source, ValueType::Interface { .. }) if source.is_aggregate() => {
            if matches!(value, Value::Place(_) | Value::Null) {
                return Err(error("interface coercion requires a concrete value", span));
            }
            if value_concrete_type(value) != Some(source) {
                return Err(error("interface coercion source layout mismatch", span));
            }
            budget.copy(value, span)
        }
        (source, ValueType::Error) if source.is_struct() => {
            if matches!(value, Value::Place(_) | Value::Null) {
                return Err(error("Error coercion requires a concrete value", span));
            }
            if value_concrete_type(value) != Some(source) {
                return Err(error("Error coercion source layout mismatch", span));
            }
            budget.copy(value, span)
        }
        _ => Err(error("invalid interface coercion", span)),
    }
}
fn place_handle(value: &Value, operation: &str, span: Span) -> Result<PlaceValue, Diagnostic> {
    match value {
        Value::Place(place) => Ok(place.clone()),
        _ => Err(error(
            format!("{operation} requires a reference/location"),
            span,
        )),
    }
}
/// Read the current value at a location. Intermediate projections follow the
/// current values in parent locations rather than captured snapshots.
fn resolve_place(place: &PlaceValue, span: Span) -> Result<Value, Diagnostic> {
    match &*place.0 {
        Place::Root(cell) => {
            let value = cell
                .try_borrow()
                .map_err(|_| error("location backing is borrowed", span))?;
            Ok((*value).clone())
        }
        Place::Field { base, field } => {
            let base = resolve_place(base, span)?;
            let Value::Struct(structure) = base else {
                return Err(error("field access requires a struct", span));
            };
            let data = structure
                .storage
                .try_borrow()
                .map_err(|_| error("struct backing is borrowed", span))?;
            data.get(*field as usize)
                .cloned()
                .ok_or_else(|| error("struct field index out of bounds", span))
        }
        Place::Index { base, index } => {
            let base = resolve_place(base, span)?;
            let (storage, start, len) =
                collection(&base).ok_or_else(|| error("index base is not collection", span))?;
            if *index >= len {
                return Err(error("index out of bounds", span));
            }
            let data = storage
                .try_borrow()
                .map_err(|_| error("collection backing is borrowed", span))?;
            let offset = start
                .checked_add(*index)
                .ok_or_else(|| error("index offset overflow", span))?;
            data.get(offset)
                .cloned()
                .ok_or_else(|| error("invalid collection backing", span))
        }
    }
}
fn load_place(place: &PlaceValue, budget: &mut Budget, span: Span) -> Result<Value, Diagnostic> {
    match &*place.0 {
        Place::Root(cell) => {
            let value = cell
                .try_borrow()
                .map_err(|_| error("location backing is borrowed", span))?;
            Ok((*value).clone())
        }
        Place::Field { .. } | Place::Index { .. } => {
            let value = resolve_place(place, span)?;
            budget.copy(&value, span)
        }
    }
}
fn store_place(place: &PlaceValue, value: Value, span: Span) -> Result<(), Diagnostic> {
    match &*place.0 {
        Place::Root(cell) => {
            let mut slot = cell
                .try_borrow_mut()
                .map_err(|_| error("location backing is borrowed", span))?;
            *slot = value;
            Ok(())
        }
        Place::Field { base, field } => {
            let base = resolve_place(base, span)?;
            let Value::Struct(structure) = base else {
                return Err(error("store field base is not a struct", span));
            };
            let mut data = structure
                .storage
                .try_borrow_mut()
                .map_err(|_| error("struct backing is borrowed", span))?;
            let slot = data
                .get_mut(*field as usize)
                .ok_or_else(|| error("struct field index out of bounds", span))?;
            *slot = value;
            Ok(())
        }
        Place::Index { base, index } => {
            let base = resolve_place(base, span)?;
            let (storage, start, len) =
                collection(&base).ok_or_else(|| error("store base is not collection", span))?;
            if *index >= len {
                return Err(error("index out of bounds", span));
            }
            let offset = start
                .checked_add(*index)
                .ok_or_else(|| error("index offset overflow", span))?;
            let mut data = storage
                .try_borrow_mut()
                .map_err(|_| error("collection backing is borrowed", span))?;
            let slot = data
                .get_mut(offset)
                .ok_or_else(|| error("invalid collection backing", span))?;
            *slot = value;
            Ok(())
        }
    }
}
fn validate_place_field(base: &PlaceValue, field: u32, span: Span) -> Result<(), Diagnostic> {
    let value = resolve_place(base, span)?;
    let Value::Struct(structure) = value else {
        return Err(error("field access requires a struct", span));
    };
    let data = structure
        .storage
        .try_borrow()
        .map_err(|_| error("struct backing is borrowed", span))?;
    if field as usize >= data.len() {
        return Err(error("struct field index out of bounds", span));
    }
    Ok(())
}
fn validate_place_index(base: &PlaceValue, index: usize, span: Span) -> Result<(), Diagnostic> {
    let value = resolve_place(base, span)?;
    let (_storage, _start, len) =
        collection(&value).ok_or_else(|| error("index base is not collection", span))?;
    if index >= len {
        return Err(error("index out of bounds", span));
    }
    Ok(())
}
struct Budget {
    stats: MemoryStats,
    limits: ResourceLimits,
    definitions: Vec<LayoutDefinition>,
    // Immutable module/type metadata, not language backing allocations.
    layouts: std::collections::BTreeMap<ValueType, Rc<StructLayout>>,
    enum_layouts: std::collections::BTreeMap<ValueType, Rc<EnumLayout>>,
}
impl Budget {
    fn values(&mut self, len: usize, span: Span) -> Result<(Vec<Value>, Receipt), Diagnostic> {
        check_limit(
            len,
            self.limits.collection_elements,
            "collection element count",
            span,
        )?;
        self.field_values(len, span)
    }
    fn field_values(
        &mut self,
        len: usize,
        span: Span,
    ) -> Result<(Vec<Value>, Receipt), Diagnostic> {
        let allocation_bytes = |capacity: usize| {
            capacity
                .checked_mul(size_of::<Value>())
                .and_then(|n| n.checked_add(size_of::<HeapStorage>() + RC_HEADER_BYTES))
                .ok_or_else(|| error("collection allocation overflow", span))
        };
        let mut receipt = Receipt::reserve(
            &self.stats,
            allocation_bytes(len)?,
            self.limits.heap_bytes,
            span,
        )?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(len)
            .map_err(|_| error("collection allocation failed", span))?;
        receipt.resize(allocation_bytes(values.capacity())?, span)?;
        Ok((values, receipt))
    }
    fn struct_definition_parts(
        &self,
        ty: &ValueType,
        span: Span,
    ) -> Result<(String, Vec<StructField>), Diagnostic> {
        match ty {
            ValueType::Struct { name, fields, .. } => Ok((name.clone(), fields.to_vec())),
            ValueType::StructRef { id, name, .. } => match self.definitions.get(*id as usize) {
                Some(LayoutDefinition::Struct {
                    name: entry_name,
                    fields,
                    ..
                }) if entry_name == name => Ok((name.clone(), fields.to_vec())),
                _ => Err(error("invalid struct layout", span)),
            },
            _ => Err(error("invalid struct layout", span)),
        }
    }
    fn enum_definition_variants(
        &self,
        ty: &ValueType,
        span: Span,
    ) -> Result<Vec<EnumVariant>, Diagnostic> {
        match ty {
            ValueType::Enum { variants, .. } => Ok(variants.to_vec()),
            ValueType::EnumRef { id, name, .. } => match self.definitions.get(*id as usize) {
                Some(LayoutDefinition::Enum {
                    name: entry_name,
                    variants,
                    ..
                }) if entry_name == name => Ok(variants.to_vec()),
                _ => Err(error("invalid enum layout", span)),
            },
            _ => Err(error("invalid enum layout", span)),
        }
    }
    fn structure(
        &mut self,
        ty: &ValueType,
        data: Vec<Value>,
        receipt: Receipt,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        let layout = if let Some(layout) = self.layouts.get(ty) {
            Rc::clone(layout)
        } else {
            let (name, fields) = self.struct_definition_parts(ty, span)?;
            let mut display_order = Vec::new();
            display_order
                .try_reserve_exact(fields.len())
                .map_err(|_| error("struct metadata allocation failed", span))?;
            display_order.extend(0..fields.len());
            display_order.sort_unstable_by(|&a, &b| fields[a].name.cmp(&fields[b].name));
            let layout = Rc::new(StructLayout {
                ty: ty.clone(),
                name,
                fields,
                display_order,
            });
            self.layouts.insert(ty.clone(), Rc::clone(&layout));
            layout
        };
        Ok(Value::Struct(Rc::new(StructValue {
            layout,
            storage: Rc::new(HeapStorage {
                data: RefCell::new(data),
                _receipt: receipt,
            }),
        })))
    }
    fn enumeration(
        &mut self,
        ty: &ValueType,
        tag: u32,
        data: Vec<Value>,
        receipt: Receipt,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        let layout = if let Some(layout) = self.enum_layouts.get(ty) {
            Rc::clone(layout)
        } else {
            let variants = self.enum_definition_variants(ty, span)?;
            let layout = Rc::new(EnumLayout {
                ty: ty.clone(),
                variants,
            });
            self.enum_layouts.insert(ty.clone(), Rc::clone(&layout));
            layout
        };
        let variant = layout
            .variants
            .get(tag as usize)
            .ok_or_else(|| error("enum tag out of bounds", span))?;
        if variant.payload.len() != data.len() {
            return Err(error("enum payload count mismatch", span));
        }
        Ok(Value::Enum(Rc::new(EnumValue {
            layout,
            tag,
            storage: Rc::new(HeapStorage {
                data: RefCell::new(data),
                _receipt: receipt,
            }),
        })))
    }
    fn copy_enum(
        &mut self,
        value: &EnumValue,
        deep: bool,
        depth: usize,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        let data = value
            .storage
            .try_borrow()
            .map_err(|_| error("enum backing is borrowed", span))?;
        let (mut values, receipt) = self.field_values(data.len(), span)?;
        for field in data.iter() {
            values.push(if deep {
                self.snapshot(field, true, depth + 1, span)?
            } else {
                self.copy_at(field, span, depth + 1)?
            });
        }
        self.enumeration(&value.layout.ty, value.tag, values, receipt, span)
    }
    fn copy_struct(
        &mut self,
        value: &StructValue,
        deep: bool,
        depth: usize,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        let data = value
            .storage
            .try_borrow()
            .map_err(|_| error("struct backing is borrowed", span))?;
        let (mut values, receipt) = self.field_values(data.len(), span)?;
        for field in data.iter() {
            values.push(if deep {
                self.snapshot(field, true, depth + 1, span)?
            } else {
                self.copy_at(field, span, depth + 1)?
            });
        }
        self.structure(&value.layout.ty, values, receipt, span)
    }
    fn list(&mut self, storage: Storage, span: Span) -> Result<Value, Diagnostic> {
        let receipt = Receipt::reserve(
            &self.stats,
            size_of::<HeapList>() + RC_HEADER_BYTES,
            self.limits.heap_bytes,
            span,
        )?;
        let len = storage
            .try_borrow()
            .map_err(|_| error("List backing is borrowed", span))?
            .len();
        Ok(Value::List(Rc::new(HeapList {
            len: Cell::new(len),
            storage: RefCell::new(storage),
            _receipt: receipt,
        })))
    }
    fn snapshot(
        &mut self,
        value: &Value,
        deep: bool,
        depth: usize,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        if depth > 16 {
            return Err(error("clone nesting limit exceeded", span));
        }
        if let Value::Struct(value) = value {
            return self.copy_struct(value, deep, depth, span);
        }
        if let Value::Enum(value) = value {
            return self.copy_enum(value, deep, depth, span);
        }
        let Some((storage, start, len)) = collection(value) else {
            return self.copy_at(value, span, depth);
        };
        let data = storage
            .try_borrow()
            .map_err(|_| error("collection backing is borrowed", span))?;
        let (mut values, receipt) = self.values(len, span)?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| error("snapshot offset overflow", span))?;
        for value in data
            .get(start..end)
            .ok_or_else(|| error("invalid snapshot backing", span))?
        {
            values.push(if deep {
                self.snapshot(value, true, depth + 1, span)?
            } else {
                self.copy_at(value, span, depth + 1)?
            });
        }
        let storage = Rc::new(HeapStorage {
            data: RefCell::new(values),
            _receipt: receipt,
        });
        if !deep {
            return Ok(Value::Slice(Rc::new(SliceValue {
                storage,
                start: 0,
                len,
            })));
        }
        match value {
            Value::List(_) => self.list(storage, span),
            Value::Array(_) => Ok(Value::Array(ArrayValue { storage })),
            Value::Slice(_) => Ok(Value::Slice(Rc::new(SliceValue {
                storage,
                start: 0,
                len,
            }))),
            _ => unreachable!(),
        }
    }
    fn push(&mut self, list: &HeapList, value: Value, span: Span) -> Result<(), Diagnostic> {
        let storage = Rc::clone(
            &*list
                .storage
                .try_borrow()
                .map_err(|_| error("List header is borrowed", span))?,
        );
        let (len, capacity) = {
            let data = storage
                .try_borrow()
                .map_err(|_| error("List backing is borrowed", span))?;
            (list.len.get(), data.capacity())
        };
        let next_len = len
            .checked_add(1)
            .ok_or_else(|| error("List length overflow", span))?;
        check_limit(
            next_len,
            self.limits.collection_elements,
            "collection element count",
            span,
        )?;
        if len == capacity {
            let capacity = len.checked_mul(2).unwrap_or(next_len).max(next_len);
            let capacity = self
                .limits
                .collection_elements
                .map_or(capacity, |limit| capacity.min(limit));
            let (mut data, receipt) = self.values(capacity, span)?;
            data.extend(
                storage
                    .try_borrow()
                    .map_err(|_| error("List backing is borrowed", span))?
                    .iter()
                    .take(len)
                    .cloned(),
            );
            data.push(value);
            *list
                .storage
                .try_borrow_mut()
                .map_err(|_| error("List header is borrowed", span))? = Rc::new(HeapStorage {
                data: RefCell::new(data),
                _receipt: receipt,
            });
        } else {
            let mut data = storage
                .try_borrow_mut()
                .map_err(|_| error("List backing is borrowed", span))?;
            if len < data.len() {
                data[len] = value;
            } else {
                data.push(value);
            }
        }
        list.len.set(next_len);
        Ok(())
    }
    // Replayable iterators avoid unaccounted intermediate vectors/strings.
    // Size and live-heap checks precede allocation, and the final capacity is
    // charged before the string can be published to bytecode.
    fn string_parts(&mut self, parts: &[&str], span: Span) -> Result<Value, Diagnostic> {
        self.string_fragments(parts.iter().copied(), span)
    }
    fn string_fragments<'a>(
        &mut self,
        parts: impl Iterator<Item = &'a str> + Clone,
        span: Span,
    ) -> Result<Value, Diagnostic> {
        let len = parts
            .clone()
            .try_fold(0usize, |n, part| n.checked_add(part.len()))
            .ok_or_else(|| error("string size overflow", span))?;
        let (mut data, mut receipt) = self.string_buffer(len, span)?;
        for part in parts {
            data.push_str(part);
        }
        receipt.resize(string_allocation_bytes(data.capacity(), span)?, span)?;
        Ok(managed_string(data, receipt))
    }
    fn string_buffer(&mut self, len: usize, span: Span) -> Result<(String, Receipt), Diagnostic> {
        check_limit(len, self.limits.string_bytes, "string byte count", span)?;
        let mut receipt = Receipt::reserve(
            &self.stats,
            string_allocation_bytes(len, span)?,
            self.limits.heap_bytes,
            span,
        )?;
        let mut data = String::new();
        data.try_reserve_exact(len)
            .map_err(|_| error("string allocation failed", span))?;
        receipt.resize(string_allocation_bytes(data.capacity(), span)?, span)?;
        Ok((data, receipt))
    }
    fn string(&mut self, value: &str, span: Span) -> Result<Value, Diagnostic> {
        self.string_parts(&[value], span)
    }
    fn string_case(&mut self, source: &str, lower: bool, span: Span) -> Result<Value, Diagnostic> {
        // Rust str::to_lowercase includes contextual final sigma, unlike a
        // naive char::to_lowercase flat_map. Its mapped length can be checked
        // without allocating (sigma's contextual forms have equal UTF-8 size).
        let len = source
            .chars()
            .try_fold(0usize, |len, c| {
                let mapped = if lower {
                    c.to_lowercase().map(char::len_utf8).sum::<usize>()
                } else {
                    c.to_uppercase().map(char::len_utf8).sum::<usize>()
                };
                len.checked_add(mapped)
            })
            .ok_or_else(|| error("string size overflow", span))?;
        check_limit(len, self.limits.string_bytes, "string byte count", span)?;
        if !lower {
            let (mut data, mut receipt) = self.string_buffer(len, span)?;
            for c in source.chars().flat_map(char::to_uppercase) {
                data.push(c);
            }
            receipt.resize(string_allocation_bytes(data.capacity(), span)?, span)?;
            return Ok(managed_string(data, receipt));
        }
        // Guard the standard-library conversion's geometric buffer capacity
        // before it allocates. This transient charge stays within the existing
        // live-heap limit, then becomes the exact last-owner receipt. Rust's
        // allocation failure policy applies, just as for Rc::new payloads.
        let capacity_bound = source
            .len()
            .max(len)
            .max(8)
            .checked_mul(2)
            .ok_or_else(|| error("string allocation overflow", span))?;
        let mut receipt = Receipt::reserve(
            &self.stats,
            string_allocation_bytes(capacity_bound, span)?,
            self.limits.heap_bytes,
            span,
        )?;
        let data = source.to_lowercase();
        receipt.resize(string_allocation_bytes(data.capacity(), span)?, span)?;
        Ok(managed_string(data, receipt))
    }
    fn split(&mut self, source: &str, separator: &str, span: Span) -> Result<Value, Diagnostic> {
        let parts = source.split(separator);
        let len = parts.clone().try_fold(0usize, |n, _| {
            let len = n
                .checked_add(1)
                .ok_or_else(|| error("split element count overflow", span))?;
            check_limit(
                len,
                self.limits.collection_elements,
                "collection element count",
                span,
            )?;
            Ok::<_, Diagnostic>(len)
        })?;
        let (mut values, receipt) = self.values(len, span)?;
        for part in parts {
            values.push(self.string(part, span)?);
        }
        self.list(
            Rc::new(HeapStorage {
                data: RefCell::new(values),
                _receipt: receipt,
            }),
            span,
        )
    }
    fn chars(&mut self, source: &str, span: Span) -> Result<Value, Diagnostic> {
        let (mut values, receipt) = self.values(source.chars().count(), span)?;
        for character in source.chars() {
            values.push(Value::Char(character));
        }
        self.list(
            Rc::new(HeapStorage {
                data: RefCell::new(values),
                _receipt: receipt,
            }),
            span,
        )
    }
    fn join(&mut self, value: &Value, separator: &str, span: Span) -> Result<Value, Diagnostic> {
        let (storage, start, len) =
            collection(value).ok_or_else(|| error("join requires View[string]", span))?;
        let data = storage
            .try_borrow()
            .map_err(|_| error("collection backing is borrowed", span))?;
        let end = start
            .checked_add(len)
            .ok_or_else(|| error("join offset overflow", span))?;
        let parts = data
            .get(start..end)
            .ok_or_else(|| error("invalid join backing", span))?;
        if parts.iter().any(|v| !matches!(v, Value::String(_))) {
            return Err(error("join requires View[string]", span));
        }
        self.string_fragments(
            parts.iter().enumerate().flat_map(|(index, value)| {
                let Value::String(part) = value else {
                    unreachable!("validated string element")
                };
                [
                    if index == 0 { "" } else { separator },
                    part.as_ref().as_ref(),
                ]
            }),
            span,
        )
    }
    fn callable_receipt(&mut self, extra_bytes: usize, span: Span) -> Result<Receipt, Diagnostic> {
        let bytes = size_of::<CallableValue>()
            .checked_add(extra_bytes)
            .and_then(|n| n.checked_add(RC_HEADER_BYTES))
            .ok_or_else(|| error("callable allocation overflow", span))?;
        Receipt::reserve(&self.stats, bytes, self.limits.heap_bytes, span)
    }
    /// Shallow value snapshot matching the reference evaluator's receiver
    /// read: nested structs are copied while collection backing is shared.
    fn shallow_copy(&mut self, value: &Value, span: Span) -> Result<Value, Diagnostic> {
        self.shallow_copy_at(value, span, 0)
    }
    fn shallow_copy_at(
        &mut self,
        value: &Value,
        span: Span,
        depth: usize,
    ) -> Result<Value, Diagnostic> {
        if depth > 256 {
            return Err(error("clone nesting limit exceeded", span));
        }
        if let Value::Struct(value) = value {
            let data = value
                .storage
                .try_borrow()
                .map_err(|_| error("struct backing is borrowed", span))?;
            let (mut fields, receipt) = self.field_values(data.len(), span)?;
            for field in data.iter() {
                fields.push(self.shallow_copy_at(field, span, depth + 1)?);
            }
            drop(data);
            return self.structure(&value.layout.ty, fields, receipt, span);
        }
        if let Value::Enum(value) = value {
            let data = value
                .storage
                .try_borrow()
                .map_err(|_| error("enum backing is borrowed", span))?;
            let (mut fields, receipt) = self.field_values(data.len(), span)?;
            for field in data.iter() {
                fields.push(self.shallow_copy_at(field, span, depth + 1)?);
            }
            drop(data);
            return self.enumeration(&value.layout.ty, value.tag, fields, receipt, span);
        }
        Ok(value.clone())
    }
    #[inline]
    fn copy(&mut self, value: &Value, span: Span) -> Result<Value, Diagnostic> {
        self.copy_at(value, span, 0)
    }
    fn copy_at(&mut self, value: &Value, span: Span, depth: usize) -> Result<Value, Diagnostic> {
        if depth > 256 {
            return Err(error("clone nesting limit exceeded", span));
        }
        // A location handle copies as a shallow alias; the referenced value is
        // charged by its own root cell and only copied by LoadPlace/reads.
        if let Value::Place(place) = value {
            return Ok(Value::Place(place.clone()));
        }
        if let Value::Struct(value) = value {
            return self.copy_struct(value, false, depth, span);
        }
        if let Value::Enum(value) = value {
            return self.copy_enum(value, false, depth, span);
        }
        if let Value::Array(a) = value {
            let data = a
                .storage
                .try_borrow()
                .map_err(|_| error("array backing is borrowed", span))?;
            let (mut values, receipt) = self.values(data.len(), span)?;
            for v in data.iter() {
                values.push(self.copy_at(v, span, depth + 1)?);
            }
            Ok(Value::Array(ArrayValue {
                storage: Rc::new(HeapStorage {
                    data: RefCell::new(values),
                    _receipt: receipt,
                }),
            }))
        } else {
            Ok(value.clone())
        }
    }
}
// The LLVM JIT runtime wrappers run on the VM's thread and have no extra ABI
// context parameter, so the active execution installs its shared MemoryStats
// and resource limits here for the duration of the run. Native String/List
// allocations then reserve real receipts against the same live-heap/string/
// collection counters and limits as VM allocations, and live bytes stay
// observable after execution returns. Direct Dispatcher calls outside a VM run
// retain a detached default budget (no configured limits).
#[cfg(feature = "llvm-jit")]
thread_local! {
    static NATIVE_BUDGET: RefCell<Option<(MemoryStats, ResourceLimits)>> = const { RefCell::new(None) };
    static NATIVE_FAILURE: RefCell<Option<String>> = const { RefCell::new(None) };
}
#[cfg(feature = "llvm-jit")]
pub(crate) struct NativeBudgetScope {
    previous: Option<(MemoryStats, ResourceLimits)>,
}
#[cfg(feature = "llvm-jit")]
impl NativeBudgetScope {
    pub(crate) fn enter(stats: MemoryStats, limits: ResourceLimits) -> Self {
        let previous = NATIVE_BUDGET.with(|slot| slot.replace(Some((stats, limits))));
        Self { previous }
    }
}
#[cfg(feature = "llvm-jit")]
impl Drop for NativeBudgetScope {
    fn drop(&mut self) {
        let previous = self.previous.take();
        NATIVE_BUDGET.with(|slot| {
            *slot.borrow_mut() = previous;
        });
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn with_native_budget<T>(
    stats: MemoryStats,
    limits: ResourceLimits,
    run: impl FnOnce() -> T,
) -> T {
    let _scope = NativeBudgetScope::enter(stats, limits);
    run()
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn set_native_failure(diagnostic: &Diagnostic) {
    let message = diagnostic
        .message
        .strip_prefix("VM: ")
        .unwrap_or(&diagnostic.message)
        .to_string();
    NATIVE_FAILURE.with(|slot| {
        *slot.borrow_mut() = Some(message);
    });
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn set_native_failure_message(message: &str) {
    NATIVE_FAILURE.with(|slot| {
        *slot.borrow_mut() = Some(message.to_string());
    });
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn clear_native_failure() {
    NATIVE_FAILURE.with(|slot| {
        *slot.borrow_mut() = None;
    });
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn take_native_failure() -> Option<String> {
    NATIVE_FAILURE.with(|slot| slot.borrow_mut().take())
}
#[cfg(feature = "llvm-jit")]
fn native_budget() -> Budget {
    let active = NATIVE_BUDGET.with(|slot| {
        slot.borrow()
            .as_ref()
            .map(|(stats, limits)| (stats.clone(), *limits))
    });
    let (stats, limits) = active.unwrap_or_default();
    Budget {
        stats,
        limits,
        definitions: Vec::new(),
        layouts: Default::default(),
        enum_layouts: Default::default(),
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_new(values: Vec<Value>) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    let (mut data, receipt) = budget.values(values.len(), span)?;
    data.extend(values);
    let storage = Rc::new(HeapStorage {
        data: RefCell::new(data),
        _receipt: receipt,
    });
    budget.list(storage, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_bytes(bytes: &[u8]) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    let text = String::from_utf8_lossy(bytes);
    budget.string(&text, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_part(text: &str) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.string(text, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_concat(a: &str, b: &str) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.string_fragments([a, b].into_iter(), span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_case(source: &str, lower: bool) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.string_case(source, lower, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_replace(
    source: &str,
    from: &str,
    to: &str,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.string_fragments(
        source
            .split(from)
            .enumerate()
            .flat_map(|(index, part)| [if index == 0 { "" } else { to }, part]),
        span,
    )
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_into_raw(value: Value) -> Option<*mut HeapList> {
    match value {
        Value::List(list) => Some(Rc::into_raw(list) as *mut HeapList),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_clone(list: &HeapList) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let storage = Rc::clone(
        &*list
            .storage
            .try_borrow()
            .map_err(|_| error("List header is borrowed", span))?,
    );
    let data = storage
        .try_borrow()
        .map_err(|_| error("List backing is borrowed", span))?;
    let mut budget = native_budget();
    let (mut values, receipt) = budget.values(data.len(), span)?;
    for value in data.iter() {
        values.push(value.clone());
    }
    drop(data);
    let storage = Rc::new(HeapStorage {
        data: RefCell::new(values),
        _receipt: receipt,
    });
    budget.list(storage, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_split(source: &str, separator: &str) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.split(source, separator, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_string_chars(source: &str) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    budget.chars(source, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_join(slice: &SliceValue, separator: &str) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = slice
        .storage
        .try_borrow()
        .map_err(|_| error("collection backing is borrowed", span))?;
    let end = slice
        .start
        .checked_add(slice.len)
        .ok_or_else(|| error("join offset overflow", span))?;
    let parts = data
        .get(slice.start..end)
        .ok_or_else(|| error("invalid join backing", span))?;
    if parts.iter().any(|v| !matches!(v, Value::String(_))) {
        return Err(error("join requires View[string]", span));
    }
    let mut budget = native_budget();
    budget.string_fragments(
        parts.iter().enumerate().flat_map(|(index, value)| {
            let Value::String(part) = value else {
                unreachable!("validated string element")
            };
            [
                if index == 0 { "" } else { separator },
                part.as_ref().as_ref(),
            ]
        }),
        span,
    )
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_ptr(value: &Value) -> Option<*const EnumValue> {
    match value {
        Value::Enum(value) => Some(Rc::as_ptr(value)),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_from_ptr(ptr: *const EnumValue) -> Value {
    Value::Enum(unsafe { Rc::from_raw(ptr) })
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_into_raw(value: Value) -> Option<*mut EnumValue> {
    match value {
        Value::Enum(value) => Some(Rc::into_raw(value) as *mut EnumValue),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_new(
    ty: ValueType,
    tag: u32,
    values: Vec<Value>,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    let (mut data, receipt) = budget.field_values(values.len(), span)?;
    data.extend(values);
    budget.enumeration(&ty, tag, data, receipt, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_clone(value: &EnumValue) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = value
        .storage
        .try_borrow()
        .map_err(|_| error("enum backing is borrowed", span))?;
    let mut budget = native_budget();
    let (mut values, receipt) = budget.field_values(data.len(), span)?;
    for field in data.iter() {
        values.push(field.clone());
    }
    drop(data);
    budget.enumeration(&value.layout.ty, value.tag, values, receipt, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_tag(value: &EnumValue) -> u32 {
    value.tag
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_enum_payload(
    value: &EnumValue,
    tag: u32,
    index: u32,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    if value.tag != tag {
        return Err(error("enum payload tag mismatch", span));
    }
    let data = value
        .storage
        .try_borrow()
        .map_err(|_| error("enum backing is borrowed", span))?;
    data.get(index as usize)
        .cloned()
        .ok_or_else(|| error("enum payload index out of bounds", span))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_ptr(value: &Value) -> Option<*const StructValue> {
    match value {
        Value::Struct(value) => Some(Rc::as_ptr(value)),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_from_ptr(ptr: *const StructValue) -> Value {
    Value::Struct(unsafe { Rc::from_raw(ptr) })
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_into_raw(value: Value) -> Option<*mut StructValue> {
    match value {
        Value::Struct(value) => Some(Rc::into_raw(value) as *mut StructValue),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_new(
    ty: ValueType,
    values: Vec<Value>,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    let (mut data, receipt) = budget.field_values(values.len(), span)?;
    data.extend(values);
    budget.structure(&ty, data, receipt, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_clone(value: &StructValue) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = value
        .storage
        .try_borrow()
        .map_err(|_| error("struct backing is borrowed", span))?;
    let mut budget = native_budget();
    let (mut values, receipt) = budget.field_values(data.len(), span)?;
    for field in data.iter() {
        values.push(field.clone());
    }
    drop(data);
    budget.structure(&value.layout.ty, values, receipt, span)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_get(value: &StructValue, field: usize) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = value
        .storage
        .try_borrow()
        .map_err(|_| error("struct backing is borrowed", span))?;
    data.get(field)
        .cloned()
        .ok_or_else(|| error("struct field index out of bounds", span))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_struct_set(
    value: &StructValue,
    field: usize,
    new_value: Value,
) -> Result<(), Diagnostic> {
    let span = Span::default();
    let mut data = value
        .storage
        .try_borrow_mut()
        .map_err(|_| error("struct backing is borrowed", span))?;
    let slot = data
        .get_mut(field)
        .ok_or_else(|| error("struct field index out of bounds", span))?;
    *slot = new_value;
    Ok(())
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_storage_ptr(value: &Value) -> Option<*const HeapStorage> {
    match value {
        Value::Array(array) => Some(Rc::as_ptr(&array.storage)),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_from_ptr(ptr: *const HeapStorage) -> Value {
    Value::Array(ArrayValue {
        storage: unsafe { Rc::from_raw(ptr) },
    })
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_into_raw(value: Value) -> Option<*mut HeapStorage> {
    match value {
        Value::Array(array) => Some(Rc::into_raw(array.storage) as *mut HeapStorage),
        _ => None,
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_new(values: Vec<Value>) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let mut budget = native_budget();
    let (mut data, receipt) = budget.values(values.len(), span)?;
    data.extend(values);
    Ok(Value::Array(ArrayValue {
        storage: Rc::new(HeapStorage {
            data: RefCell::new(data),
            _receipt: receipt,
        }),
    }))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_len(storage: &HeapStorage) -> usize {
    storage.data.try_borrow().map(|data| data.len()).unwrap_or(0)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_clone(storage: &HeapStorage) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = storage
        .data
        .try_borrow()
        .map_err(|_| error("Array backing is borrowed", span))?;
    let mut budget = native_budget();
    let (mut values, receipt) = budget.values(data.len(), span)?;
    for value in data.iter() {
        values.push(value.clone());
    }
    drop(data);
    Ok(Value::Array(ArrayValue {
        storage: Rc::new(HeapStorage {
            data: RefCell::new(values),
            _receipt: receipt,
        }),
    }))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_get(storage: &HeapStorage, index: usize) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let data = storage
        .data
        .try_borrow()
        .map_err(|_| error("Array backing is borrowed", span))?;
    if index >= data.len() {
        return Err(error("index out of bounds", span));
    }
    data.get(index)
        .cloned()
        .ok_or_else(|| error("invalid Array backing", span))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_array_set(
    storage: &HeapStorage,
    index: usize,
    value: Value,
) -> Result<(), Diagnostic> {
    let span = Span::default();
    let mut data = storage
        .data
        .try_borrow_mut()
        .map_err(|_| error("Array backing is borrowed", span))?;
    let slot = data
        .get_mut(index)
        .ok_or_else(|| error("index out of bounds", span))?;
    *slot = value;
    Ok(())
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_from_array(
    storage: &HeapStorage,
    start: usize,
    end: usize,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let len = native_array_len(storage);
    if start > end || end > len {
        return Err(error("slice bounds out of range", span));
    }
    let pointer = storage as *const HeapStorage;
    unsafe {
        Rc::increment_strong_count(pointer);
        let shared = Rc::from_raw(pointer);
        Ok(Value::Slice(Rc::new(SliceValue {
            storage: shared,
            start,
            len: end - start,
        })))
    }
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_from_array_whole(storage: &HeapStorage) -> Result<Value, Diagnostic> {
    let len = native_array_len(storage);
    native_slice_from_array(storage, 0, len)
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_len(slice: &SliceValue) -> usize {
    slice.len
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_from_list(
    list: &HeapList,
    start: usize,
    end: usize,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let len = list.len.get();
    if start > end || end > len {
        return Err(error("slice bounds out of range", span));
    }
    let storage = Rc::clone(
        &*list
            .storage
            .try_borrow()
            .map_err(|_| error("List header is borrowed", span))?,
    );
    Ok(Value::Slice(Rc::new(SliceValue {
        storage,
        start,
        len: end - start,
    })))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_from_list_whole(list: &HeapList) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let len = list.len.get();
    let storage = Rc::clone(
        &*list
            .storage
            .try_borrow()
            .map_err(|_| error("List header is borrowed", span))?,
    );
    Ok(Value::Slice(Rc::new(SliceValue {
        storage,
        start: 0,
        len,
    })))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_from_slice(
    slice: &SliceValue,
    start: usize,
    end: usize,
) -> Result<Value, Diagnostic> {
    let span = Span::default();
    if start > end || end > slice.len {
        return Err(error("slice bounds out of range", span));
    }
    let new_start = slice
        .start
        .checked_add(start)
        .ok_or_else(|| error("slice offset overflow", span))?;
    Ok(Value::Slice(Rc::new(SliceValue {
        storage: Rc::clone(&slice.storage),
        start: new_start,
        len: end - start,
    })))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_get(slice: &SliceValue, index: usize) -> Result<Value, Diagnostic> {
    let span = Span::default();
    if index >= slice.len {
        return Err(error("index out of bounds", span));
    }
    let offset = slice
        .start
        .checked_add(index)
        .ok_or_else(|| error("index offset overflow", span))?;
    let data = slice
        .storage
        .try_borrow()
        .map_err(|_| error("collection backing is borrowed", span))?;
    data.get(offset)
        .cloned()
        .ok_or_else(|| error("invalid collection backing", span))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_slice_set(
    slice: &SliceValue,
    index: usize,
    value: Value,
) -> Result<(), Diagnostic> {
    let span = Span::default();
    if index >= slice.len {
        return Err(error("index out of bounds", span));
    }
    let offset = slice
        .start
        .checked_add(index)
        .ok_or_else(|| error("index offset overflow", span))?;
    let mut data = slice
        .storage
        .try_borrow_mut()
        .map_err(|_| error("collection backing is borrowed", span))?;
    let slot = data
        .get_mut(offset)
        .ok_or_else(|| error("invalid collection backing", span))?;
    *slot = value;
    Ok(())
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_len(list: &HeapList) -> usize {
    list.len.get()
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_get(list: &HeapList, index: usize) -> Result<Value, Diagnostic> {
    let span = Span::default();
    let storage = Rc::clone(
        &*list
            .storage
            .try_borrow()
            .map_err(|_| error("List header is borrowed", span))?,
    );
    let len = list.len.get();
    if index >= len {
        return Err(error("index out of bounds", span));
    }
    let data = storage
        .try_borrow()
        .map_err(|_| error("List backing is borrowed", span))?;
    data.get(index)
        .cloned()
        .ok_or_else(|| error("invalid List backing", span))
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_set(
    list: &HeapList,
    index: usize,
    value: Value,
) -> Result<(), Diagnostic> {
    let span = Span::default();
    let storage = Rc::clone(
        &*list
            .storage
            .try_borrow()
            .map_err(|_| error("List header is borrowed", span))?,
    );
    let len = list.len.get();
    if index >= len {
        return Err(error("index out of bounds", span));
    }
    let mut data = storage
        .try_borrow_mut()
        .map_err(|_| error("List backing is borrowed", span))?;
    let slot = data
        .get_mut(index)
        .ok_or_else(|| error("invalid List backing", span))?;
    *slot = value;
    Ok(())
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn native_list_push(list: &HeapList, value: Value) -> Result<(), Diagnostic> {
    let mut budget = native_budget();
    budget.push(list, value, Span::default())
}
fn string_allocation_bytes(capacity: usize, span: Span) -> Result<usize, Diagnostic> {
    capacity
        .checked_add(size_of::<HeapString>() + RC_HEADER_BYTES)
        .ok_or_else(|| error("string allocation overflow", span))
}
fn managed_string(data: String, receipt: Receipt) -> Value {
    Value::String(Rc::new(HeapString {
        data,
        _receipt: Some(receipt),
    }))
}
fn standard_builtin(
    builtin: Builtin,
    frame: &Frame,
    args: &[Register],
    budget: &mut Budget,
    span: Span,
) -> Result<Value, Diagnostic> {
    let first = frame.get(args[0], span)?;
    let text = |index: usize| -> Result<&str, Diagnostic> {
        match frame.get(args[index], span)? {
            Value::String(text) => Ok(text),
            _ => Err(error("string builtin requires string arguments", span)),
        }
    };
    Ok(match builtin {
        Builtin::Min | Builtin::Max => {
            let second = frame.get(args[1], span)?;
            let min = builtin == Builtin::Min;
            match (first, second) {
                (Value::Float32(a), Value::Float32(b)) => {
                    Value::Float32(if min { a.min(*b) } else { a.max(*b) })
                }
                (Value::Float64(a), Value::Float64(b)) => {
                    Value::Float64(if min { a.min(*b) } else { a.max(*b) })
                }
                (
                    Value::Int {
                        value: a,
                        bits,
                        signed,
                    },
                    Value::Int { value: b, .. },
                ) => {
                    let order = if *signed {
                        signed_value(*a, *bits).cmp(&signed_value(*b, *bits))
                    } else {
                        a.cmp(b)
                    };
                    if if min { order.is_le() } else { order.is_ge() } {
                        first.clone()
                    } else {
                        second.clone()
                    }
                }
                _ => return Err(error("math builtin requires same numeric type", span)),
            }
        }
        Builtin::IsFinite => Value::Bool(numeric_f64(first, span)?.is_finite()),
        Builtin::IsNaN => Value::Bool(numeric_f64(first, span)?.is_nan()),
        Builtin::Floor
        | Builtin::Ceil
        | Builtin::Round
        | Builtin::Pow
        | Builtin::Sin
        | Builtin::Cos
        | Builtin::Tan
        | Builtin::Asin
        | Builtin::Acos
        | Builtin::Atan
        | Builtin::Atan2
        | Builtin::Exp
        | Builtin::Log
        | Builtin::Log10
        | Builtin::Log2
        | Builtin::Sinh
        | Builtin::Cosh
        | Builtin::Tanh
        | Builtin::Trunc => {
            let x = numeric_f64(first, span)?;
            Value::Float64(match builtin {
                Builtin::Floor => x.floor(),
                Builtin::Ceil => x.ceil(),
                Builtin::Round => x.round(),
                Builtin::Pow => x.powf(numeric_f64(frame.get(args[1], span)?, span)?),
                Builtin::Sin => x.sin(),
                Builtin::Cos => x.cos(),
                Builtin::Tan => x.tan(),
                Builtin::Asin => x.asin(),
                Builtin::Acos => x.acos(),
                Builtin::Atan => x.atan(),
                Builtin::Atan2 => x.atan2(numeric_f64(frame.get(args[1], span)?, span)?),
                Builtin::Exp => x.exp(),
                Builtin::Log => x.ln(),
                Builtin::Log10 => x.log10(),
                Builtin::Log2 => x.log2(),
                Builtin::Sinh => x.sinh(),
                Builtin::Cosh => x.cosh(),
                Builtin::Tanh => x.tanh(),
                Builtin::Trunc => x.trunc(),
                _ => unreachable!(),
            })
        }
        Builtin::Contains => Value::Bool(text(0)?.contains(text(1)?)),
        Builtin::StartsWith => Value::Bool(text(0)?.starts_with(text(1)?)),
        Builtin::EndsWith => Value::Bool(text(0)?.ends_with(text(1)?)),
        Builtin::IndexOf => {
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
            int(index as u64, 64, true)
        }
        Builtin::LastIndexOf => {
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
            int(index as u64, 64, true)
        }
        Builtin::Trim => budget.string(text(0)?.trim(), span)?,
        Builtin::TrimStart => budget.string(text(0)?.trim_start(), span)?,
        Builtin::TrimEnd => budget.string(text(0)?.trim_end(), span)?,
        Builtin::ToLower => budget.string_case(text(0)?, true, span)?,
        Builtin::ToUpper => budget.string_case(text(0)?, false, span)?,
        Builtin::Replace => {
            let (source, from, to) = (text(0)?, text(1)?, text(2)?);
            budget.string_fragments(
                source
                    .split(from)
                    .enumerate()
                    .flat_map(|(index, part)| [if index == 0 { "" } else { to }, part]),
                span,
            )?
        }
        Builtin::Split => budget.split(text(0)?, text(1)?, span)?,
        Builtin::Chars => budget.chars(text(0)?, span)?,
        Builtin::Join => budget.join(first, text(1)?, span)?,
        _ => return Err(error("unexpected standard builtin", span)),
    })
}

// No recursive host calls: cleanup bodies and callees share the instruction
// loop. Saved transfers own snapshots, never source registers.
enum Pending {
    Jump { target: usize, depth: usize },
    Return(Value),
    Throw(Value, Span),
    Diagnostic(Diagnostic),
}
enum Control {
    Scope { start: usize, defers: Vec<usize> },
    TaskOwner { group: GroupRef },
    TaskGroup { group: GroupRef },
    Handler { start: usize },
    Cleanup { saved: Pending },
}
#[derive(Clone)]
enum FrameReturn {
    Entry,
    Register(Register),
    ErrorMessage { dst: Register, span: Span },
    UncaughtError { span: Span },
    HostCallback,
    Task { task: Rc<TaskState> },
}
enum UnwindOutcome {
    Continue,
    Finished(Execution),
    HostCallback(Value),
    UncaughtCustom(Value, Span),
}
fn reserve_control(
    frame: &mut Frame,
    units: usize,
    limit: Option<usize>,
    span: Span,
) -> Result<(), Diagnostic> {
    check_limit(
        units
            .checked_add(1)
            .ok_or_else(|| error("control record count overflow", span))?,
        limit,
        "control record count",
        span,
    )?;
    frame
        .controls
        .try_reserve(1)
        .map_err(|_| error("control allocation failed", span))
}
fn unwind(
    module: &Module,
    frames: &mut Vec<Frame>,
    frame_pool: &mut Vec<Vec<Option<Value>>>,
    live_slots: &mut usize,
    units: &mut usize,
    pending: &mut Option<Pending>,
    steps: u64,
    output: &mut OutputState,
    control_limit: Option<usize>,
) -> Result<UnwindOutcome, Diagnostic> {
    while pending.is_some() {
        let frame = frames.last_mut().expect("unwind has an activation");
        if matches!(
            pending.as_ref(),
            Some(Pending::Throw(..)) | Some(Pending::Diagnostic(_))
        ) {
            // A callback boundary cannot resume; discard its snapshot/results
            // before any enclosing handler or defer observes the unwind.
            frame.host_operation = None;
        }
        let function = &module.functions[frame.function];
        if let Some(Pending::Jump { target, depth }) = pending {
            if frame.controls.len() == *depth {
                frame.pc = *target;
                *pending = None;
                return Ok(UnwindOutcome::Continue);
            }
        }
        if let Some(control) = frame.controls.pop() {
            *units -= 1;
            match control {
                Control::Scope { start, mut defers } => {
                    if let Some(body) = defers.pop() {
                        *units -= 1;
                        let span = function.code[body].span;
                        // Restoring the scope needs no new capacity: it was
                        // just popped. Failed cleanup entry remains bounded,
                        // replaces pending and still drains other records.
                        frame.controls.push(Control::Scope { start, defers });
                        *units += 1;
                        if let Err(d) = reserve_control(frame, *units, control_limit, span) {
                            *pending = Some(Pending::Diagnostic(d));
                            continue;
                        }
                        frame.controls.push(Control::Cleanup {
                            saved: pending.take().unwrap(),
                        });
                        *units += 1;
                        frame.pc = body + 1;
                        return Ok(UnwindOutcome::Continue);
                    }
                    if let Op::ScopeEnter { owned, .. } = &function.code[start].op {
                        for &r in owned.iter().rev() {
                            frame.registers[r as usize] = None;
                        }
                    }
                }
                Control::TaskOwner { group } | Control::TaskGroup { group } => {
                    frame
                        .task_groups
                        .retain(|active| !Rc::ptr_eq(active, &group));
                    let cancel = matches!(
                        pending,
                        Some(Pending::Throw(..)) | Some(Pending::Diagnostic(_))
                    );
                    if let Some((value, span)) = finish_task_group(&group, cancel)
                        && !cancel
                    {
                        *pending = Some(Pending::Throw(value, span));
                    }
                }
                Control::Handler { start } => {
                    if matches!(pending, Some(Pending::Throw(..))) {
                        let Some(Pending::Throw(value, _)) = pending.take() else {
                            unreachable!()
                        };
                        let Op::HandlerEnter { target, error, .. } = function.code[start].op else {
                            unreachable!()
                        };
                        frame.set(error, value, function.code[start].span)?;
                        frame.pc = target as usize;
                        return Ok(UnwindOutcome::Continue);
                    }
                }
                // A failure in cleanup replaces the saved pending transfer.
                // Inner handlers have already had their chance to catch it.
                Control::Cleanup { .. } => {}
            }
            continue;
        }
        let return_target = frame.return_target.clone();
        *live_slots -= frame.registers.len();
        let popped = frames.pop().expect("activation was just borrowed");
        // Recycle only the cleared slot buffer; dropping its values happens at
        // the same unwind point as dropping the frame itself. Keep the pool
        // bounded so deep recursion does not retain unbounded capacities.
        let mut registers = popped.registers;
        registers.clear();
        if frame_pool.len() < FRAME_POOL_LIMIT && registers.capacity() <= FRAME_POOL_MAX_REGISTERS {
            frame_pool.push(registers);
        }
        let mut finished = Some(pending.take().unwrap());
        if let FrameReturn::Task { task } = &return_target {
            match finished.as_ref() {
                Some(Pending::Return(_)) => {
                    let Some(Pending::Return(value)) = finished.take() else {
                        unreachable!("task return checked above")
                    };
                    *task.outcome.borrow_mut() = Some(Ok(value));
                }
                Some(Pending::Throw(..)) => {
                    let Some(Pending::Throw(value, span)) = finished.take() else {
                        unreachable!("task throw checked above")
                    };
                    *task.outcome.borrow_mut() = Some(Err((value, span)));
                }
                _ => {}
            }
        }
        let Some(finished) = finished else {
            return Ok(UnwindOutcome::Continue);
        };
        match finished {
            Pending::Return(value) => match return_target {
                FrameReturn::Register(dst) => {
                    let Some(caller) = frames.last_mut() else {
                        return Err(error("callee has no caller activation", function.span));
                    };
                    caller.set(dst, value, function.span)?;
                    return Ok(UnwindOutcome::Continue);
                }
                FrameReturn::ErrorMessage { dst, span } => {
                    let Value::String(message) = value else {
                        return Err(Diagnostic::new("Error.message() must return string", span));
                    };
                    let Some(caller) = frames.last_mut() else {
                        return Err(error("callee has no caller activation", function.span));
                    };
                    caller.set(dst, Value::String(message), span)?;
                    return Ok(UnwindOutcome::Continue);
                }
                FrameReturn::UncaughtError { span } => {
                    let Value::String(message) = value else {
                        return Err(Diagnostic::new("Error.message() must return string", span));
                    };
                    return Err(Diagnostic::new(format!("uncaught Error: {message}"), span));
                }
                FrameReturn::HostCallback => {
                    return Ok(UnwindOutcome::HostCallback(value));
                }
                FrameReturn::Entry => {
                    let stdout = output.take_stdout();
                    let stderr = output.take_stderr();
                    return Ok(UnwindOutcome::Finished(Execution {
                        stdout,
                        stderr,
                        value,
                        steps,
                    }));
                }
                FrameReturn::Task { .. } => {
                    return Err(error("task frame return was not captured", function.span));
                }
            },
            Pending::Throw(value, span) if frames.is_empty() => {
                if let Value::Error(message) = &value {
                    return Err(Diagnostic::new(format!("uncaught Error: {message}"), span));
                }
                if matches!(&value, Value::Struct(_)) {
                    if let Some(message) = struct_error_message(&value) {
                        return Err(Diagnostic::new(format!("uncaught Error: {message}"), span));
                    }
                    return Ok(UnwindOutcome::UncaughtCustom(value, span));
                }
                return Err(error("invalid thrown value", span));
            }
            Pending::Diagnostic(d) if frames.is_empty() => return Err(d),
            signal @ (Pending::Throw(..) | Pending::Diagnostic(_)) => *pending = Some(signal),
            Pending::Jump { .. } => {
                return Err(error("invalid unwind target depth", function.span));
            }
        }
    }
    Ok(UnwindOutcome::Continue)
}

fn language_error(budget: &mut Budget, parts: &[&str], span: Span) -> Result<Value, Diagnostic> {
    let Value::String(text) = budget.string_parts(parts, span)? else {
        unreachable!()
    };
    Ok(Value::Error(text))
}
fn read_text(
    key: &str,
    resource: bool,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
    budget: &mut Budget,
    span: Span,
) -> Result<Result<Value, Value>, Diagnostic> {
    if resource {
        let Some(bytes) = resources.get(key) else {
            return Ok(Err(language_error(
                budget,
                &["resource `", key, "` not found"],
                span,
            )?));
        };
        check_limit(
            bytes.len(),
            budget.limits.string_bytes,
            "string byte count",
            span,
        )?;
        return match std::str::from_utf8(bytes) {
            Ok(text) => Ok(Ok(budget.string(text, span)?)),
            Err(e) => Ok(Err(language_error(budget, &[&e.to_string()], span)?)),
        };
    }
    use std::io::Read;
    let mut file = match std::fs::File::open(key) {
        Ok(file) => file,
        Err(e) => return Ok(Err(language_error(budget, &[&e.to_string()], span)?)),
    };
    // Read in bounded chunks, not read_to_end/read_to_string. All host buffer
    // capacity is precharged to the same live-string limit before allocation.
    let mut bytes = Vec::<u8>::new();
    let mut receipt = Receipt::reserve(
        &budget.stats,
        string_allocation_bytes(0, span)?,
        budget.limits.heap_bytes,
        span,
    )?;
    let mut chunk = [0u8; 8192];
    loop {
        let count = match file.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => n,
            Err(e) => return Ok(Err(language_error(budget, &[&e.to_string()], span)?)),
        };
        let len = bytes
            .len()
            .checked_add(count)
            .ok_or_else(|| error("string size overflow", span))?;
        check_limit(len, budget.limits.string_bytes, "string byte count", span)?;
        if len > bytes.capacity() {
            // Growth is fallible and precharged; only an explicit policy caps it.
            let capacity = len.max(bytes.capacity().checked_mul(2).unwrap_or(len));
            let capacity = budget
                .limits
                .string_bytes
                .map_or(capacity, |limit| capacity.min(limit));
            receipt.resize(string_allocation_bytes(capacity, span)?, span)?;
            bytes
                .try_reserve_exact(capacity - bytes.len())
                .map_err(|_| error("string allocation failed", span))?;
            receipt.resize(string_allocation_bytes(bytes.capacity(), span)?, span)?;
        }
        bytes.extend_from_slice(&chunk[..count]);
    }
    match String::from_utf8(bytes) {
        Ok(text) => Ok(Ok(managed_string(text, receipt))),
        Err(_) => {
            drop(receipt);
            Ok(Err(language_error(
                budget,
                &["stream did not contain valid UTF-8"],
                span,
            )?))
        }
    }
}

struct Frame {
    function: usize,
    pc: usize,
    registers: Vec<Option<Value>>,
    return_target: FrameReturn,
    controls: Vec<Control>,
    task_groups: Vec<GroupRef>,
    host_operation: Option<collection::HostOperation>,
}
impl Frame {
    fn new(
        function: usize,
        f: &Function,
        args: Vec<Value>,
        return_target: FrameReturn,
        span: Span,
    ) -> Result<Self, Diagnostic> {
        let mut registers = Vec::new();
        registers
            .try_reserve_exact(f.registers.len())
            .map_err(|_| error("register allocation failed", span))?;
        registers.resize_with(f.registers.len(), || None);
        for (slot, value) in registers.iter_mut().zip(args) {
            *slot = Some(value);
        }
        Ok(Self {
            function,
            pc: 0,
            registers,
            return_target,
            controls: Vec::new(),
            task_groups: Vec::new(),
            host_operation: None,
        })
    }
    #[inline]
    fn get(&self, r: Register, span: Span) -> Result<&Value, Diagnostic> {
        self.registers
            .get(r as usize)
            .and_then(Option::as_ref)
            .ok_or_else(|| error("invalid or uninitialized register", span))
    }
    #[inline]
    fn set(&mut self, r: Register, value: Value, span: Span) -> Result<(), Diagnostic> {
        let slot = self
            .registers
            .get_mut(r as usize)
            .ok_or_else(|| error("register out of bounds", span))?;
        *slot = Some(value);
        Ok(())
    }
}
fn struct_error_message(value: &Value) -> Option<Rc<HeapString>> {
    let Value::Struct(structure) = value else {
        return None;
    };
    if structure.layout.name != "Error" {
        return None;
    }
    let index = structure
        .layout
        .fields
        .iter()
        .position(|field| field.name == "message")?;
    let data = structure.storage.try_borrow().ok()?;
    match data.get(index) {
        Some(Value::String(message)) => Some(Rc::clone(message)),
        _ => None,
    }
}
fn update_error_message(
    old: &Value,
    message: &Rc<HeapString>,
    span: Span,
) -> Result<Value, Diagnostic> {
    match old {
        Value::Error(_) => Ok(Value::Error(Rc::clone(message))),
        Value::Struct(structure) => {
            let fields = &structure.layout.fields;
            let index = fields
                .iter()
                .position(|field| field.name == "message")
                .ok_or_else(|| error("unknown field `message`", span))?;
            if fields[index].ty != ValueType::String {
                return Err(error("field `message` requires string", span));
            }
            let mut data = structure
                .storage
                .try_borrow_mut()
                .map_err(|_| error("struct backing is borrowed", span))?;
            let slot = data
                .get_mut(index)
                .ok_or_else(|| error("struct field index out of bounds", span))?;
            *slot = Value::String(Rc::clone(message));
            Ok(old.clone())
        }
        _ => Err(error("message update requires Error", span)),
    }
}
#[allow(clippy::too_many_arguments)]
fn enter_error_message_frame(
    module: &Module,
    frames: &mut Vec<Frame>,
    frame_pool: &mut Vec<Vec<Option<Value>>>,
    budget: &mut Budget,
    options: &Options,
    live_slots: &mut usize,
    value: &Value,
    return_target: FrameReturn,
    span: Span,
) -> Result<FunctionId, Diagnostic> {
    let Value::Struct(structure) = value else {
        return Err(error("custom Error message requires a struct value", span));
    };
    let id = super::verify::error_message_function(module, &structure.layout.ty)
        .ok_or_else(|| error("Error implementation has no message() method", span))?;
    let callee = &module.functions[id as usize];
    if callee.params.len() != 1 || callee.return_type != ValueType::String {
        return Err(error("Error.message() ABI mismatch", span));
    }
    let next_slots = live_slots
        .checked_add(callee.registers.len())
        .ok_or_else(|| error("live register count overflow", span))?;
    check_limit(
        frames
            .len()
            .checked_add(1)
            .ok_or_else(|| error("call depth overflow", span))?,
        options.call_depth_limit,
        "call depth",
        span,
    )?;
    check_limit(
        next_slots,
        options.limits.live_slots,
        "live register count",
        span,
    )?;
    let mut registers = frame_pool.pop().unwrap_or_default();
    registers.clear();
    if registers.capacity() < callee.registers.len() {
        registers
            .try_reserve_exact(callee.registers.len())
            .map_err(|_| error("register allocation failed", span))?;
    }
    let receiver = budget.copy(value, span)?;
    registers.push(Some(Value::Place(PlaceValue::root(receiver))));
    registers.resize_with(callee.registers.len(), || None);
    let next = Frame {
        function: id as usize,
        pc: 0,
        registers,
        return_target,
        controls: Vec::new(),
        task_groups: Vec::new(),
        host_operation: None,
    };
    frames
        .try_reserve(1)
        .map_err(|_| error("call frame allocation failed", span))?;
    frames.push(next);
    *live_slots = next_slots;
    Ok(id)
}
struct Output<'a> {
    text: &'a mut String,
    limit: Option<usize>,
}
impl fmt::Write for Output<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let len = self.text.len().checked_add(s.len()).ok_or(fmt::Error)?;
        if self.limit.is_some_and(|limit| len > limit) {
            return Err(fmt::Error);
        }
        self.text.try_reserve(s.len()).map_err(|_| fmt::Error)?;
        self.text.push_str(s);
        Ok(())
    }
}

fn function_display_name(name: &str) -> String {
    // Context specialization appends "${...}" (a debug-printed type map).
    // Module flattening uses "$yuz$..." names which must remain intact.
    match name.rfind("${") {
        Some(index) => name[..index].to_owned(),
        None => name.to_owned(),
    }
}
fn callable_parameter_matches(param: &super::ir::Parameter, expected: &CallableParameter) -> bool {
    if expected.mutable {
        param.mutable && param.ty == ValueType::Place(Box::new(expected.ty.clone()))
    } else {
        !param.mutable && param.ty == expected.ty
    }
}
#[allow(clippy::too_many_arguments)]
fn enter_callable_frame(
    module: &Module,
    frames: &mut Vec<Frame>,
    frame_pool: &mut Vec<Vec<Option<Value>>>,
    budget: &mut Budget,
    options: &Options,
    live_slots: &mut usize,
    dst: Register,
    callee_register: Register,
    args: &[Register],
    span: Span,
) -> Result<FunctionId, Diagnostic> {
    let callable = {
        let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
        match caller.get(callee_register, span)? {
            Value::Function(value) => Rc::clone(value),
            _ => return Err(error("attempted to call a non-function value", span)),
        }
    };
    let caller_function = &module.functions[frames.last().expect("caller frame").function];
    let expected = match &caller_function.registers[callee_register as usize] {
        ValueType::Function(signature) => signature.clone(),
        _ => return Err(error("indirect call source is not callable", span)),
    };
    if !super::ir::callable_compatible(&callable.signature, &expected) {
        return Err(error("callable signature mismatch", span));
    }
    let explicit = expected.params.len();
    if args.len() != explicit {
        return Err(error("callable argument count mismatch", span));
    }
    let (id, receiver, captures): (FunctionId, Option<&BoundReceiver>, Option<&Vec<Value>>) =
        match &callable.kind {
            CallableKind::Named {
                function, receiver, ..
            } => (*function, receiver.as_ref(), None),
            CallableKind::Closure { function, captures } => (*function, None, Some(captures)),
        };
    let callee = module
        .functions
        .get(id as usize)
        .ok_or_else(|| error("callable function ID out of bounds", span))?;
    let offset = usize::from(receiver.is_some());
    let capture_count = captures.map_or(0, |values| values.len());
    if callee.params.len() != offset + explicit + capture_count {
        return Err(error("callable parameter ABI mismatch", span));
    }
    for (index, parameter) in expected.params.iter().enumerate() {
        if !callable_parameter_matches(&callee.params[offset + index], parameter) {
            return Err(error("callable parameter ABI mismatch", span));
        }
    }
    let next_slots = live_slots
        .checked_add(callee.registers.len())
        .ok_or_else(|| error("live register count overflow", span))?;
    check_limit(
        frames
            .len()
            .checked_add(1)
            .ok_or_else(|| error("call depth overflow", span))?,
        options.call_depth_limit,
        "call depth",
        span,
    )?;
    check_limit(
        next_slots,
        options.limits.live_slots,
        "live register count",
        span,
    )?;
    let mut registers = frame_pool.pop().unwrap_or_default();
    registers.clear();
    if registers.capacity() < callee.registers.len() {
        registers
            .try_reserve_exact(callee.registers.len())
            .map_err(|_| error("register allocation failed", span))?;
    }
    let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
    if let Some(receiver) = receiver {
        let value = match &receiver.place {
            Some(place) => Value::Place(place.clone()),
            None => {
                let copied = budget.copy(&receiver.snapshot, span)?;
                Value::Place(PlaceValue::root(copied))
            }
        };
        registers.push(Some(value));
    }
    for (index, argument) in args.iter().enumerate() {
        let value = budget.copy(caller.get(*argument, span)?, span)?;
        let parameter = &callee.params[offset + index];
        match (&parameter.ty, &value) {
            (ValueType::Place(_), Value::Place(_)) => {}
            (ValueType::Place(_), _) => {
                return Err(error(
                    "mutable callable argument requires a location handle",
                    span,
                ));
            }
            (_, Value::Place(_)) => {
                return Err(error("callable value argument is a location handle", span));
            }
            _ => {}
        }
        registers.push(Some(value));
    }
    if let Some(captures) = captures {
        for capture in captures {
            let value = budget.copy(capture, span)?;
            if !matches!(&value, Value::Place(_)) {
                return Err(error("closure capture is not a location", span));
            }
            registers.push(Some(value));
        }
    }
    registers.resize_with(callee.registers.len(), || None);
    let next = Frame {
        function: id as usize,
        pc: 0,
        registers,
        return_target: FrameReturn::Register(dst),
        controls: Vec::new(),
        task_groups: Vec::new(),
        host_operation: None,
    };
    frames
        .try_reserve(1)
        .map_err(|_| error("call frame allocation failed", span))?;
    frames.push(next);
    *live_slots = next_slots;
    Ok(id)
}

#[allow(clippy::too_many_arguments)]
fn enter_callback_frame(
    module: &Module,
    frames: &mut Vec<Frame>,
    frame_pool: &mut Vec<Vec<Option<Value>>>,
    budget: &mut Budget,
    options: &Options,
    live_slots: &mut usize,
    callable: Rc<CallableValue>,
    expected: CallableType,
    args: collection::CallbackArgs,
    span: Span,
) -> Result<(), Diagnostic> {
    if !super::ir::callable_compatible(&callable.signature, &expected) {
        return Err(error(
            "collection callback signature/type/ref mode mismatch",
            span,
        ));
    }
    let explicit = expected.params.len();
    if explicit != 1 + usize::from(args.second.is_some()) {
        return Err(error("collection callback argument count mismatch", span));
    }
    if expected.params.iter().any(|parameter| parameter.mutable) {
        return Err(error("collection callback requires value parameters", span));
    }
    let (id, receiver, captures): (FunctionId, Option<&BoundReceiver>, Option<&Vec<Value>>) =
        match &callable.kind {
            CallableKind::Named {
                function, receiver, ..
            } => (*function, receiver.as_ref(), None),
            CallableKind::Closure { function, captures } => (*function, None, Some(captures)),
        };
    let callee = module
        .functions
        .get(id as usize)
        .ok_or_else(|| error("callback function ID out of bounds", span))?;
    let offset = usize::from(receiver.is_some());
    let capture_count = captures.map_or(0, |values| values.len());
    if callee.params.len() != offset + explicit + capture_count {
        return Err(error("callback parameter ABI mismatch", span));
    }
    if callee.params.len() > callee.registers.len() {
        return Err(error("callback register ABI mismatch", span));
    }
    for (index, parameter) in expected.params.iter().enumerate() {
        if !callable_parameter_matches(&callee.params[offset + index], parameter) {
            return Err(error("callback parameter ABI mismatch", span));
        }
    }
    let next_slots = live_slots
        .checked_add(callee.registers.len())
        .ok_or_else(|| error("live register count overflow", span))?;
    check_limit(
        frames
            .len()
            .checked_add(1)
            .ok_or_else(|| error("call depth overflow", span))?,
        options.call_depth_limit,
        "call depth",
        span,
    )?;
    check_limit(
        next_slots,
        options.limits.live_slots,
        "live register count",
        span,
    )?;
    let mut registers = frame_pool.pop().unwrap_or_default();
    registers.clear();
    if registers.capacity() < callee.registers.len() {
        registers
            .try_reserve_exact(callee.registers.len())
            .map_err(|_| error("register allocation failed", span))?;
    }
    if let Some(receiver) = receiver {
        let value = match &receiver.place {
            Some(place) => Value::Place(place.clone()),
            None => {
                let copied = budget.copy(&receiver.snapshot, span)?;
                Value::Place(PlaceValue::root(copied))
            }
        };
        registers.push(Some(value));
    }
    let mut values = [Some(args.first), args.second];
    for value in values.iter_mut() {
        let Some(value) = value.take() else {
            break;
        };
        if matches!(value, Value::Place(_)) {
            return Err(error("callback value argument is a location handle", span));
        }
        registers.push(Some(value));
    }
    if let Some(captures) = captures {
        for capture in captures {
            let value = budget.copy(capture, span)?;
            if !matches!(&value, Value::Place(_)) {
                return Err(error("closure capture is not a location", span));
            }
            registers.push(Some(value));
        }
    }
    registers.resize_with(callee.registers.len(), || None);
    let next = Frame {
        function: id as usize,
        pc: 0,
        registers,
        return_target: FrameReturn::HostCallback,
        controls: Vec::new(),
        task_groups: Vec::new(),
        host_operation: None,
    };
    frames
        .try_reserve(1)
        .map_err(|_| error("call frame allocation failed", span))?;
    frames.push(next);
    *live_slots = next_slots;
    Ok(())
}
fn drive_host_operation(
    module: &Module,
    frames: &mut Vec<Frame>,
    frame_pool: &mut Vec<Vec<Option<Value>>>,
    budget: &mut Budget,
    options: &Options,
    live_slots: &mut usize,
    incoming: Option<Value>,
) -> Result<(), Diagnostic> {
    let mut operation = frames
        .last_mut()
        .ok_or_else(|| error("missing host callback owner frame", Span::default()))?
        .host_operation
        .take()
        .ok_or_else(|| error("missing host callback operation", Span::default()))?;
    let span = operation.span;
    let step = operation.advance(incoming, budget)?;
    match step {
        collection::CallbackStep::Done(value) => {
            let dst = operation.dst;
            drop(operation);
            frames
                .last_mut()
                .ok_or_else(|| error("missing host callback owner frame", span))?
                .set(dst, value, span)?;
            Ok(())
        }
        collection::CallbackStep::Call(args) => {
            let callable = match &operation.callback {
                Value::Function(callable) => Rc::clone(callable),
                _ => return Err(error("collection builtin requires a callable", span)),
            };
            let expected = operation.expected.clone();
            frames
                .last_mut()
                .ok_or_else(|| error("missing host callback owner frame", span))?
                .host_operation = Some(operation);
            if let Err(diagnostic) = enter_callback_frame(
                module, frames, frame_pool, budget, options, live_slots, callable, expected, args,
                span,
            ) {
                if let Some(frame) = frames.last_mut() {
                    frame.host_operation = None;
                }
                return Err(diagnostic);
            }
            Ok(())
        }
    }
}

pub fn execute(module: &Module) -> Result<Execution, Diagnostic> {
    execute_with_options(module, &Options::default())
}
/// Verifies the whole module first; no fallback can replay earlier effects.
pub fn execute_with_options(module: &Module, options: &Options) -> Result<Execution, Diagnostic> {
    execute_inner(
        module,
        options,
        None,
        MemoryStats::default(),
        &Default::default(),
    )
}
/// Offers verified Call operations (not entry) to a native implementation.
/// Invalid native results and native errors abort without VM replay.
pub fn execute_with_native(
    module: &Module,
    options: &Options,
    dispatcher: &mut dyn NativeDispatcher,
) -> Result<Execution, Diagnostic> {
    execute_inner(
        module,
        options,
        Some(dispatcher),
        MemoryStats::default(),
        &Default::default(),
    )
}
/// Separate observability API: Options and Execution remain unchanged.
/// Counters include VM List headers and collection/string payloads, their actual buffer capacities and
/// Rc headers, not module constants, register/frame vectors, stdout, allocator
/// metadata or trusted native-owned allocations. Errors release partial work.
pub fn execute_with_memory_stats(
    module: &Module,
    options: &Options,
    stats: &MemoryStats,
) -> Result<Execution, Diagnostic> {
    execute_inner(module, options, None, stats.clone(), &Default::default())
}
pub fn execute_with_native_and_memory_stats(
    module: &Module,
    options: &Options,
    dispatcher: &mut dyn NativeDispatcher,
    stats: &MemoryStats,
) -> Result<Execution, Diagnostic> {
    execute_inner(
        module,
        options,
        Some(dispatcher),
        stats.clone(),
        &Default::default(),
    )
}
pub fn execute_with_resources(
    module: &Module,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    execute_with_options_and_resources(module, &Options::default(), resources)
}
pub fn execute_with_options_and_resources(
    module: &Module,
    options: &Options,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    execute_inner(module, options, None, MemoryStats::default(), resources)
}
pub fn execute_with_native_and_resources(
    module: &Module,
    options: &Options,
    dispatcher: &mut dyn NativeDispatcher,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    execute_inner(
        module,
        options,
        Some(dispatcher),
        MemoryStats::default(),
        resources,
    )
}
pub fn execute_with_resources_and_memory_stats(
    module: &Module,
    options: &Options,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
    stats: &MemoryStats,
) -> Result<Execution, Diagnostic> {
    execute_inner(module, options, None, stats.clone(), resources)
}
fn native_struct_type(ty: &ValueType) -> bool {
    let ValueType::Struct {
        arguments, fields, ..
    } = ty
    else {
        return false;
    };
    arguments.is_empty()
        && fields.iter().all(|field| {
            matches!(
                field.ty,
                ValueType::Unit
                    | ValueType::Bool
                    | ValueType::Char
                    | ValueType::Int { .. }
                    | ValueType::Float { .. }
                    | ValueType::String
            )
        })
}
fn native_enum_type(ty: &ValueType) -> bool {
    let ValueType::Enum {
        arguments, variants, ..
    } = ty
    else {
        return false;
    };
    arguments.is_empty()
        && variants.iter().all(|variant| {
            variant.payload.iter().all(|payload| {
                matches!(
                    payload,
                    ValueType::Unit
                        | ValueType::Bool
                        | ValueType::Char
                        | ValueType::Int { .. }
                        | ValueType::Float { .. }
                        | ValueType::String
                )
            })
        })
}
fn contains_aggregate(ty: &ValueType, native_aggregates: bool) -> bool {
    match ty {
        ValueType::Struct { .. }
            if native_aggregates && native_struct_type(ty) =>
        {
            false
        }
        ValueType::Enum { .. } if native_aggregates && native_enum_type(ty) => false,
        ValueType::Struct { .. }
        | ValueType::StructRef { .. }
        | ValueType::Enum { .. }
        | ValueType::EnumRef { .. }
        | ValueType::Error
        | ValueType::Interface { .. }
        | ValueType::Weak { .. }
        | ValueType::Task { .. }
        | ValueType::Function(_)
        | ValueType::Place(_) => true,
        ValueType::Nullable(t)
        | ValueType::Array { element: t, .. }
        | ValueType::List { element: t }
        | ValueType::Slice { element: t } => contains_aggregate(t, native_aggregates),
        _ => false,
    }
}
fn execute_inner(
    module: &Module,
    options: &Options,
    mut dispatcher: Option<&mut dyn NativeDispatcher>,
    stats: MemoryStats,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    #[cfg(feature = "llvm-jit")]
    let _native_budget_scope = NativeBudgetScope::enter(stats.clone(), options.limits);
    verify::verify(module)?;
    // Retain only compact target depths, not full verifier CFG/context matrices.
    // Functions without outward transfers never consult the table.
    let depths: Vec<Vec<u8>> = module
        .functions
        .iter()
        .map(|f| -> Result<Vec<u8>, Diagnostic> {
            if !f
                .code
                .iter()
                .any(|instruction| matches!(instruction.op, Op::Transfer { .. }))
            {
                return Ok(Vec::new());
            }
            super::control::analyze(module, f)?
                .contexts
                .iter()
                .map(|context| {
                    u8::try_from(context.len()).map_err(|_| error("control depth overflow", f.span))
                })
                .collect()
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;
    let native_aggregates = dispatcher
        .as_deref()
        .is_some_and(|native| native.supports_aggregate_abi());
    let managed = module
        .functions
        .iter()
        .map(|f| {
            f.registers
                .iter()
                .any(|ty| contains_aggregate(ty, native_aggregates))
                || contains_aggregate(&f.return_type, native_aggregates)
                || f.code.iter().any(|i| {
                    matches!(
                        i.op,
                        Op::Throws
                            | Op::Method
                            | Op::MethodCall { .. }
                            | Op::Panic { .. }
                            | Op::ErrorNew { .. }
                            | Op::ErrorMessage { .. }
                            | Op::ErrorMessageUpdate { .. }
                            | Op::Throw { .. }
                            | Op::ReadText { .. }
                            | Op::HostCall { .. }
                            | Op::ScopeEnter { .. }
                            | Op::ScopeExit
                            | Op::TaskGroupEnter { .. }
                            | Op::TaskGroupExit { .. }
                            | Op::HandlerEnter { .. }
                            | Op::HandlerExit
                            | Op::Defer { .. }
                            | Op::CleanupEnd
                            | Op::Transfer { .. }
                            | Op::PlaceNew { .. }
                            | Op::LoadPlace { .. }
                            | Op::StorePlace { .. }
                            | Op::PlaceField { .. }
                            | Op::PlaceIndex { .. }
                            | Op::WeakNew { .. }
                            | Op::WeakGet { .. }
                            | Op::Closure { .. }
                            | Op::MakeFunction { .. }
                            | Op::BindMethod { .. }
                            | Op::MakeClosure { .. }
                            | Op::TaskSpawn { .. }
                            | Op::TaskWait { .. }
                            | Op::CoerceCallable { .. }
                            | Op::CoerceInterface { .. }
                            | Op::CoerceInterfaceCollection { .. }
                            | Op::CallValue { .. }
                            | Op::InterfaceCall { .. }
                            | Op::BindInterfaceMethod { .. }
                            | Op::CollectionMap { .. }
                            | Op::CollectionFilter { .. }
                    )
                })
        })
        .collect::<Vec<_>>();
    let entry = module.entry as usize;
    let span = module.functions[entry].span;
    if options.call_depth_limit == Some(0) {
        return Err(error("call depth limit reached before entry", span));
    }
    let mut live_slots = module.functions[entry].registers.len();
    check_limit(
        live_slots,
        options.limits.live_slots,
        "live register count",
        span,
    )?;
    let mut frames = Vec::new();
    frames
        .try_reserve(1)
        .map_err(|_| error("call frame allocation failed", span))?;
    frames.push(Frame::new(
        entry,
        &module.functions[entry],
        vec![],
        FrameReturn::Entry,
        span,
    )?);
    let mut budget = Budget {
        stats,
        limits: options.limits,
        definitions: module.layouts.clone(),
        layouts: Default::default(),
        enum_layouts: Default::default(),
    };
    let mut output = OutputState::new();
    let mut steps = 0u64;
    let mut pending = None;
    let mut control_units = 0usize;
    let mut host_arguments: Vec<Value> = Vec::new();
    let mut native_arguments: Vec<Value> = Vec::new();
    let mut frame_pool: Vec<Vec<Option<Value>>> = Vec::new();
    loop {
        if pending.is_some() {
            match unwind(
                module,
                &mut frames,
                &mut frame_pool,
                &mut live_slots,
                &mut control_units,
                &mut pending,
                steps,
                &mut output,
                options.limits.control_records,
            )? {
                UnwindOutcome::Continue => {}
                UnwindOutcome::Finished(result) => return Ok(result),
                UnwindOutcome::HostCallback(value) => {
                    if let Err(diagnostic) = drive_host_operation(
                        module,
                        &mut frames,
                        &mut frame_pool,
                        &mut budget,
                        options,
                        &mut live_slots,
                        Some(value),
                    ) {
                        pending = Some(Pending::Diagnostic(diagnostic));
                    }
                }
                UnwindOutcome::UncaughtCustom(value, failure_span) => {
                    match enter_error_message_frame(
                        module,
                        &mut frames,
                        &mut frame_pool,
                        &mut budget,
                        options,
                        &mut live_slots,
                        &value,
                        FrameReturn::UncaughtError { span: failure_span },
                        failure_span,
                    ) {
                        Ok(entered) => {
                            if let Some(native) = dispatcher.as_deref_mut() {
                                native.on_vm_entry(module, entered);
                            }
                        }
                        Err(diagnostic) => return Err(diagnostic),
                    }
                }
            }
            if pending.is_some() {
                continue;
            }
        }
        let result = (|| -> Result<(), Diagnostic> {
            let frame_depth = frames.len();
            let frame = frames
                .last_mut()
                .ok_or_else(|| error("missing call frame", span))?;
            let function = &module.functions[frame.function];
            let instruction = function
                .code
                .get(frame.pc)
                .ok_or_else(|| error("execution fell off code", function.span))?;
            let span = instruction.span;
            steps = steps.saturating_add(1);
            frame.pc += 1;
            match &instruction.op {
                Op::Enum { dst, tag, values } => {
                    let (mut data, receipt) = budget.field_values(values.len(), span)?;
                    for src in values {
                        data.push(budget.copy(frame.get(*src, span)?, span)?);
                    }
                    let value = budget.enumeration(
                        &function.registers[*dst as usize],
                        *tag,
                        data,
                        receipt,
                        span,
                    )?;
                    frame.set(*dst, value, span)?;
                }
                Op::EnumTag { dst, src } => {
                    let Value::Enum(value) = frame.get(*src, span)? else {
                        return Err(error("enum tag source is not enum", span));
                    };
                    let tag = Value::Int {
                        value: u64::from(value.tag),
                        bits: 64,
                        signed: true,
                    };
                    frame.set(*dst, tag, span)?;
                }
                Op::EnumPayload {
                    dst,
                    src,
                    tag,
                    index,
                } => {
                    let Value::Enum(value) = frame.get(*src, span)? else {
                        return Err(error("enum payload source is not enum", span));
                    };
                    if value.tag != *tag {
                        return Err(error("enum payload tag mismatch", span));
                    }
                    let data = value
                        .storage
                        .try_borrow()
                        .map_err(|_| error("enum backing is borrowed", span))?;
                    let value = data
                        .get(*index as usize)
                        .ok_or_else(|| error("enum payload index out of bounds", span))?;
                    let value = budget.copy(value, span)?;
                    drop(data);
                    frame.set(*dst, value, span)?;
                }
                Op::Struct { dst, values } => {
                    let (mut data, receipt) = budget.field_values(values.len(), span)?;
                    for src in values {
                        data.push(budget.copy(frame.get(*src, span)?, span)?);
                    }
                    let value = budget.structure(
                        &function.registers[*dst as usize],
                        data,
                        receipt,
                        span,
                    )?;
                    frame.set(*dst, value, span)?;
                }
                Op::Field { dst, base, field } | Op::ProjectField { dst, base, field } => {
                    let Value::Struct(value) = frame.get(*base, span)? else {
                        return Err(error("field base is not a struct", span));
                    };
                    let data = value
                        .storage
                        .try_borrow()
                        .map_err(|_| error("struct backing is borrowed", span))?;
                    let value = data
                        .get(*field as usize)
                        .ok_or_else(|| error("struct field index out of bounds", span))?;
                    let value = if matches!(instruction.op, Op::ProjectField { .. }) {
                        value.clone()
                    } else {
                        budget.copy(value, span)?
                    };
                    drop(data);
                    frame.set(*dst, value, span)?;
                }
                Op::StoreField { base, field, value } => {
                    let value = budget.copy(frame.get(*value, span)?, span)?;
                    let Value::Struct(base) = frame.get(*base, span)? else {
                        return Err(error("store field base is not a struct", span));
                    };
                    let mut data = base
                        .storage
                        .try_borrow_mut()
                        .map_err(|_| error("struct backing is borrowed", span))?;
                    let slot = data
                        .get_mut(*field as usize)
                        .ok_or_else(|| error("struct field index out of bounds", span))?;
                    *slot = value;
                }
                Op::ProjectIndex {
                    dst,
                    base,
                    index: at,
                } => {
                    let (storage, start, len) = collection(frame.get(*base, span)?)
                        .ok_or_else(|| error("projected index requires a collection", span))?;
                    let at = index(frame.get(*at, span)?, span)?;
                    if at >= len {
                        return Err(error("index out of bounds", span));
                    }
                    let offset = start
                        .checked_add(at)
                        .ok_or_else(|| error("index offset overflow", span))?;
                    let value = storage
                        .try_borrow()
                        .map_err(|_| error("collection backing is borrowed", span))?
                        .get(offset)
                        .ok_or_else(|| error("invalid collection backing", span))?
                        .clone();
                    frame.set(*dst, value, span)?;
                }
                Op::Throws | Op::Method | Op::Closure { .. } => {}
                Op::MakeFunction { dst, function: id } => {
                    let ValueType::Function(signature) = function.registers[*dst as usize].clone()
                    else {
                        return Err(error("function value destination is not callable", span));
                    };
                    let target = module
                        .functions
                        .get(*id as usize)
                        .ok_or_else(|| error("function value ID out of bounds", span))?;
                    let receipt = budget.callable_receipt(0, span)?;
                    let callable = Rc::new(CallableValue {
                        kind: CallableKind::Named {
                            function: *id,
                            name: function_display_name(&target.name),
                            receiver: None,
                        },
                        signature,
                        _receipt: receipt,
                    });
                    frame.set(*dst, Value::Function(callable), span)?;
                }
                Op::BindMethod {
                    dst,
                    function: id,
                    receiver,
                    place,
                } => {
                    let ValueType::Function(signature) = function.registers[*dst as usize].clone()
                    else {
                        return Err(error("bound method destination is not callable", span));
                    };
                    let target = module
                        .functions
                        .get(*id as usize)
                        .ok_or_else(|| error("bound method ID out of bounds", span))?;
                    let receiver_value = if *place {
                        let handle =
                            place_handle(frame.get(*receiver, span)?, "method binding", span)?;
                        let value = resolve_place(&handle, span)?;
                        let snapshot = budget.shallow_copy(&value, span)?;
                        BoundReceiver {
                            snapshot,
                            place: Some(handle),
                        }
                    } else {
                        BoundReceiver {
                            snapshot: frame.get(*receiver, span)?.clone(),
                            place: None,
                        }
                    };
                    let receipt = budget.callable_receipt(0, span)?;
                    let callable = Rc::new(CallableValue {
                        kind: CallableKind::Named {
                            function: *id,
                            name: function_display_name(&target.name),
                            receiver: Some(receiver_value),
                        },
                        signature,
                        _receipt: receipt,
                    });
                    frame.set(*dst, Value::Function(callable), span)?;
                }
                Op::BindInterfaceMethod {
                    dst,
                    receiver,
                    place,
                    candidates,
                } => {
                    let ValueType::Function(signature) = function.registers[*dst as usize].clone()
                    else {
                        return Err(error(
                            "bound interface method destination is not callable",
                            span,
                        ));
                    };
                    let (selected_value, handle) = if *place {
                        let handle = place_handle(
                            frame.get(*receiver, span)?,
                            "interface method binding",
                            span,
                        )?;
                        let value = resolve_place(&handle, span)?;
                        (value, Some(handle))
                    } else {
                        (frame.get(*receiver, span)?.clone(), None)
                    };
                    let candidate = interface_candidate(&selected_value, candidates, span)?;
                    let target = module
                        .functions
                        .get(candidate.function as usize)
                        .ok_or_else(|| error("bound interface target ID out of bounds", span))?;
                    let snapshot = if handle.is_some() {
                        budget.shallow_copy(&selected_value, span)?
                    } else {
                        selected_value
                    };
                    let receiver_value = BoundReceiver {
                        snapshot,
                        place: handle,
                    };
                    let receipt = budget.callable_receipt(0, span)?;
                    let callable = Rc::new(CallableValue {
                        kind: CallableKind::Named {
                            function: candidate.function,
                            name: function_display_name(&target.name),
                            receiver: Some(receiver_value),
                        },
                        signature,
                        _receipt: receipt,
                    });
                    frame.set(*dst, Value::Function(callable), span)?;
                }
                Op::MakeClosure {
                    dst,
                    function: id,
                    captures,
                    kinds,
                } => {
                    let ValueType::Function(signature) = function.registers[*dst as usize].clone()
                    else {
                        return Err(error("closure destination is not callable", span));
                    };
                    let target = module
                        .functions
                        .get(*id as usize)
                        .ok_or_else(|| error("closure function ID out of bounds", span))?;
                    if target.params.len() != signature.params.len() + captures.len() {
                        return Err(error("closure capture count mismatch", span));
                    }
                    if kinds
                        .iter()
                        .any(|kind| matches!(kind, &CaptureKind::Borrowed))
                    {
                        return Err(error(
                            "closures capturing ref parameter views are not implemented (views must not escape)",
                            span,
                        ));
                    }
                    let mut values = Vec::new();
                    values
                        .try_reserve_exact(captures.len())
                        .map_err(|_| error("closure capture allocation failed", span))?;
                    for (source, kind) in captures.iter().zip(kinds) {
                        let value = match *kind {
                            CaptureKind::Copy => {
                                let copied = budget.copy(frame.get(*source, span)?, span)?;
                                Value::Place(PlaceValue::root(copied))
                            }
                            CaptureKind::SharedCell => match frame.get(*source, span)? {
                                Value::Place(place) => Value::Place(place.clone()),
                                _ => {
                                    return Err(error(
                                        "shared closure capture requires a location",
                                        span,
                                    ));
                                }
                            },
                            CaptureKind::Borrowed => unreachable!("rejected above"),
                        };
                        values.push(value);
                    }
                    let capture_bytes = values
                        .capacity()
                        .checked_mul(size_of::<Value>())
                        .ok_or_else(|| error("closure capture allocation overflow", span))?;
                    let receipt = budget.callable_receipt(capture_bytes, span)?;
                    let callable = Rc::new(CallableValue {
                        kind: CallableKind::Closure {
                            function: *id,
                            captures: values,
                        },
                        signature,
                        _receipt: receipt,
                    });
                    frame.set(*dst, Value::Function(callable), span)?;
                }
                Op::TaskSpawn {
                    dst,
                    function: id,
                    captures,
                    kinds,
                } => {
                    let ValueType::Task { result, throws } =
                        function.registers[*dst as usize].clone()
                    else {
                        return Err(error("task destination is not Task", span));
                    };
                    let target = module
                        .functions
                        .get(*id as usize)
                        .ok_or_else(|| error("task function ID out of bounds", span))?;
                    if target.params.len() != captures.len() {
                        return Err(error("task capture count mismatch", span));
                    }
                    if kinds
                        .iter()
                        .any(|kind| matches!(kind, &CaptureKind::Borrowed))
                    {
                        return Err(error(
                            "tasks capturing ref parameter views are not implemented (views must not escape)",
                            span,
                        ));
                    }
                    let mut capture_values = Vec::new();
                    capture_values
                        .try_reserve_exact(captures.len())
                        .map_err(|_| error("task capture allocation failed", span))?;
                    for (source, kind) in captures.iter().zip(kinds) {
                        let value = match *kind {
                            CaptureKind::Copy => {
                                let copied = budget.copy(frame.get(*source, span)?, span)?;
                                Value::Place(PlaceValue::root(copied))
                            }
                            CaptureKind::SharedCell => match frame.get(*source, span)? {
                                Value::Place(place) => Value::Place(place.clone()),
                                _ => {
                                    return Err(error(
                                        "shared task capture requires a location",
                                        span,
                                    ));
                                }
                            },
                            CaptureKind::Borrowed => unreachable!("rejected above"),
                        };
                        capture_values.push(value);
                    }
                    let task = Rc::new(TaskState {
                        outcome: RefCell::new(None),
                        observed: Cell::new(false),
                        expired: Cell::new(false),
                        result_type: *result,
                        throws,
                    });
                    let group = frame.task_groups.last().cloned().ok_or_else(|| {
                        error("task spawn requires an active owner or group", span)
                    })?;
                    {
                        let mut active = group.borrow_mut();
                        active
                            .tasks
                            .try_reserve(1)
                            .map_err(|_| error("task group allocation failed", span))?;
                        active.tasks.push(Rc::clone(&task));
                    }
                    frame.set(*dst, Value::Task(TaskValue(Rc::clone(&task))), span)?;
                    let next_slots = live_slots
                        .checked_add(target.registers.len())
                        .ok_or_else(|| error("live register count overflow", span))?;
                    check_limit(
                        frames
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| error("call depth overflow", span))?,
                        options.call_depth_limit,
                        "call depth",
                        span,
                    )?;
                    check_limit(
                        next_slots,
                        options.limits.live_slots,
                        "live register count",
                        span,
                    )?;
                    let mut registers = frame_pool.pop().unwrap_or_default();
                    registers.clear();
                    if registers.capacity() < target.registers.len() {
                        registers
                            .try_reserve_exact(target.registers.len())
                            .map_err(|_| error("register allocation failed", span))?;
                    }
                    registers.extend(capture_values.into_iter().map(Some));
                    registers.resize_with(target.registers.len(), || None);
                    let next = Frame {
                        function: *id as usize,
                        pc: 0,
                        registers,
                        return_target: FrameReturn::Task {
                            task: Rc::clone(&task),
                        },
                        controls: Vec::new(),
                        task_groups: Vec::new(),
                        host_operation: None,
                    };
                    frames
                        .try_reserve(1)
                        .map_err(|_| error("call frame allocation failed", span))?;
                    frames.push(next);
                    live_slots = next_slots;
                    if let Some(native) = dispatcher.as_deref_mut() {
                        native.on_vm_entry(module, *id);
                    }
                }
                Op::CoerceCallable { dst, src } => {
                    let ValueType::Function(signature) = function.registers[*dst as usize].clone()
                    else {
                        return Err(error("callable coercion destination is not callable", span));
                    };
                    let Value::Function(value) = frame.get(*src, span)?.clone() else {
                        return Err(error("callable coercion requires a function value", span));
                    };
                    // Reference closure identity survives a throws-only
                    // widening; parameter/return widening creates a new value.
                    let reuse = matches!(&value.kind, CallableKind::Closure { .. })
                        && value.signature.params == signature.params
                        && value.signature.return_type == signature.return_type;
                    let value = if reuse || value.signature == signature {
                        value
                    } else {
                        let receipt = budget.callable_receipt(0, span)?;
                        Rc::new(CallableValue {
                            kind: value.kind.clone(),
                            signature,
                            _receipt: receipt,
                        })
                    };
                    frame.set(*dst, Value::Function(value), span)?;
                }
                Op::CoerceInterface { dst, src } => {
                    let source = function.registers[*src as usize].clone();
                    let target = function.registers[*dst as usize].clone();
                    let value = frame.get(*src, span)?;
                    let value = coerce_interface_value(value, &source, &target, &mut budget, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::CoerceInterfaceCollection { dst, src } => {
                    let source = function.registers[*src as usize].clone();
                    let target = function.registers[*dst as usize].clone();
                    let value = frame.get(*src, span)?;
                    if matches!(value, Value::Place(_) | Value::Null) {
                        return Err(error(
                            "interface collection coercion requires a concrete collection value",
                            span,
                        ));
                    }
                    let value = match (&source, &target, value) {
                        (ValueType::List { .. }, ValueType::List { .. }, Value::List(list)) => {
                            Value::List(Rc::clone(list))
                        }
                        (ValueType::Slice { .. }, ValueType::Slice { .. }, Value::Slice(slice)) => {
                            Value::Slice(slice.clone())
                        }
                        (ValueType::Array { .. }, ValueType::Array { .. }, Value::Array(_)) => {
                            budget.copy(value, span)?
                        }
                        _ => return Err(error("invalid interface collection coercion", span)),
                    };
                    frame.set(*dst, value, span)?;
                }
                Op::CallValue {
                    dst,
                    callee: target,
                    args,
                } => {
                    let entered = enter_callable_frame(
                        module,
                        &mut frames,
                        &mut frame_pool,
                        &mut budget,
                        options,
                        &mut live_slots,
                        *dst,
                        *target,
                        args,
                        span,
                    )?;
                    if let Some(native) = dispatcher.as_deref_mut() {
                        native.on_vm_entry(module, entered);
                    }
                }
                Op::Panic { src } => {
                    let mut message = String::from("panic: ");
                    fmt::write(
                        &mut Output {
                            text: &mut message,
                            limit: options.limits.output_bytes,
                        },
                        format_args!("{}", frame.get(*src, span)?),
                    )
                    .map_err(|_| {
                        error(
                            "panic message exceeds configured output limit or allocation failed",
                            span,
                        )
                    })?;
                    return Err(Diagnostic::new(message, span));
                }
                Op::ErrorNew { dst, message } => {
                    let Value::String(message) = frame.get(*message, span)? else {
                        return Err(error("Error requires string", span));
                    };
                    frame.set(*dst, Value::Error(Rc::clone(message)), span)?;
                }
                Op::ErrorMessage { dst, src } => {
                    let value = frame.get(*src, span)?.clone();
                    if let Value::Error(message) = &value {
                        let message = Rc::clone(message);
                        frame.set(*dst, Value::String(message), span)?;
                    } else if let Value::Struct(_) = &value {
                        if let Some(message) = struct_error_message(&value) {
                            frame.set(*dst, Value::String(message), span)?;
                        } else {
                            let entered = enter_error_message_frame(
                                module,
                                &mut frames,
                                &mut frame_pool,
                                &mut budget,
                                options,
                                &mut live_slots,
                                &value,
                                FrameReturn::ErrorMessage { dst: *dst, span },
                                span,
                            )?;
                            if let Some(native) = dispatcher.as_deref_mut() {
                                native.on_vm_entry(module, entered);
                            }
                        }
                    } else {
                        return Err(error("message requires Error", span));
                    }
                }
                Op::ErrorMessageUpdate { dst, old, message } => {
                    let old_value = frame.get(*old, span)?.clone();
                    let Value::String(message) = frame.get(*message, span)? else {
                        return Err(error("Error.message update requires string", span));
                    };
                    let message = Rc::clone(message);
                    let value = update_error_message(&old_value, &message, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::Throw { src } => {
                    pending = Some(Pending::Throw(frame.get(*src, span)?.clone(), span));
                }
                Op::TaskWait { dst, task } => {
                    let value = frame.get(*task, span)?.clone();
                    let Value::Task(TaskValue(state)) = value else {
                        return Err(error("wait requires Task", span));
                    };
                    if state.expired.get() {
                        return Err(error("task handle has expired", span));
                    }
                    let outcome = state.outcome.borrow().clone();
                    match outcome {
                        Some(Ok(value)) => {
                            let value = budget.copy(&value, span)?;
                            frame.set(*dst, value, span)?;
                        }
                        Some(Err((value, error_span))) => {
                            state.observed.set(true);
                            pending = Some(Pending::Throw(value, error_span));
                        }
                        None => return Err(error("task wait on incomplete task", span)),
                    }
                }
                Op::ReadText { dst, key, resource } => {
                    let Value::String(key) = frame.get(*key, span)? else {
                        return Err(error("readText requires string", span));
                    };
                    match read_text(key, *resource, resources, &mut budget, span)? {
                        Ok(value) => frame.set(*dst, value, span)?,
                        Err(value) => pending = Some(Pending::Throw(value, span)),
                    }
                }
                Op::HostCall { dst, call, args } => {
                    host_arguments.clear();
                    host_arguments
                        .try_reserve_exact(args.len())
                        .map_err(|_| error("host argument allocation failed", span))?;
                    // Helpers borrow these handles only for this activation;
                    // no AST replay and no machine-stack locations are exposed.
                    {
                        let caller = frames
                            .last()
                            .ok_or_else(|| error("missing call frame", span))?;
                        for src in args {
                            host_arguments.push(caller.get(*src, span)?.clone());
                        }
                    }
                    let result_type = function.registers[*dst as usize].clone();
                    if call.contract().callback_argument().is_some() {
                        let argument_types = args
                            .iter()
                            .map(|r| function.registers[*r as usize].clone())
                            .collect::<Vec<_>>();
                        let operation = collection::HostOperation::from_host_call(
                            *call,
                            &host_arguments,
                            &argument_types,
                            *dst,
                            span,
                            &mut budget,
                        );
                        host_arguments.clear();
                        if host_arguments.capacity() > ARGUMENT_RETAIN {
                            host_arguments = Vec::new();
                        }
                        let operation = operation?;
                        frames
                            .last_mut()
                            .ok_or_else(|| error("missing call frame", span))?
                            .host_operation = Some(operation);
                        drive_host_operation(
                            module,
                            &mut frames,
                            &mut frame_pool,
                            &mut budget,
                            options,
                            &mut live_slots,
                            None,
                        )?;
                    } else {
                        let outcome = budget.host_call(
                            *call,
                            &host_arguments,
                            &result_type,
                            span,
                            &mut output,
                        );
                        host_arguments.clear();
                        if host_arguments.capacity() > ARGUMENT_RETAIN {
                            host_arguments = Vec::new();
                        }
                        match outcome? {
                            host::HostOutcome::Value(value) => {
                                frames
                                    .last_mut()
                                    .ok_or_else(|| error("missing call frame", span))?
                                    .set(*dst, value, span)?;
                            }
                            host::HostOutcome::Throw(value) => {
                                pending = Some(Pending::Throw(value, span))
                            }
                        }
                    }
                }
                Op::CollectionMap {
                    dst,
                    base,
                    callback,
                } => {
                    let (base_value, callback_value, base_type, result_type) = {
                        let caller = frames
                            .last()
                            .ok_or_else(|| error("missing call frame", span))?;
                        (
                            caller.get(*base, span)?.clone(),
                            caller.get(*callback, span)?.clone(),
                            function.registers[*base as usize].clone(),
                            function.registers[*dst as usize].clone(),
                        )
                    };
                    let operation = collection::HostOperation::from_map_filter(
                        false,
                        &base_value,
                        &callback_value,
                        &base_type,
                        &result_type,
                        *dst,
                        span,
                        &mut budget,
                    )?;
                    frames
                        .last_mut()
                        .ok_or_else(|| error("missing call frame", span))?
                        .host_operation = Some(operation);
                    drive_host_operation(
                        module,
                        &mut frames,
                        &mut frame_pool,
                        &mut budget,
                        options,
                        &mut live_slots,
                        None,
                    )?;
                }
                Op::CollectionFilter {
                    dst,
                    base,
                    callback,
                } => {
                    let (base_value, callback_value, base_type, result_type) = {
                        let caller = frames
                            .last()
                            .ok_or_else(|| error("missing call frame", span))?;
                        (
                            caller.get(*base, span)?.clone(),
                            caller.get(*callback, span)?.clone(),
                            function.registers[*base as usize].clone(),
                            function.registers[*dst as usize].clone(),
                        )
                    };
                    let operation = collection::HostOperation::from_map_filter(
                        true,
                        &base_value,
                        &callback_value,
                        &base_type,
                        &result_type,
                        *dst,
                        span,
                        &mut budget,
                    )?;
                    frames
                        .last_mut()
                        .ok_or_else(|| error("missing call frame", span))?
                        .host_operation = Some(operation);
                    drive_host_operation(
                        module,
                        &mut frames,
                        &mut frame_pool,
                        &mut budget,
                        options,
                        &mut live_slots,
                        None,
                    )?;
                }
                Op::ScopeEnter { .. } => {
                    reserve_control(frame, control_units, options.limits.control_records, span)?;
                    frame.controls.push(Control::Scope {
                        start: frame.pc - 1,
                        defers: Vec::new(),
                    });
                    control_units += 1;
                }
                Op::TaskOwnerEnter { .. } | Op::TaskGroupEnter { .. } => {
                    reserve_control(frame, control_units, options.limits.control_records, span)?;
                    let group = Rc::new(RefCell::new(TaskGroup {
                        tasks: Vec::new(),
                        finalized: false,
                    }));
                    frame.task_groups.push(Rc::clone(&group));
                    frame
                        .controls
                        .push(if matches!(instruction.op, Op::TaskOwnerEnter { .. }) {
                            Control::TaskOwner { group }
                        } else {
                            Control::TaskGroup { group }
                        });
                    control_units += 1;
                }
                Op::TaskOwnerExit | Op::TaskGroupExit { .. } => {
                    let group = match frame.controls.pop() {
                        Some(Control::TaskOwner { group }) | Some(Control::TaskGroup { group }) => {
                            group
                        }
                        _ => return Err(error("task exit without matching control", span)),
                    };
                    control_units -= 1;
                    frame
                        .task_groups
                        .retain(|active| !Rc::ptr_eq(active, &group));
                    if let Some((value, error_span)) = finish_task_group(&group, false) {
                        pending = Some(Pending::Throw(value, error_span));
                    }
                }
                Op::ScopeExit => {
                    pending = Some(Pending::Jump {
                        target: frame.pc,
                        depth: frame.controls.len() - 1,
                    })
                }
                Op::HandlerEnter { .. } => {
                    reserve_control(frame, control_units, options.limits.control_records, span)?;
                    frame.controls.push(Control::Handler {
                        start: frame.pc - 1,
                    });
                    control_units += 1;
                }
                Op::HandlerExit => {
                    frame.controls.pop();
                    control_units -= 1;
                }
                Op::Defer { end, .. } => {
                    check_limit(
                        control_units
                            .checked_add(1)
                            .ok_or_else(|| error("control record count overflow", span))?,
                        options.limits.control_records,
                        "control record count",
                        span,
                    )?;
                    let Some(Control::Scope { defers, .. }) = frame
                        .controls
                        .iter_mut()
                        .rev()
                        .find(|c| matches!(c, Control::Scope { .. }))
                    else {
                        return Err(error("defer without scope", span));
                    };
                    defers
                        .try_reserve(1)
                        .map_err(|_| error("defer registration allocation failed", span))?;
                    defers.push(frame.pc - 1);
                    control_units += 1;
                    frame.pc = *end as usize + 1;
                }
                Op::CleanupEnd => {
                    let Some(Control::Cleanup { saved }) = frame.controls.pop() else {
                        return Err(error("cleanup end without activation", span));
                    };
                    control_units -= 1;
                    pending = Some(saved);
                }
                Op::Transfer { target } => {
                    pending = Some(Pending::Jump {
                        target: *target as usize,
                        depth: usize::from(depths[frame.function][*target as usize]),
                    })
                }
                Op::Trap { message } => return Err(Diagnostic::new(message.clone(), span)),
                Op::Drop { src } => {
                    let slot = frame
                        .registers
                        .get_mut(*src as usize)
                        .ok_or_else(|| error("register out of bounds", span))?;
                    // Clearing an empty slot is harmless. Rc handles are released
                    // now; the last backing owner refunds its live receipt.
                    // Register capacity and counted instruction semantics are unchanged.
                    *slot = None;
                }
                Op::Constant { dst, value } => {
                    let ty = &function.registers[*dst as usize];
                    let v = match (value, ty) {
                        (Constant::Unit, _) => Value::Unit,
                        (Constant::Null, ValueType::Nullable(_)) => Value::Null,
                        (Constant::Bool(v), _) => Value::Bool(*v),
                        (Constant::Char(v), ValueType::Char) => Value::Char(*v),
                        (Constant::Int(v), ValueType::Int { bits, signed }) => {
                            int(*v, *bits, *signed)
                        }
                        (Constant::Float(v), ValueType::Float { bits: 32 }) => {
                            Value::Float32(*v as f32)
                        }
                        (Constant::Float(v), ValueType::Float { bits: 64 }) => Value::Float64(*v),
                        (Constant::String(v), _) => budget.string(v, span)?,
                        _ => return Err(error("invalid constant", span)),
                    };
                    frame.set(*dst, v, span)?;
                }
                Op::Copy { dst, src } => {
                    let v = budget.copy(frame.get(*src, span)?, span)?;
                    frame.set(*dst, v, span)?;
                }
                Op::Alias { dst, src } => {
                    let value = frame.get(*src, span)?.clone();
                    frame.set(*dst, value, span)?;
                }
                Op::Wrap { dst, src } | Op::Unwrap { dst, src } => {
                    let value = frame.get(*src, span)?;
                    if matches!(value, Value::Place(_)) {
                        return Err(error(
                            "nullable operation requires a value, not a reference/location",
                            span,
                        ));
                    }
                    if matches!(instruction.op, Op::Unwrap { .. }) && matches!(value, Value::Null) {
                        return Err(error("checked unwrap of null", span));
                    }
                    let value = budget.copy(value, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::UnwrapAlias { dst, src } => {
                    let value = frame.get(*src, span)?;
                    if matches!(value, Value::Place(_)) {
                        return Err(error(
                            "borrowed unwrap requires a value, not a reference/location",
                            span,
                        ));
                    }
                    if matches!(value, Value::Null) {
                        return Err(error("checked borrowed unwrap of null", span));
                    }
                    let value = value.clone();
                    frame.set(*dst, value, span)?;
                }
                Op::IsNull { dst, src } => {
                    let value = Value::Bool(matches!(frame.get(*src, span)?, Value::Null));
                    frame.set(*dst, value, span)?;
                }
                Op::Pop { dst, base } => {
                    let Value::List(list) = frame.get(*base, span)? else {
                        return Err(error("pop requires List", span));
                    };
                    let len = list.len.get();
                    let value = if len == 0 {
                        Value::Null
                    } else {
                        let storage = list
                            .storage
                            .try_borrow()
                            .map_err(|_| error("List header is borrowed", span))?;
                        let data = storage
                            .try_borrow()
                            .map_err(|_| error("List backing is borrowed", span))?;
                        let value = budget.copy(
                            data.get(len - 1)
                                .ok_or_else(|| error("invalid List backing", span))?,
                            span,
                        )?;
                        list.len.set(len - 1);
                        value
                    };
                    frame.set(*dst, value, span)?;
                }
                Op::Get {
                    dst,
                    base,
                    index: r,
                } => {
                    let index = index(frame.get(*r, span)?, span)?;
                    let value = if let Value::String(text) = frame.get(*base, span)? {
                        text.chars()
                            .nth(index)
                            .map(Value::Char)
                            .unwrap_or(Value::Null)
                    } else {
                        let (storage, start, len) = collection(frame.get(*base, span)?)
                            .ok_or_else(|| error("get requires collection", span))?;
                        if index >= len {
                            Value::Null
                        } else {
                            let data = storage
                                .try_borrow()
                                .map_err(|_| error("collection backing is borrowed", span))?;
                            let offset = start
                                .checked_add(index)
                                .ok_or_else(|| error("get offset overflow", span))?;
                            budget.copy(
                                data.get(offset)
                                    .ok_or_else(|| error("invalid collection backing", span))?,
                                span,
                            )?
                        }
                    };
                    frame.set(*dst, value, span)?;
                }
                Op::Unary { dst, op, src } => {
                    let v = unary(*op, frame.get(*src, span)?, span)?;
                    frame.set(*dst, v, span)?;
                }
                Op::Binary {
                    dst,
                    op,
                    left,
                    right,
                } => {
                    let v = binary(
                        *op,
                        frame.get(*left, span)?,
                        frame.get(*right, span)?,
                        &mut budget,
                        span,
                    )?;
                    frame.set(*dst, v, span)?;
                }
                Op::Cast { dst, src } => {
                    let v = cast(
                        frame.get(*src, span)?,
                        &function.registers[*dst as usize],
                        &mut budget,
                        span,
                    )?;
                    frame.set(*dst, v, span)?;
                }
                Op::Jump { target } => {
                    let target_pc = *target as usize;
                    let current_pc = frame.pc - 1;
                    if let Some(value) = try_osr(
                        module,
                        &mut dispatcher,
                        frame,
                        *target,
                        current_pc,
                        &mut steps,
                        frame_depth,
                        options.call_depth_limit,
                    )? {
                        if !value_matches_type(module, &value, &function.return_type) {
                            return Err(error(
                                "native OSR result does not match function return type",
                                span,
                            ));
                        }
                        let value = budget.copy(&value, span)?;
                        pending = Some(Pending::Return(value));
                    } else {
                        frame.pc = target_pc;
                    }
                }
                Op::Branch {
                    condition,
                    if_true,
                    if_false,
                } => {
                    let Value::Bool(condition) = frame.get(*condition, span)? else {
                        return Err(error("branch condition is not bool", span));
                    };
                    let target = if *condition { *if_true } else { *if_false };
                    let target_pc = target as usize;
                    let current_pc = frame.pc - 1;
                    if let Some(value) = try_osr(
                        module,
                        &mut dispatcher,
                        frame,
                        target,
                        current_pc,
                        &mut steps,
                        frame_depth,
                        options.call_depth_limit,
                    )? {
                        if !value_matches_type(module, &value, &function.return_type) {
                            return Err(error(
                                "native OSR result does not match function return type",
                                span,
                            ));
                        }
                        let value = budget.copy(&value, span)?;
                        pending = Some(Pending::Return(value));
                    } else {
                        frame.pc = target_pc;
                    }
                }
                Op::Call {
                    dst,
                    function: id,
                    args,
                }
                | Op::MethodCall {
                    dst,
                    function: id,
                    args,
                    ..
                } => {
                    let receiver = if let Op::MethodCall { receiver, .. } = &instruction.op {
                        Some(*receiver)
                    } else {
                        None
                    };
                    let id = *id as usize;
                    let callee = &module.functions[id];
                    if let Some(native) = dispatcher.as_deref_mut() {
                        native.set_vm_depth(frames.len(), options.call_depth_limit);
                    }
                    if dispatcher
                        .as_deref()
                        .is_some_and(|native| native.enforces_call_depth())
                    {
                        check_limit(
                            frames
                                .len()
                                .checked_add(1)
                                .ok_or_else(|| error("call depth overflow", span))?,
                            options.call_depth_limit,
                            "call depth",
                            span,
                        )?;
                    }
                    let next_slots = live_slots
                        .checked_add(callee.registers.len())
                        .ok_or_else(|| error("live register count overflow", span))?;
                    // Preserve the ordinary VM path's pre-copy limit checks. A
                    // native success does not need another VM frame or its slots.
                    if dispatcher.is_none() || managed[id] {
                        check_limit(
                            frames
                                .len()
                                .checked_add(1)
                                .ok_or_else(|| error("call depth overflow", span))?,
                            options.call_depth_limit,
                            "call depth",
                            span,
                        )?;
                        check_limit(
                            next_slots,
                            options.limits.live_slots,
                            "live register count",
                            span,
                        )?;
                    }
                    let count = args
                        .len()
                        .checked_add(usize::from(receiver.is_some()))
                        .ok_or_else(|| error("call argument count overflow", span))?;
                    if count != callee.params.len() || count > callee.registers.len() {
                        return Err(error("callee parameter ABI mismatch", span));
                    }
                    // Native kernels only expose scalar ABI values; build their
                    // argument vector lazily and reuse a bounded per-execution
                    // scratch buffer. Ordinary VM calls fill the callee register
                    // array directly, avoiding one allocation per call.
                    let mut native_values: Option<Vec<Value>> = None;
                    if !managed[id] && dispatcher.is_some() {
                        let mut values = std::mem::take(&mut native_arguments);
                        values.clear();
                        if values.capacity() < count {
                            values
                                .try_reserve_exact(count)
                                .map_err(|_| error("call argument allocation failed", span))?;
                        }
                        let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
                        if let Some(receiver) = receiver {
                            values.push(caller.get(receiver, span)?.clone());
                        }
                        for r in args {
                            values.push(budget.copy(caller.get(*r, span)?, span)?);
                        }
                        if let Some(native) = dispatcher.as_deref_mut() {
                            let result = dispatch_native(
                                native,
                                module,
                                id as FunctionId,
                                &values,
                                &mut steps,
                            );
                            if let Some(value) = result? {
                                if !value_matches_type(module, &value, &callee.return_type) {
                                    return Err(error(
                                        "native result does not match callee return type",
                                        span,
                                    ));
                                }
                                let value = budget.copy(&value, span)?;
                                frames
                                    .last_mut()
                                    .ok_or_else(|| error("missing caller", span))?
                                    .set(*dst, value, span)?;
                                values.clear();
                                if values.capacity() <= ARGUMENT_RETAIN {
                                    native_arguments = values;
                                }
                                return Ok(());
                            }
                            check_limit(
                                frames
                                    .len()
                                    .checked_add(1)
                                    .ok_or_else(|| error("call depth overflow", span))?,
                                options.call_depth_limit,
                                "call depth",
                                span,
                            )?;
                            check_limit(
                                next_slots,
                                options.limits.live_slots,
                                "live register count",
                                span,
                            )?;
                        }
                        native_values = Some(values);
                    }
                    let mut registers = frame_pool.pop().unwrap_or_default();
                    registers.clear();
                    if registers.capacity() < callee.registers.len() {
                        registers
                            .try_reserve_exact(callee.registers.len())
                            .map_err(|_| error("register allocation failed", span))?;
                    }
                    if let Some(mut values) = native_values {
                        registers.extend(values.drain(..).map(Some));
                        if values.capacity() <= ARGUMENT_RETAIN {
                            native_arguments = values;
                        }
                    } else {
                        let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
                        if let Some(receiver) = receiver {
                            registers.push(Some(caller.get(receiver, span)?.clone()));
                        }
                        for r in args {
                            registers.push(Some(budget.copy(caller.get(*r, span)?, span)?));
                        }
                    }
                    registers.resize_with(callee.registers.len(), || None);
                    let next = Frame {
                        function: id,
                        pc: 0,
                        registers,
                        return_target: FrameReturn::Register(*dst),
                        controls: Vec::new(),
                        task_groups: Vec::new(),
                        host_operation: None,
                    };
                    frames
                        .try_reserve(1)
                        .map_err(|_| error("call frame allocation failed", span))?;
                    frames.push(next);
                    live_slots = next_slots;
                    if let Some(native) = dispatcher.as_deref_mut() {
                        native.on_vm_entry(module, id as FunctionId);
                    }
                }
                Op::InterfaceCall {
                    dst,
                    receiver,
                    dispatch,
                    args,
                    candidates,
                } => {
                    let (receiver_place, candidate_function) = {
                        let caller = frames
                            .last()
                            .ok_or_else(|| error("missing call frame", span))?;
                        let dispatch_value = caller.get(*dispatch, span)?;
                        let candidate = interface_candidate(dispatch_value, candidates, span)?;
                        let handle = place_handle(
                            caller.get(*receiver, span)?,
                            "interface method call",
                            span,
                        )?;
                        let current = resolve_place(&handle, span)?;
                        if value_concrete_type(&current) != Some(&candidate.concrete) {
                            return Err(error(
                                "interface receiver storage changed concrete type",
                                span,
                            ));
                        }
                        (handle, candidate.function)
                    };
                    let id = candidate_function as usize;
                    let callee = module
                        .functions
                        .get(id)
                        .ok_or_else(|| error("interface target function ID out of bounds", span))?;
                    let next_slots = live_slots
                        .checked_add(callee.registers.len())
                        .ok_or_else(|| error("live register count overflow", span))?;
                    check_limit(
                        frames
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| error("call depth overflow", span))?,
                        options.call_depth_limit,
                        "call depth",
                        span,
                    )?;
                    check_limit(
                        next_slots,
                        options.limits.live_slots,
                        "live register count",
                        span,
                    )?;
                    let count = args
                        .len()
                        .checked_add(1)
                        .ok_or_else(|| error("call argument count overflow", span))?;
                    if count != callee.params.len() || count > callee.registers.len() {
                        return Err(error("interface callee parameter ABI mismatch", span));
                    }
                    let mut registers = frame_pool.pop().unwrap_or_default();
                    registers.clear();
                    if registers.capacity() < callee.registers.len() {
                        registers
                            .try_reserve_exact(callee.registers.len())
                            .map_err(|_| error("register allocation failed", span))?;
                    }
                    {
                        let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
                        registers.push(Some(Value::Place(receiver_place)));
                        for r in args {
                            registers.push(Some(budget.copy(caller.get(*r, span)?, span)?));
                        }
                    }
                    registers.resize_with(callee.registers.len(), || None);
                    let next = Frame {
                        function: id,
                        pc: 0,
                        registers,
                        return_target: FrameReturn::Register(*dst),
                        controls: Vec::new(),
                        task_groups: Vec::new(),
                        host_operation: None,
                    };
                    frames
                        .try_reserve(1)
                        .map_err(|_| error("call frame allocation failed", span))?;
                    frames.push(next);
                    live_slots = next_slots;
                    if let Some(native) = dispatcher.as_deref_mut() {
                        native.on_vm_entry(module, id as FunctionId);
                    }
                }
                Op::Return { src } => {
                    let value = budget.copy(frame.get(*src, span)?, span)?;
                    pending = Some(Pending::Return(value));
                }
                Op::Array { dst, values } => {
                    let (mut data, receipt) = budget.values(values.len(), span)?;
                    for r in values {
                        data.push(budget.copy(frame.get(*r, span)?, span)?);
                    }
                    frame.set(
                        *dst,
                        Value::Array(ArrayValue {
                            storage: Rc::new(HeapStorage {
                                data: RefCell::new(data),
                                _receipt: receipt,
                            }),
                        }),
                        span,
                    )?;
                }
                Op::List { dst, values } => {
                    let (mut data, receipt) = budget.values(values.len(), span)?;
                    for r in values {
                        data.push(budget.copy(frame.get(*r, span)?, span)?);
                    }
                    let storage = Rc::new(HeapStorage {
                        data: RefCell::new(data),
                        _receipt: receipt,
                    });
                    let value = budget.list(storage, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::Push { dst, base, value } => {
                    let value = budget.copy(frame.get(*value, span)?, span)?;
                    let Value::List(list) = frame.get(*base, span)? else {
                        return Err(error("push requires List", span));
                    };
                    budget.push(&**list, value, span)?;
                    frame.set(*dst, Value::Unit, span)?;
                }
                Op::Clone { dst, src } => {
                    let value = budget.snapshot(frame.get(*src, span)?, true, 0, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::WeakNew { dst, src } => {
                    let target = match frame.get(*src, span)? {
                        Value::List(list) => WeakTarget::List(Rc::downgrade(list)),
                        Value::Slice(slice) => WeakTarget::View {
                            storage: Rc::downgrade(&slice.storage),
                            start: slice.start,
                            len: slice.len,
                        },
                        Value::Function(callable)
                            if matches!(&callable.kind, CallableKind::Closure { .. }) =>
                        {
                            WeakTarget::Closure(Rc::downgrade(callable))
                        }
                        Value::Function(_) => {
                            return Err(error(
                                "weak requires a managed List, View, or Closure; function is not supported",
                                span,
                            ));
                        }
                        _ => {
                            return Err(error(
                                "weak requires a managed List, View, or Closure target",
                                span,
                            ));
                        }
                    };
                    let ValueType::Weak { target: ty } = &function.registers[*dst as usize] else {
                        return Err(error("weak destination is not Weak", span));
                    };
                    let target_type = (**ty).clone();
                    frame.set(*dst, Value::Weak(WeakValue::new(target, target_type)), span)?;
                }
                Op::WeakGet { dst, src } => {
                    let Value::Weak(weak) = frame.get(*src, span)? else {
                        return Err(error("get requires a Weak value", span));
                    };
                    let value = weak.get();
                    frame.set(*dst, value, span)?;
                }
                Op::Snapshot { dst, src } => {
                    let value = budget.snapshot(frame.get(*src, span)?, false, 0, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::Index {
                    dst,
                    base,
                    index: r,
                } => {
                    let index = index(frame.get(*r, span)?, span)?;
                    if let Value::String(text) = frame.get(*base, span)? {
                        let value = text
                            .chars()
                            .nth(index)
                            .ok_or_else(|| error("index out of bounds", span))?;
                        frame.set(*dst, Value::Char(value), span)?;
                        return Ok(());
                    }
                    let (storage, start, len) = collection(frame.get(*base, span)?)
                        .ok_or_else(|| error("index base is not collection", span))?;
                    if index >= len {
                        return Err(error("index out of bounds", span));
                    }
                    let data = storage
                        .try_borrow()
                        .map_err(|_| error("collection backing is borrowed", span))?;
                    let offset = start
                        .checked_add(index)
                        .ok_or_else(|| error("index offset overflow", span))?;
                    let v = budget.copy(
                        data.get(offset)
                            .ok_or_else(|| error("invalid collection backing", span))?,
                        span,
                    )?;
                    drop(data);
                    frame.set(*dst, v, span)?;
                }
                Op::StoreIndex {
                    base,
                    index: r,
                    value,
                } => {
                    let index = index(frame.get(*r, span)?, span)?;
                    let (storage, start, len) = collection(frame.get(*base, span)?)
                        .ok_or_else(|| error("store base is not collection", span))?;
                    if index >= len {
                        return Err(error("index out of bounds", span));
                    }
                    let v = budget.copy(frame.get(*value, span)?, span)?;
                    let offset = start
                        .checked_add(index)
                        .ok_or_else(|| error("index offset overflow", span))?;
                    let mut data = storage
                        .try_borrow_mut()
                        .map_err(|_| error("collection backing is borrowed", span))?;
                    let slot = data
                        .get_mut(offset)
                        .ok_or_else(|| error("invalid collection backing", span))?;
                    *slot = v;
                }
                Op::PlaceNew { dst, src } => {
                    // Move the value into a fresh root cell; taking also leaves
                    // the source register empty so ownership is not duplicated.
                    let value = frame
                        .registers
                        .get_mut(*src as usize)
                        .ok_or_else(|| error("register out of bounds", span))?
                        .take()
                        .ok_or_else(|| error("invalid or uninitialized register", span))?;
                    frame.set(*dst, Value::Place(PlaceValue::root(value)), span)?;
                }
                Op::LoadPlace { dst, place } => {
                    let place = place_handle(frame.get(*place, span)?, "load", span)?;
                    let value = load_place(&place, &mut budget, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::StorePlace { place, src } => {
                    let place = place_handle(frame.get(*place, span)?, "store", span)?;
                    let value = budget.copy(frame.get(*src, span)?, span)?;
                    store_place(&place, value, span)?;
                }
                Op::PlaceField { dst, base, field } => {
                    let base = place_handle(frame.get(*base, span)?, "field reference", span)?;
                    validate_place_field(&base, *field, span)?;
                    frame.set(*dst, Value::Place(PlaceValue::field(base, *field)), span)?;
                }
                Op::PlaceIndex {
                    dst,
                    base,
                    index: at,
                } => {
                    let base = place_handle(frame.get(*base, span)?, "index reference", span)?;
                    let at = index(frame.get(*at, span)?, span)?;
                    validate_place_index(&base, at, span)?;
                    frame.set(*dst, Value::Place(PlaceValue::index(base, at)), span)?;
                }
                Op::Slice {
                    dst,
                    base,
                    start,
                    end,
                    inclusive,
                } => {
                    let string = match frame.get(*base, span)? {
                        Value::String(text) => Some(Rc::clone(text)),
                        _ => None,
                    };
                    if let Some(text) = string {
                        let len = text.chars().count();
                        let start = match start {
                            Some(r) => index(frame.get(*r, span)?, span)?,
                            None => 0,
                        };
                        let mut end = match end {
                            Some(r) => index(frame.get(*r, span)?, span)?,
                            None => len,
                        };
                        if *inclusive {
                            end = end
                                .checked_add(1)
                                .ok_or_else(|| error("inclusive slice end overflow", span))?;
                        }
                        if start > end || end > len {
                            return Err(error("slice bounds out of range", span));
                        }
                        let result: String = text.chars().skip(start).take(end - start).collect();
                        let v = budget.string(&result, span)?;
                        frame.set(*dst, v, span)?;
                    } else {
                        let (storage, offset, len) = collection(frame.get(*base, span)?)
                            .ok_or_else(|| error("slice base is not collection", span))?;
                        let start = match start {
                            Some(r) => index(frame.get(*r, span)?, span)?,
                            None => 0,
                        };
                        let mut end = match end {
                            Some(r) => index(frame.get(*r, span)?, span)?,
                            None => len,
                        };
                        if *inclusive {
                            end = end
                                .checked_add(1)
                                .ok_or_else(|| error("inclusive slice end overflow", span))?;
                        }
                        if start > end || end > len {
                            return Err(error("slice bounds out of range", span));
                        }
                        let slice_len = end - start;
                        let slice_start = offset
                            .checked_add(start)
                            .ok_or_else(|| error("slice offset overflow", span))?;
                        let v = Value::Slice(Rc::new(SliceValue {
                            storage: Rc::clone(&storage),
                            start: slice_start,
                            len: slice_len,
                        }));
                        frame.set(*dst, v, span)?;
                    }
                }
                Op::Len { dst, base } => {
                    let v = frame.get(*base, span)?;
                    let len = match v {
                        Value::String(s) => s.chars().count(),
                        _ => {
                            collection(v)
                                .ok_or_else(|| error("len base is not collection/string", span))?
                                .2
                        }
                    };
                    let len =
                        i64::try_from(len).map_err(|_| error("length exceeds int range", span))?;
                    frame.set(*dst, int(len as u64, 64, true), span)?;
                }
                Op::Builtin { dst, builtin, args } => {
                    let v = match builtin {
                        Builtin::Print | Builtin::Println => {
                            let value = frame.get(args[0], span)?;
                            output
                                .write_display(
                                    OutputStream::Stdout,
                                    value,
                                    *builtin == Builtin::Println,
                                    options.limits.output_bytes,
                                )
                                .map_err(|failure| error(failure.message(), span))?;
                            Value::Unit
                        }
                        Builtin::Assert => {
                            if !matches!(frame.get(args[0], span)?, Value::Bool(true)) {
                                return Err(error("assertion failed", span));
                            }
                            Value::Unit
                        }
                        Builtin::AssertEq => {
                            if frame.get(args[0], span)? != frame.get(args[1], span)? {
                                return Err(error("assert_eq failed", span));
                            }
                            Value::Unit
                        }
                        Builtin::Sqrt => {
                            Value::Float64(numeric_f64(frame.get(args[0], span)?, span)?.sqrt())
                        }
                        Builtin::Abs => abs(frame.get(args[0], span)?, span)?,
                        _ => standard_builtin(*builtin, frame, args, &mut budget, span)?,
                    };
                    frame.set(*dst, v, span)?;
                }
            }
            Ok(())
        })();
        if let Err(diagnostic) = result {
            pending = Some(Pending::Diagnostic(diagnostic));
        }
    }
}

// Module types were verified (including their depth bound). Aggregate native
// values can only expose private VM storage through existing value handles.
fn expected_struct_fields<'a>(module: &'a Module, ty: &'a ValueType) -> Option<&'a [StructField]> {
    match ty {
        ValueType::Struct { fields, .. } => Some(fields),
        ValueType::StructRef {
            id,
            name,
            arguments,
            ..
        } => match module.layouts.get(*id as usize) {
            Some(LayoutDefinition::Struct {
                name: entry_name,
                arguments: entry_arguments,
                fields,
                ..
            }) if entry_name == name && entry_arguments == arguments => Some(fields),
            _ => None,
        },
        _ => None,
    }
}
fn expected_enum_variants<'a>(module: &'a Module, ty: &'a ValueType) -> Option<&'a [EnumVariant]> {
    match ty {
        ValueType::Enum { variants, .. } => Some(variants),
        ValueType::EnumRef {
            id,
            name,
            arguments,
            ..
        } => match module.layouts.get(*id as usize) {
            Some(LayoutDefinition::Enum {
                name: entry_name,
                arguments: entry_arguments,
                variants,
                ..
            }) if entry_name == name && entry_arguments == arguments => Some(variants),
            _ => None,
        },
        _ => None,
    }
}
fn value_matches_type(module: &Module, value: &Value, ty: &ValueType) -> bool {
    value_matches_type_at(module, value, ty, 0)
}
fn value_matches_type_at(module: &Module, value: &Value, ty: &ValueType, depth: usize) -> bool {
    if depth > 64 {
        return false;
    }
    match (value, ty) {
        (Value::Null, ValueType::Nullable(_)) => true,
        (Value::Place(_), ValueType::Place(_)) => true,
        (value, ValueType::Nullable(inner)) => {
            value_matches_type_at(module, value, inner, depth + 1)
        }
        (Value::Unit, ValueType::Unit)
        | (Value::Bool(_), ValueType::Bool)
        | (Value::Char(_), ValueType::Char) => true,
        (
            Value::Int {
                value,
                bits,
                signed,
            },
            ValueType::Int { bits: b, signed: s },
        ) => bits == b && signed == s && *value & !mask(*bits) == 0,
        (Value::Float32(_), ValueType::Float { bits: 32 })
        | (Value::Float64(_), ValueType::Float { bits: 64 }) => true,
        (Value::String(_), ValueType::String) | (Value::Error(_), ValueType::Error) => true,
        (Value::Struct(_) | Value::Enum(_), ValueType::Interface { .. }) => true,
        (Value::Function(value), ValueType::Function(callable)) => {
            &value.signature == callable
                || super::ir::callable_compatible(&value.signature, callable)
        }
        (Value::Weak(weak), ValueType::Weak { target }) => target.as_ref() == weak.target_type(),
        (Value::Task(task), ValueType::Task { result, throws }) => {
            task.0.throws == *throws && &task.0.result_type == result.as_ref()
        }
        (Value::Enum(value), ty) if ty.is_enum() => {
            if &value.layout.ty != ty {
                return false;
            }
            let Some(variants) = expected_enum_variants(module, ty) else {
                return false;
            };
            let Some(variant) = variants.get(value.tag as usize) else {
                return false;
            };
            let Ok(data) = value.storage.try_borrow() else {
                return false;
            };
            data.len() == variant.payload.len()
                && data
                    .iter()
                    .zip(&variant.payload)
                    .all(|(value, ty)| value_matches_type_at(module, value, ty, depth + 1))
        }
        (Value::Struct(value), ty) if ty.is_struct() => {
            if &value.layout.ty != ty {
                return false;
            }
            let Some(fields) = expected_struct_fields(module, ty) else {
                return false;
            };
            let Ok(data) = value.storage.try_borrow() else {
                return false;
            };
            data.len() == fields.len()
                && data.iter().zip(fields).all(|(value, field)| {
                    value_matches_type_at(module, value, &field.ty, depth + 1)
                })
        }
        (Value::Array(_), ValueType::Array { element, len }) => {
            let Some((storage, start, actual)) = collection(value) else {
                return false;
            };
            if actual != *len {
                return false;
            }
            let Ok(data) = storage.try_borrow() else {
                return false;
            };
            let Some(values) = data.get(start..start.saturating_add(actual)) else {
                return false;
            };
            values
                .iter()
                .all(|v| value_matches_type_at(module, v, element, depth + 1))
        }
        (Value::List(_), ValueType::List { element })
        | (Value::Slice(_), ValueType::Slice { element }) => {
            let Some((storage, start, len)) = collection(value) else {
                return false;
            };
            let Ok(data) = storage.try_borrow() else {
                return false;
            };
            let Some(values) = data.get(start..start.saturating_add(len)) else {
                return false;
            };
            values
                .iter()
                .all(|v| value_matches_type_at(module, v, element, depth + 1))
        }
        _ => false,
    }
}

fn numeric_f64(v: &Value, span: Span) -> Result<f64, Diagnostic> {
    match v {
        Value::Int {
            value,
            bits,
            signed,
        } => Ok(if *signed {
            signed_value(*value, *bits) as f64
        } else {
            *value as f64
        }),
        Value::Float32(v) => Ok(*v as f64),
        Value::Float64(v) => Ok(*v),
        Value::Place(_) => Err(error(
            "numeric operation requires a value, not a reference/location",
            span,
        )),
        _ => Err(error("expected numeric value", span)),
    }
}
fn unary(op: UnaryOp, value: &Value, span: Span) -> Result<Value, Diagnostic> {
    Ok(match (op, value) {
        (
            UnaryOp::Neg,
            Value::Int {
                value,
                bits,
                signed,
            },
        ) => int(value.wrapping_neg(), *bits, *signed),
        (
            UnaryOp::Not,
            Value::Int {
                value,
                bits,
                signed,
            },
        ) => int(!value, *bits, *signed),
        (UnaryOp::Neg, Value::Float32(v)) => Value::Float32(-v),
        (UnaryOp::Neg, Value::Float64(v)) => Value::Float64(-v),
        (UnaryOp::Not, Value::Bool(v)) => Value::Bool(!v),
        (_, Value::Place(_)) => {
            return Err(error(
                "unary operator requires a value, not a reference/location",
                span,
            ));
        }
        _ => return Err(error("invalid unary operands", span)),
    })
}
fn abs(value: &Value, span: Span) -> Result<Value, Diagnostic> {
    Ok(match value {
        Value::Int {
            value,
            bits,
            signed,
        } => int(
            if *signed {
                signed_value(*value, *bits).wrapping_abs() as u64
            } else {
                *value
            },
            *bits,
            *signed,
        ),
        Value::Float32(v) => Value::Float32(v.abs()),
        Value::Float64(v) => Value::Float64(v.abs()),
        Value::Place(_) => {
            return Err(error(
                "abs requires a value, not a reference/location",
                span,
            ));
        }
        _ => return Err(error("abs requires numeric value", span)),
    })
}
fn cast(
    value: &Value,
    ty: &ValueType,
    budget: &mut Budget,
    span: Span,
) -> Result<Value, Diagnostic> {
    if matches!(value, Value::Place(_)) {
        return Err(error(
            "cast requires a value, not a reference/location",
            span,
        ));
    }
    match ty {
        ValueType::Int { bits, signed } => {
            let raw = match value {
                Value::Int {
                    value,
                    bits: from_bits,
                    signed: from_signed,
                } => {
                    if *from_signed {
                        signed_value(*value, *from_bits) as u64
                    } else {
                        *value
                    }
                }
                Value::Float32(v) => {
                    if *signed {
                        (*v as i64) as u64
                    } else {
                        *v as u64
                    }
                }
                Value::Float64(v) => {
                    if *signed {
                        (*v as i64) as u64
                    } else {
                        *v as u64
                    }
                }
                Value::Char(value) => *value as u64,
                _ => return Err(error("invalid integer cast", span)),
            };
            Ok(int(raw, *bits, *signed))
        }
        ValueType::Char => {
            let scalar = match value {
                Value::Char(value) => return Ok(Value::Char(*value)),
                Value::Int {
                    value,
                    bits,
                    signed,
                } => {
                    if *signed && signed_value(*value, *bits) < 0 {
                        return Err(error("invalid Unicode scalar", span));
                    }
                    u32::try_from(*value).ok().and_then(char::from_u32)
                }
                _ => None,
            }
            .ok_or_else(|| error("invalid Unicode scalar", span))?;
            Ok(Value::Char(scalar))
        }
        ValueType::Float { bits: 32 } => {
            let v = match value {
                Value::Int {
                    value,
                    bits,
                    signed,
                } => {
                    if *signed {
                        signed_value(*value, *bits) as f32
                    } else {
                        *value as f32
                    }
                }
                Value::Float32(v) => *v,
                Value::Float64(v) => *v as f32,
                _ => return Err(error("invalid f32 cast", span)),
            };
            Ok(Value::Float32(v))
        }
        ValueType::Float { bits: 64 } => Ok(Value::Float64(numeric_f64(value, span)?)),
        ValueType::Slice { .. } if matches!(value, Value::Array(_) | Value::List(_)) => {
            let (storage, start, len) =
                collection(value).ok_or_else(|| error("invalid array-to-slice cast", span))?;
            Ok(Value::Slice(Rc::new(SliceValue {
                storage: Rc::clone(&storage),
                start,
                len,
            })))
        }
        _ => budget.copy(value, span),
    }
}
fn binary(
    op: BinaryOp,
    left: &Value,
    right: &Value,
    budget: &mut Budget,
    span: Span,
) -> Result<Value, Diagnostic> {
    use BinaryOp::*;
    if matches!(op, Eq | Ne) {
        let equal = left == right;
        return Ok(Value::Bool(if op == Eq { equal } else { !equal }));
    }
    if matches!(left, Value::Place(_)) || matches!(right, Value::Place(_)) {
        return Err(error(
            "binary operator requires values, not reference/location handles",
            span,
        ));
    }
    match (left, right) {
        (
            Value::Int {
                value: a,
                bits,
                signed,
            },
            Value::Int { value: b, .. },
        ) => {
            let (sa, sb) = (signed_value(*a, *bits), signed_value(*b, *bits));
            let order = if *signed { sa.cmp(&sb) } else { a.cmp(b) };
            let raw = match op {
                Add => a.wrapping_add(*b),
                Sub => a.wrapping_sub(*b),
                Mul => a.wrapping_mul(*b),
                Div | Rem if *b == 0 => return Err(error("division by zero", span)),
                Div if *signed => sa.wrapping_div(sb) as u64,
                Rem if *signed => sa.wrapping_rem(sb) as u64,
                Div => a / b,
                Rem => a % b,
                BitAnd => a & b,
                BitOr => a | b,
                BitXor => a ^ b,
                Shl => a.wrapping_shl((*b as u32) % *bits as u32),
                Shr if *signed => sa.wrapping_shr((*b as u32) % *bits as u32) as u64,
                Shr => a.wrapping_shr((*b as u32) % *bits as u32),
                Lt => return Ok(Value::Bool(order.is_lt())),
                Le => return Ok(Value::Bool(!order.is_gt())),
                Gt => return Ok(Value::Bool(order.is_gt())),
                Ge => return Ok(Value::Bool(!order.is_lt())),
                _ => return Err(error("invalid integer operator", span)),
            };
            Ok(int(raw, *bits, *signed))
        }
        (Value::Float32(a), Value::Float32(b)) => {
            // These are f32 operators, not f64 computation followed by storage rounding.
            Ok(match op {
                Add => Value::Float32(a + b),
                Sub => Value::Float32(a - b),
                Mul => Value::Float32(a * b),
                Div | Rem if *b == 0.0 => return Err(error("division by zero", span)),
                Div => Value::Float32(a / b),
                Rem => Value::Float32(a % b),
                Lt => Value::Bool(a < b),
                Le => Value::Bool(a <= b),
                Gt => Value::Bool(a > b),
                Ge => Value::Bool(a >= b),
                _ => return Err(error("invalid f32 operator", span)),
            })
        }
        (Value::Float64(a), Value::Float64(b)) => Ok(match op {
            Add => Value::Float64(a + b),
            Sub => Value::Float64(a - b),
            Mul => Value::Float64(a * b),
            Div | Rem if *b == 0.0 => return Err(error("division by zero", span)),
            Div => Value::Float64(a / b),
            Rem => Value::Float64(a % b),
            Lt => Value::Bool(a < b),
            Le => Value::Bool(a <= b),
            Gt => Value::Bool(a > b),
            Ge => Value::Bool(a >= b),
            _ => return Err(error("invalid f64 operator", span)),
        }),
        (Value::Char(a), Value::Char(b)) => Ok(match op {
            Lt => Value::Bool(a < b),
            Le => Value::Bool(a <= b),
            Gt => Value::Bool(a > b),
            Ge => Value::Bool(a >= b),
            _ => return Err(error("invalid char operator", span)),
        }),
        (Value::Bool(a), Value::Bool(b)) => Ok(match op {
            And => Value::Bool(*a && *b),
            Or => Value::Bool(*a || *b),
            _ => return Err(error("invalid bool operator", span)),
        }),
        (Value::String(a), Value::String(b)) => Ok(match op {
            Add => budget.string_parts(&[a, b], span)?,
            Lt => Value::Bool(a < b),
            Le => Value::Bool(a <= b),
            Gt => Value::Bool(a > b),
            Ge => Value::Bool(a >= b),
            _ => return Err(error("invalid string operator", span)),
        }),
        _ => Err(error("invalid binary operands", span)),
    }
}

#[cfg(test)]
mod step_tests {
    use super::*;

    struct Counter {
        executed: u64,
        fail: bool,
        calls: usize,
    }
    impl NativeDispatcher for Counter {
        fn call(
            &mut self,
            _: &Module,
            _: FunctionId,
            _: &[Value],
            executed_steps: &mut u64,
        ) -> Result<Option<Value>, Diagnostic> {
            assert_eq!(*executed_steps, 0);
            self.calls += 1;
            *executed_steps = self.executed;
            if self.fail {
                Err(Diagnostic::new("native failure", Span::new(1, 2)))
            } else {
                Ok(None)
            }
        }
    }
    fn module() -> Module {
        Module {
            version: FORMAT_VERSION,
            entry: 0,
            functions: vec![],
            layouts: vec![],
        }
    }
    #[test]
    fn native_errors_count_work_before_propagation_even_at_saturation() {
        for executed in [0, 7, u64::MAX - 1, u64::MAX] {
            let mut native = Counter {
                executed,
                fail: true,
                calls: 0,
            };
            let mut steps = 2; // The caller already counted its Call instruction.
            let result = dispatch_native(&mut native, &module(), 0, &[], &mut steps);
            assert_eq!(
                result.unwrap_err(),
                Diagnostic::new("native failure", Span::new(1, 2))
            );
            assert_eq!(steps, 2u64.saturating_add(executed));
            assert_eq!(native.calls, 1, "terminal native errors are never replayed");
        }
    }
    #[test]
    fn native_observations_start_at_zero_and_accumulate_without_a_limit() {
        let mut native = Counter {
            executed: 2,
            fail: false,
            calls: 0,
        };
        for initial in [0, u64::MAX - 1, u64::MAX] {
            let mut steps = initial;
            assert!(
                dispatch_native(&mut native, &module(), 0, &[], &mut steps)
                    .unwrap()
                    .is_none()
            );
            assert_eq!(steps, initial.saturating_add(2));
        }
        assert_eq!(native.calls, 3);
    }
}
