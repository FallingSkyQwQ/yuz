use super::{ir::*, verify};
use crate::ast::{BinaryOp, Diagnostic, Span, UnaryOp};
use std::{
    cell::{Cell, RefCell},
    fmt,
    mem::size_of,
    ops::Deref,
    rc::Rc,
};

const MAX_HEAP_BYTES: usize = 64 * 1024 * 1024;
const MAX_LIVE_SLOTS: usize = 1_048_576;
const MAX_FRAMES: usize = 65_536;
type Storage = Rc<HeapStorage>;
const RC_HEADER_BYTES: usize = 2 * size_of::<usize>();

/// A shared counter only, not an allocation registry. Receipts keep it alive
/// after execution, including while a returned Value or inspection alias lives.
/// Reusing it across runs shares one live heap limit across those runs.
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
}
impl Receipt {
    fn reserve(stats: &MemoryStats, bytes: usize, span: Span) -> Result<Self, Diagnostic> {
        let counters = &stats.counters;
        let live = counters
            .live_bytes
            .get()
            .checked_add(bytes)
            .ok_or_else(|| error("allocation size overflow", span))?;
        if live > MAX_HEAP_BYTES {
            return Err(error("live heap allocation exceeds 64 MiB limit", span));
        }
        counters.live_bytes.set(live);
        counters
            .peak_live_bytes
            .set(counters.peak_live_bytes.get().max(live));
        counters
            .live_allocations
            .set(counters.live_allocations.get() + 1);
        Ok(Self {
            counters: Rc::clone(counters),
            bytes,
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
        if live > MAX_HEAP_BYTES {
            return Err(error("live heap allocation exceeds 64 MiB limit", span));
        }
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
struct HeapStorage {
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

/// Cloning a public value clones handles. Bytecode Copy/arguments/returns/index
/// use a separate, bounded value-copy operation for arrays (slices alias).
#[derive(Clone, Debug)]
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
    List(Rc<HeapList>),
    Array(ArrayValue),
    Slice(SliceValue),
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
    /// Inspection snapshot of element handles; no backing mutation is exposed.
    pub fn elements(&self) -> Option<Vec<Value>> {
        let (storage, start, len) = collection(self)?;
        let data = storage.try_borrow().ok()?;
        Some(data.get(start..start.checked_add(len)?)?.to_vec())
    }
}
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Unit, Self::Unit) | (Self::Null, Self::Null) => true,
            (Self::Bool(a), Self::Bool(b)) => a == b,
            (Self::Char(a), Self::Char(b)) => a == b,
            (
                Self::Int {
                    value: a,
                    bits: ab,
                    signed: as_,
                },
                Self::Int {
                    value: b,
                    bits: bb,
                    signed: bs,
                },
            ) => a == b && ab == bb && as_ == bs,
            (Self::Float32(a), Self::Float32(b)) => a == b,
            (Self::Float64(a), Self::Float64(b)) => a == b,
            (Self::String(a), Self::String(b)) | (Self::Error(a), Self::Error(b)) => a == b,
            (Self::List(_), Self::List(_))
            | (Self::Array(_), Self::Array(_))
            | (Self::Slice(_), Self::Slice(_)) => {
                let (Some((a, ai, an)), Some((b, bi, bn))) = (collection(self), collection(other))
                else {
                    return false;
                };
                if an != bn {
                    return false;
                }
                let (Ok(a), Ok(b)) = (a.try_borrow(), b.try_borrow()) else {
                    return false;
                };
                match (
                    a.get(ai..ai.saturating_add(an)),
                    b.get(bi..bi.saturating_add(bn)),
                ) {
                    (Some(a), Some(b)) => a == b,
                    _ => false,
                }
            }
            _ => false,
        }
    }
}
impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unit => f.write_str("()"),
            Self::Null => f.write_str("null"),
            Self::Bool(v) => write!(f, "{v}"),
            Self::Char(v) => write!(f, "{v}"),
            Self::Int {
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
            Self::Float32(v) => write!(f, "{v}"),
            Self::Float64(v) => write!(f, "{v}"),
            Self::String(v) => f.write_str(v),
            Self::Error(v) => write!(f, "Error {{ message: {v} }}"),
            Self::List(_) | Self::Array(_) | Self::Slice(_) => {
                let (storage, start, len) = collection(self).ok_or(fmt::Error)?;
                let data = storage.try_borrow().map_err(|_| fmt::Error)?;
                let end = start.checked_add(len).ok_or(fmt::Error)?;
                f.write_str("[")?;
                for (i, v) in data.get(start..end).ok_or(fmt::Error)?.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{v}")?;
                }
                f.write_str("]")
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct Execution {
    pub stdout: String,
    pub value: Value,
    pub steps: u64,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Options {
    pub call_depth_limit: usize,
}
impl Default for Options {
    fn default() -> Self {
        Self {
            call_depth_limit: 4096,
        }
    }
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

fn error(message: impl Into<String>, span: Span) -> Diagnostic {
    Diagnostic::new(format!("VM: {}", message.into()), span)
}
fn mask(bits: u8) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else if bits == 0 {
        0
    } else {
        (1u64 << bits) - 1
    }
}
fn signed_value(raw: u64, bits: u8) -> i64 {
    if bits >= 64 {
        raw as i64
    } else if bits == 0 {
        0
    } else {
        ((raw << (64 - bits)) as i64) >> (64 - bits)
    }
}
fn int(raw: u64, bits: u8, signed: bool) -> Value {
    Value::Int {
        value: raw & mask(bits),
        bits,
        signed,
    }
}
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
fn index(value: &Value, span: Span) -> Result<usize, Diagnostic> {
    let Value::Int {
        value,
        bits,
        signed,
    } = value
    else {
        return Err(error("index is not integer", span));
    };
    if *signed && signed_value(*value, *bits) < 0 {
        return Err(error("negative index or slice bound", span));
    }
    usize::try_from(*value).map_err(|_| error("index exceeds platform range", span))
}
struct Budget {
    stats: MemoryStats,
}
impl Budget {
    fn values(&mut self, len: usize, span: Span) -> Result<(Vec<Value>, Receipt), Diagnostic> {
        if len > verify::MAX_ELEMENTS {
            return Err(error("collection exceeds element limit", span));
        }
        let allocation_bytes = |capacity: usize| {
            capacity
                .checked_mul(size_of::<Value>())
                .and_then(|n| n.checked_add(size_of::<HeapStorage>() + RC_HEADER_BYTES))
                .ok_or_else(|| error("collection allocation overflow", span))
        };
        let mut receipt = Receipt::reserve(&self.stats, allocation_bytes(len)?, span)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(len)
            .map_err(|_| error("collection allocation failed", span))?;
        receipt.resize(allocation_bytes(values.capacity())?, span)?;
        Ok((values, receipt))
    }
    fn list(&mut self, storage: Storage, span: Span) -> Result<Value, Diagnostic> {
        let receipt = Receipt::reserve(&self.stats, size_of::<HeapList>() + RC_HEADER_BYTES, span)?;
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
        let Some((storage, start, len)) = collection(value) else {
            return self.copy(value, span);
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
                self.copy(value, span)?
            });
        }
        let storage = Rc::new(HeapStorage {
            data: RefCell::new(values),
            _receipt: receipt,
        });
        if !deep {
            return Ok(Value::Slice(SliceValue {
                storage,
                start: 0,
                len,
            }));
        }
        match value {
            Value::List(_) => self.list(storage, span),
            Value::Array(_) => Ok(Value::Array(ArrayValue { storage })),
            Value::Slice(_) => Ok(Value::Slice(SliceValue {
                storage,
                start: 0,
                len,
            })),
            _ => unreachable!(),
        }
    }
    fn push(&mut self, list: &Rc<HeapList>, value: Value, span: Span) -> Result<(), Diagnostic> {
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
        if len >= verify::MAX_ELEMENTS {
            return Err(error("List exceeds element limit", span));
        }
        if len == capacity {
            let capacity = len.saturating_mul(2).max(1).min(verify::MAX_ELEMENTS);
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
        list.len.set(len + 1);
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
        if len > verify::MAX_STRING_BYTES {
            return Err(error("string exceeds 16 MiB limit", span));
        }
        let mut receipt = Receipt::reserve(&self.stats, string_allocation_bytes(len, span)?, span)?;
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
        if len > verify::MAX_STRING_BYTES {
            return Err(error("string exceeds 16 MiB limit", span));
        }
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
            span,
        )?;
        let data = source.to_lowercase();
        receipt.resize(string_allocation_bytes(data.capacity(), span)?, span)?;
        Ok(managed_string(data, receipt))
    }
    fn split(&mut self, source: &str, separator: &str, span: Span) -> Result<Value, Diagnostic> {
        let parts = source.split(separator);
        let len = parts.clone().take(verify::MAX_ELEMENTS + 1).count();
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
    fn copy(&mut self, value: &Value, span: Span) -> Result<Value, Diagnostic> {
        if let Value::Array(a) = value {
            let data = a
                .storage
                .try_borrow()
                .map_err(|_| error("array backing is borrowed", span))?;
            let (mut values, receipt) = self.values(data.len(), span)?;
            for v in data.iter() {
                values.push(self.copy(v, span)?);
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
        | Builtin::Exp
        | Builtin::Log => {
            let x = numeric_f64(first, span)?;
            Value::Float64(match builtin {
                Builtin::Floor => x.floor(),
                Builtin::Ceil => x.ceil(),
                Builtin::Round => x.round(),
                Builtin::Pow => x.powf(numeric_f64(frame.get(args[1], span)?, span)?),
                Builtin::Sin => x.sin(),
                Builtin::Cos => x.cos(),
                Builtin::Exp => x.exp(),
                Builtin::Log => x.ln(),
                _ => unreachable!(),
            })
        }
        Builtin::Contains => Value::Bool(text(0)?.contains(text(1)?)),
        Builtin::StartsWith => Value::Bool(text(0)?.starts_with(text(1)?)),
        Builtin::EndsWith => Value::Bool(text(0)?.ends_with(text(1)?)),
        Builtin::Trim => budget.string(text(0)?.trim(), span)?,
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
        Builtin::Join => budget.join(first, text(1)?, span)?,
        _ => return Err(error("unexpected standard builtin", span)),
    })
}

const MAX_CONTROL_RECORDS: usize = 65_536;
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
    Handler { start: usize },
    Cleanup { saved: Pending },
}
fn reserve_control(frame: &mut Frame, units: usize, span: Span) -> Result<(), Diagnostic> {
    if units >= MAX_CONTROL_RECORDS {
        return Err(error("control record limit reached", span));
    }
    frame
        .controls
        .try_reserve(1)
        .map_err(|_| error("control allocation failed", span))
}
fn unwind(
    module: &Module,
    frames: &mut Vec<Frame>,
    live_slots: &mut usize,
    units: &mut usize,
    pending: &mut Option<Pending>,
    steps: u64,
    stdout: &mut String,
) -> Result<Option<Execution>, Diagnostic> {
    while pending.is_some() {
        let frame = frames.last_mut().expect("unwind has an activation");
        let function = &module.functions[frame.function];
        if let Some(Pending::Jump { target, depth }) = pending {
            if frame.controls.len() == *depth {
                frame.pc = *target;
                *pending = None;
                return Ok(None);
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
                        if let Err(d) = reserve_control(frame, *units, span) {
                            *pending = Some(Pending::Diagnostic(d));
                            continue;
                        }
                        frame.controls.push(Control::Cleanup {
                            saved: pending.take().unwrap(),
                        });
                        *units += 1;
                        frame.pc = body + 1;
                        return Ok(None);
                    }
                    if let Op::ScopeEnter { owned, .. } = &function.code[start].op {
                        for &r in owned.iter().rev() {
                            frame.registers[r as usize] = None;
                        }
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
                        return Ok(None);
                    }
                }
                // A failure in cleanup replaces the saved pending transfer.
                // Inner handlers have already had their chance to catch it.
                Control::Cleanup { .. } => {}
            }
            continue;
        }
        let dst = frame.return_dst;
        *live_slots -= frame.registers.len();
        frames.pop();
        match pending.take().unwrap() {
            Pending::Return(value) => {
                if let Some(caller) = frames.last_mut() {
                    caller.set(
                        dst.expect("callee return destination"),
                        value,
                        function.span,
                    )?;
                    return Ok(None);
                }
                return Ok(Some(Execution {
                    stdout: std::mem::take(stdout),
                    value,
                    steps,
                }));
            }
            Pending::Throw(value, span) if frames.is_empty() => {
                let Value::Error(message) = value else {
                    return Err(error("invalid thrown value", span));
                };
                return Err(Diagnostic::new(format!("uncaught Error: {message}"), span));
            }
            Pending::Diagnostic(d) if frames.is_empty() => return Err(d),
            signal @ (Pending::Throw(..) | Pending::Diagnostic(_)) => *pending = Some(signal),
            Pending::Jump { .. } => {
                return Err(error("invalid unwind target depth", function.span));
            }
        }
    }
    Ok(None)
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
        if bytes.len() > verify::MAX_STRING_BYTES {
            return Err(error("string exceeds 16 MiB limit", span));
        }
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
    let mut receipt = Receipt::reserve(&budget.stats, string_allocation_bytes(0, span)?, span)?;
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
        if len > verify::MAX_STRING_BYTES {
            return Err(error("string exceeds 16 MiB limit", span));
        }
        if len > bytes.capacity() {
            // Geometric growth remains capped; reserve_exact avoids Vec's
            // unbounded doubling at the upper limit.
            let capacity = len
                .max(bytes.capacity().saturating_mul(2))
                .min(verify::MAX_STRING_BYTES);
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
    return_dst: Option<Register>,
    controls: Vec<Control>,
}
impl Frame {
    fn new(
        function: usize,
        f: &Function,
        args: Vec<Value>,
        return_dst: Option<Register>,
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
            return_dst,
            controls: Vec::new(),
        })
    }
    fn get(&self, r: Register, span: Span) -> Result<&Value, Diagnostic> {
        self.registers
            .get(r as usize)
            .and_then(Option::as_ref)
            .ok_or_else(|| error("invalid or uninitialized register", span))
    }
    fn set(&mut self, r: Register, value: Value, span: Span) -> Result<(), Diagnostic> {
        let slot = self
            .registers
            .get_mut(r as usize)
            .ok_or_else(|| error("register out of bounds", span))?;
        *slot = Some(value);
        Ok(())
    }
}
struct Output<'a> {
    text: &'a mut String,
}
impl fmt::Write for Output<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let len = self.text.len().checked_add(s.len()).ok_or(fmt::Error)?;
        if len > verify::MAX_STRING_BYTES {
            return Err(fmt::Error);
        }
        self.text.try_reserve(s.len()).map_err(|_| fmt::Error)?;
        self.text.push_str(s);
        Ok(())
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
fn execute_inner(
    module: &Module,
    options: &Options,
    mut dispatcher: Option<&mut dyn NativeDispatcher>,
    stats: MemoryStats,
    resources: &std::collections::BTreeMap<String, Vec<u8>>,
) -> Result<Execution, Diagnostic> {
    verify::verify(module)?;
    // Retain only target depths, not full verifier CFG/context matrices.
    let depths = module
        .functions
        .iter()
        .map(|f| {
            Ok(super::control::analyze(module, f)?
                .contexts
                .iter()
                .map(Vec::len)
                .collect::<Vec<_>>())
        })
        .collect::<Result<Vec<_>, Diagnostic>>()?;
    let managed = module
        .functions
        .iter()
        .map(|f| {
            f.code.iter().any(|i| {
                matches!(
                    i.op,
                    Op::Throws
                        | Op::Panic { .. }
                        | Op::ErrorNew { .. }
                        | Op::ErrorMessage { .. }
                        | Op::Throw { .. }
                        | Op::ReadText { .. }
                        | Op::ScopeEnter { .. }
                        | Op::ScopeExit
                        | Op::HandlerEnter { .. }
                        | Op::HandlerExit
                        | Op::Defer { .. }
                        | Op::CleanupEnd
                        | Op::Transfer { .. }
                )
            })
        })
        .collect::<Vec<_>>();
    let entry = module.entry as usize;
    let span = module.functions[entry].span;
    if options.call_depth_limit == 0 {
        return Err(error("call depth limit reached before entry", span));
    }
    let mut frames = vec![Frame::new(
        entry,
        &module.functions[entry],
        vec![],
        None,
        span,
    )?];
    let mut live_slots = module.functions[entry].registers.len();
    let mut budget = Budget { stats };
    let (mut stdout, mut steps) = (String::new(), 0u64);
    let mut pending = None;
    let mut control_units = 0usize;
    loop {
        if pending.is_some() {
            if let Some(result) = unwind(
                module,
                &mut frames,
                &mut live_slots,
                &mut control_units,
                &mut pending,
                steps,
                &mut stdout,
            )? {
                return Ok(result);
            }
        }
        let result = (|| -> Result<(), Diagnostic> {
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
                Op::Throws => {}
                Op::Panic { src } => {
                    let mut message = String::from("panic: ");
                    fmt::write(
                        &mut Output { text: &mut message },
                        format_args!("{}", frame.get(*src, span)?),
                    )
                    .map_err(|_| {
                        error(
                            "panic message exceeds 16 MiB limit or allocation failed",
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
                    let Value::Error(message) = frame.get(*src, span)? else {
                        return Err(error("message requires Error", span));
                    };
                    frame.set(*dst, Value::String(Rc::clone(message)), span)?;
                }
                Op::Throw { src } => {
                    pending = Some(Pending::Throw(frame.get(*src, span)?.clone(), span));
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
                Op::ScopeEnter { .. } => {
                    reserve_control(frame, control_units, span)?;
                    frame.controls.push(Control::Scope {
                        start: frame.pc - 1,
                        defers: Vec::new(),
                    });
                    control_units += 1;
                }
                Op::ScopeExit => {
                    pending = Some(Pending::Jump {
                        target: frame.pc,
                        depth: frame.controls.len() - 1,
                    })
                }
                Op::HandlerEnter { .. } => {
                    reserve_control(frame, control_units, span)?;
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
                    if control_units >= MAX_CONTROL_RECORDS {
                        return Err(error("control record limit reached", span));
                    }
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
                        depth: depths[frame.function][*target as usize],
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
                    if matches!(instruction.op, Op::Unwrap { .. }) && matches!(value, Value::Null) {
                        return Err(error("checked unwrap of null", span));
                    }
                    let value = budget.copy(value, span)?;
                    frame.set(*dst, value, span)?;
                }
                Op::UnwrapAlias { dst, src } => {
                    let value = frame.get(*src, span)?;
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
                Op::Jump { target } => frame.pc = *target as usize,
                Op::Branch {
                    condition,
                    if_true,
                    if_false,
                } => {
                    let Value::Bool(condition) = frame.get(*condition, span)? else {
                        return Err(error("branch condition is not bool", span));
                    };
                    frame.pc = if *condition {
                        *if_true as usize
                    } else {
                        *if_false as usize
                    };
                }
                Op::Call {
                    dst,
                    function: id,
                    args,
                } => {
                    let id = *id as usize;
                    let callee = &module.functions[id];
                    let next_slots = live_slots
                        .checked_add(callee.registers.len())
                        .ok_or_else(|| error("live register count overflow", span))?;
                    // Preserve the ordinary VM path's pre-copy limit checks. A
                    // native success does not need another VM frame or its slots.
                    if dispatcher.is_none() || managed[id] {
                        if frames.len() >= options.call_depth_limit.min(MAX_FRAMES) {
                            return Err(error("call depth limit reached", span));
                        }
                        if next_slots > MAX_LIVE_SLOTS {
                            return Err(error("live register limit reached", span));
                        }
                    }
                    let mut values = Vec::new();
                    values
                        .try_reserve_exact(args.len())
                        .map_err(|_| error("call argument allocation failed", span))?;
                    let caller = frames.last().ok_or_else(|| error("missing caller", span))?;
                    for r in args {
                        values.push(budget.copy(caller.get(*r, span)?, span)?);
                    }
                    if !managed[id]
                        && let Some(native) = dispatcher.as_deref_mut()
                    {
                        let result =
                            dispatch_native(native, module, id as FunctionId, &values, &mut steps);
                        if let Some(value) = result? {
                            if !value_matches_type(&value, &callee.return_type) {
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
                            return Ok(());
                        }
                        if frames.len() >= options.call_depth_limit.min(MAX_FRAMES) {
                            return Err(error("call depth limit reached", span));
                        }
                        if next_slots > MAX_LIVE_SLOTS {
                            return Err(error("live register limit reached", span));
                        }
                    }
                    let next = Frame::new(id, callee, values, Some(*dst), span)?;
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
                    budget.push(list, value, span)?;
                    frame.set(*dst, Value::Unit, span)?;
                }
                Op::Clone { dst, src } => {
                    let value = budget.snapshot(frame.get(*src, span)?, true, 0, span)?;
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
                Op::Slice {
                    dst,
                    base,
                    start,
                    end,
                    inclusive,
                } => {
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
                    let v = Value::Slice(SliceValue {
                        storage: Rc::clone(&storage),
                        start: slice_start,
                        len: slice_len,
                    });
                    frame.set(*dst, v, span)?;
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
                            fmt::write(&mut Output { text: &mut stdout }, format_args!("{value}"))
                                .map_err(|_| {
                                    error("stdout exceeds 16 MiB limit or allocation failed", span)
                                })?;
                            if *builtin == Builtin::Println {
                                fmt::Write::write_str(&mut Output { text: &mut stdout }, "\n")
                                    .map_err(|_| {
                                        error(
                                            "stdout exceeds 16 MiB limit or allocation failed",
                                            span,
                                        )
                                    })?;
                            }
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
fn value_matches_type(value: &Value, ty: &ValueType) -> bool {
    match (value, ty) {
        (Value::Null, ValueType::Nullable(_)) => true,
        (value, ValueType::Nullable(inner)) => value_matches_type(value, inner),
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
        (Value::String(s), ValueType::String) | (Value::Error(s), ValueType::Error) => {
            s.len() <= verify::MAX_STRING_BYTES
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
            values.iter().all(|v| value_matches_type(v, element))
        }
        (Value::List(_), ValueType::List { element })
        | (Value::Slice(_), ValueType::Slice { element }) => {
            let Some((storage, start, len)) = collection(value) else {
                return false;
            };
            if len > verify::MAX_ELEMENTS {
                return false;
            }
            let Ok(data) = storage.try_borrow() else {
                return false;
            };
            let Some(values) = data.get(start..start.saturating_add(len)) else {
                return false;
            };
            values.iter().all(|v| value_matches_type(v, element))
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
        _ => return Err(error("abs requires numeric value", span)),
    })
}
fn cast(
    value: &Value,
    ty: &ValueType,
    budget: &mut Budget,
    span: Span,
) -> Result<Value, Diagnostic> {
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
            Ok(Value::Slice(SliceValue {
                storage: Rc::clone(&storage),
                start,
                len,
            }))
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
