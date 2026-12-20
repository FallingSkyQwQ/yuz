use super::emit::{self, ListElementKind};
use crate::ast::{Diagnostic, Span};
use crate::vm::{
    execute::{
        self, EnumValue, Execution, HeapList, HeapStorage, HeapString, NativeDispatcher,
        Options, SliceValue, StructValue, Value,
    },
    ir::{EnumVariant, Function, FunctionId, Module, Op, StructField, ValueType},
};
use libloading::Library;
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    ffi::{CStr, CString, c_char, c_int, c_uint, c_void},
    marker::PhantomData,
    path::{Path, PathBuf},
    ptr,
    rc::Rc,
    sync::mpsc,
    thread::{self, JoinHandle},
};
type Handle = *mut c_void;
// LLVM callbacks have process lifetime; do not unload their library early.
static APIS: std::sync::OnceLock<std::sync::Mutex<BTreeMap<PathBuf, std::sync::Arc<Api>>>> =
    std::sync::OnceLock::new();
fn shared_api(path: &Path) -> Result<std::sync::Arc<Api>, Diagnostic> {
    let path = if is_linked(path) {
        path.to_owned()
    } else {
        path.canonicalize().map_err(|e| error(e.to_string()))?
    };
    let mut apis = APIS
        .get_or_init(|| std::sync::Mutex::new(BTreeMap::new()))
        .lock()
        .map_err(|_| error("library cache lock poisoned"))?;
    if let Some(api) = apis.get(&path) {
        return Ok(api.clone());
    }
    let api = std::sync::Arc::new(Api::load(&path)?);
    apis.insert(path, api.clone());
    Ok(api)
}
static TARGET_INIT: std::sync::Mutex<()> = std::sync::Mutex::new(());
// Host runtime wrappers for floating-point math, remainder, immutable native
// String ownership/operations and supported native List ownership/operations.
// The JIT registers these as absolute symbols (@yuz_rt_*) in the main JITDylib
// so emitted kernels never need dynamic libm symbol lookup. String and List
// handles are raw `Rc<HeapString>`/`Rc<HeapList>` pointers: retain/release
// adjust one strong count and are null-safe, while allocating helpers return a
// new owned pointer. Native String/List allocations reserve receipts against
// the active VM MemoryStats and resource limits (installed on this thread by
// the VM run or direct entry); a detached default budget applies only to
// unmanaged direct Dispatcher calls. List element slots use the
// deterministic kind codes defined in `emit::list_kind`. Direct native calls
// include recursion: every kernel invocation receives a four-u64 `NativeState`
// through the third ABI pointer (steps, base VM depth, configured VM limit,
// current native depth), and call sites enforce both the configured logical
// call-depth limit and `emit::NATIVE_CALL_DEPTH_LIMIT` before entering a callee.
extern "C" fn yuz_rt_sin_f64(x: f64) -> f64 {
    x.sin()
}
extern "C" fn yuz_rt_cos_f64(x: f64) -> f64 {
    x.cos()
}
extern "C" fn yuz_rt_tan_f64(x: f64) -> f64 {
    x.tan()
}
extern "C" fn yuz_rt_asin_f64(x: f64) -> f64 {
    x.asin()
}
extern "C" fn yuz_rt_acos_f64(x: f64) -> f64 {
    x.acos()
}
extern "C" fn yuz_rt_atan_f64(x: f64) -> f64 {
    x.atan()
}
extern "C" fn yuz_rt_exp_f64(x: f64) -> f64 {
    x.exp()
}
extern "C" fn yuz_rt_log_f64(x: f64) -> f64 {
    x.ln()
}
extern "C" fn yuz_rt_log10_f64(x: f64) -> f64 {
    x.log10()
}
extern "C" fn yuz_rt_log2_f64(x: f64) -> f64 {
    x.log2()
}
extern "C" fn yuz_rt_sinh_f64(x: f64) -> f64 {
    x.sinh()
}
extern "C" fn yuz_rt_cosh_f64(x: f64) -> f64 {
    x.cosh()
}
extern "C" fn yuz_rt_tanh_f64(x: f64) -> f64 {
    x.tanh()
}
extern "C" fn yuz_rt_pow_f64(x: f64, y: f64) -> f64 {
    x.powf(y)
}
extern "C" fn yuz_rt_atan2_f64(y: f64, x: f64) -> f64 {
    y.atan2(x)
}
extern "C" fn yuz_rt_fmod_f32(a: f32, b: f32) -> f32 {
    a % b
}
extern "C" fn yuz_rt_fmod_f64(a: f64, b: f64) -> f64 {
    a % b
}
unsafe fn string_ref<'a>(ptr: *const c_void) -> &'a str {
    if ptr.is_null() {
        ""
    } else {
        unsafe { &*(ptr as *const HeapString) }
    }
}
fn owned_string_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(Value::String(value)) => Rc::into_raw(value) as *mut c_void,
        Ok(_) => ptr::null_mut(),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
fn char_offset(source: &str, offset: usize) -> i64 {
    source[..offset].chars().count() as i64
}
extern "C" fn yuz_rt_string_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const HeapString) };
    }
    ptr
}
extern "C" fn yuz_rt_string_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const HeapString)) };
    }
}
extern "C" fn yuz_rt_string_new(bytes: *const u8, len: u64) -> *mut c_void {
    let slice: &[u8] = if len == 0 || bytes.is_null() {
        &[]
    } else {
        let Ok(len) = usize::try_from(len) else {
            return owned_string_result(execute::native_string_bytes(&[]));
        };
        unsafe { std::slice::from_raw_parts(bytes, len) }
    };
    owned_string_result(execute::native_string_bytes(slice))
}
extern "C" fn yuz_rt_string_eq(a: *const c_void, b: *const c_void) -> c_int {
    if unsafe { string_ref(a) == string_ref(b) } {
        1
    } else {
        0
    }
}
extern "C" fn yuz_rt_string_cmp(a: *const c_void, b: *const c_void) -> c_int {
    match unsafe { string_ref(a).cmp(string_ref(b)) } {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}
extern "C" fn yuz_rt_string_concat(a: *const c_void, b: *const c_void) -> *mut c_void {
    let (a, b) = unsafe { (string_ref(a), string_ref(b)) };
    owned_string_result(execute::native_string_concat(a, b))
}
extern "C" fn yuz_rt_string_char_len(ptr: *const c_void) -> i64 {
    i64::try_from(unsafe { string_ref(ptr) }.chars().count()).unwrap_or(i64::MAX)
}
extern "C" fn yuz_rt_string_char_at(ptr: *const c_void, index: i64) -> i64 {
    let Ok(index) = usize::try_from(index) else {
        return -1;
    };
    match unsafe { string_ref(ptr) }.chars().nth(index) {
        Some(value) => value as u32 as i64,
        None => -1,
    }
}
extern "C" fn yuz_rt_string_slice(
    ptr: *const c_void,
    start: i64,
    end: i64,
    flags: i32,
) -> *mut c_void {
    let source = unsafe { string_ref(ptr) };
    let has_start = flags & 1 != 0;
    let has_end = flags & 2 != 0;
    let inclusive = flags & 4 != 0;
    let len = source.chars().count();
    let start = if has_start {
        match usize::try_from(start) {
            Ok(start) => start,
            Err(_) => return std::ptr::null_mut(),
        }
    } else {
        0
    };
    let end = if has_end {
        let Ok(end) = usize::try_from(end) else {
            return std::ptr::null_mut();
        };
        if inclusive {
            match end.checked_add(1) {
                Some(end) => end,
                None => return std::ptr::null_mut(),
            }
        } else {
            end
        }
    } else if inclusive {
        return std::ptr::null_mut();
    } else {
        len
    };
    if start > end || end > len {
        return std::ptr::null_mut();
    }
    let byte_start = source
        .char_indices()
        .nth(start)
        .map(|(offset, _)| offset)
        .unwrap_or(source.len());
    let byte_end = source
        .char_indices()
        .nth(end)
        .map(|(offset, _)| offset)
        .unwrap_or(source.len());
    owned_string_result(execute::native_string_part(&source[byte_start..byte_end]))
}
extern "C" fn yuz_rt_string_contains(a: *const c_void, b: *const c_void) -> c_int {
    if unsafe { string_ref(a) }.contains(unsafe { string_ref(b) }) {
        1
    } else {
        0
    }
}
extern "C" fn yuz_rt_string_starts_with(a: *const c_void, b: *const c_void) -> c_int {
    if unsafe { string_ref(a) }.starts_with(unsafe { string_ref(b) }) {
        1
    } else {
        0
    }
}
extern "C" fn yuz_rt_string_ends_with(a: *const c_void, b: *const c_void) -> c_int {
    if unsafe { string_ref(a) }.ends_with(unsafe { string_ref(b) }) {
        1
    } else {
        0
    }
}
extern "C" fn yuz_rt_string_index_of(source: *const c_void, needle: *const c_void) -> i64 {
    let (source, needle) = unsafe { (string_ref(source), string_ref(needle)) };
    if needle.is_empty() {
        0
    } else {
        match source.find(needle) {
            Some(offset) => char_offset(source, offset),
            None => -1,
        }
    }
}
extern "C" fn yuz_rt_string_last_index_of(source: *const c_void, needle: *const c_void) -> i64 {
    let (source, needle) = unsafe { (string_ref(source), string_ref(needle)) };
    if needle.is_empty() {
        i64::try_from(source.chars().count()).unwrap_or(i64::MAX)
    } else {
        match source.rfind(needle) {
            Some(offset) => char_offset(source, offset),
            None => -1,
        }
    }
}
extern "C" fn yuz_rt_string_trim(ptr: *const c_void) -> *mut c_void {
    owned_string_result(execute::native_string_part(unsafe { string_ref(ptr) }.trim()))
}
extern "C" fn yuz_rt_string_trim_start(ptr: *const c_void) -> *mut c_void {
    owned_string_result(execute::native_string_part(
        unsafe { string_ref(ptr) }.trim_start(),
    ))
}
extern "C" fn yuz_rt_string_trim_end(ptr: *const c_void) -> *mut c_void {
    owned_string_result(execute::native_string_part(
        unsafe { string_ref(ptr) }.trim_end(),
    ))
}
extern "C" fn yuz_rt_string_to_lower(ptr: *const c_void) -> *mut c_void {
    owned_string_result(execute::native_string_case(
        unsafe { string_ref(ptr) },
        true,
    ))
}
extern "C" fn yuz_rt_string_to_upper(ptr: *const c_void) -> *mut c_void {
    owned_string_result(execute::native_string_case(
        unsafe { string_ref(ptr) },
        false,
    ))
}
extern "C" fn yuz_rt_string_replace(
    source: *const c_void,
    from: *const c_void,
    to: *const c_void,
) -> *mut c_void {
    let (source, from, to) = unsafe { (string_ref(source), string_ref(from), string_ref(to)) };
    // Match the VM's split/enumerate flat_map replacement semantics exactly,
    // including empty patterns and Unicode byte offsets.
    owned_string_result(execute::native_string_replace(source, from, to))
}
// Slot codec: borrowed input bits become an owned Value for storage (String
// slots retain one strong reference); owned Values become output slot bits
// (String slots transfer one owned Rc reference via into_raw).
fn decode_list_slot(bits: u64, kind: i32) -> Option<Value> {
    Some(match emit::list_kind_spec(kind)? {
        ListElementKind::Unit => Value::Unit,
        ListElementKind::Bool => Value::Bool(bits != 0),
        ListElementKind::Char => Value::Char(u32::try_from(bits).ok().and_then(char::from_u32)?),
        ListElementKind::Int {
            bits: width,
            signed,
        } => {
            let mask = if width == 64 {
                u64::MAX
            } else {
                (1u64 << width) - 1
            };
            Value::Int {
                value: bits & mask,
                bits: width,
                signed,
            }
        }
        ListElementKind::Float32 => Value::Float32(f32::from_bits(bits as u32)),
        ListElementKind::Float64 => Value::Float64(f64::from_bits(bits)),
        ListElementKind::String => {
            if bits == 0 {
                return None;
            }
            let pointer = bits as usize as *const HeapString;
            unsafe { Rc::increment_strong_count(pointer) };
            Value::String(unsafe { Rc::from_raw(pointer) })
        }
    })
}
fn encode_list_slot(value: Value, kind: i32) -> Option<u64> {
    Some(match emit::list_kind_spec(kind)? {
        ListElementKind::Unit => match value {
            Value::Unit => 0,
            _ => return None,
        },
        ListElementKind::Bool => match value {
            Value::Bool(value) => u64::from(value),
            _ => return None,
        },
        ListElementKind::Char => match value {
            Value::Char(value) => u64::from(value as u32),
            _ => return None,
        },
        ListElementKind::Int {
            bits: width,
            signed,
        } => match value {
            Value::Int {
                value,
                bits,
                signed: is_signed,
            } if bits == width && is_signed == signed => {
                let mask = if width == 64 {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                value & mask
            }
            _ => return None,
        },
        ListElementKind::Float32 => match value {
            Value::Float32(value) => u64::from(value.to_bits()),
            _ => return None,
        },
        ListElementKind::Float64 => match value {
            Value::Float64(value) => value.to_bits(),
            _ => return None,
        },
        ListElementKind::String => match value {
            Value::String(value) => Rc::into_raw(value) as usize as u64,
            _ => return None,
        },
    })
}
extern "C" fn yuz_rt_list_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const HeapList) };
    }
    ptr
}
extern "C" fn yuz_rt_list_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const HeapList)) };
    }
}
extern "C" fn yuz_rt_list_new(slots: *const c_void, len: i64, kind: i32) -> *mut c_void {
    if emit::list_kind_spec(kind).is_none() {
        return ptr::null_mut();
    }
    let Ok(len) = usize::try_from(len) else {
        return ptr::null_mut();
    };
    let mut values = Vec::new();
    if values.try_reserve_exact(len).is_err() {
        return ptr::null_mut();
    }
    if len > 0 {
        if slots.is_null() {
            return ptr::null_mut();
        }
        let raw = unsafe { std::slice::from_raw_parts(slots as *const i64, len) };
        for &bits in raw {
            let Some(value) = decode_list_slot(bits as u64, kind) else {
                return ptr::null_mut();
            };
            values.push(value);
        }
    }
    match execute::native_list_new(values) {
        Ok(Value::List(list)) => Rc::into_raw(list) as *mut c_void,
        Ok(_) => ptr::null_mut(),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
extern "C" fn yuz_rt_list_len(ptr: *const c_void) -> i64 {
    if ptr.is_null() {
        return 0;
    }
    let list = unsafe { &*(ptr as *const HeapList) };
    i64::try_from(execute::native_list_len(list)).unwrap_or(i64::MAX)
}
extern "C" fn yuz_rt_list_get(
    ptr: *const c_void,
    index: i64,
    out_slot: *mut c_void,
    kind: i32,
) -> i32 {
    if ptr.is_null() || out_slot.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let list = unsafe { &*(ptr as *const HeapList) };
    let Ok(value) = execute::native_list_get(list, index) else {
        return 1;
    };
    let Some(bits) = encode_list_slot(value, kind) else {
        return 1;
    };
    unsafe { *(out_slot as *mut i64) = bits as i64 };
    0
}
extern "C" fn yuz_rt_list_set(ptr: *const c_void, index: i64, value_slot: i64, kind: i32) -> i32 {
    if ptr.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let Some(value) = decode_list_slot(value_slot as u64, kind) else {
        return 1;
    };
    let list = unsafe { &*(ptr as *const HeapList) };
    if execute::native_list_set(list, index, value).is_err() {
        return 1;
    }
    0
}
extern "C" fn yuz_rt_list_push(ptr: *const c_void, value_slot: i64, kind: i32) -> i32 {
    if ptr.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Some(value) = decode_list_slot(value_slot as u64, kind) else {
        return 1;
    };
    let list = unsafe { &*(ptr as *const HeapList) };
    if let Err(error) = execute::native_list_push(list, value) {
        execute::set_native_failure(&error);
        return 1;
    }
    0
}
fn owned_list_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(value) => execute::native_list_into_raw(value)
            .map(|ptr| ptr as *mut c_void)
            .unwrap_or(ptr::null_mut()),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
extern "C" fn yuz_rt_list_clone(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let list = unsafe { &*(ptr as *const HeapList) };
    owned_list_result(execute::native_list_clone(list))
}
extern "C" fn yuz_rt_string_split(a: *const c_void, b: *const c_void) -> *mut c_void {
    let (source, separator) = unsafe { (string_ref(a), string_ref(b)) };
    owned_list_result(execute::native_string_split(source, separator))
}
extern "C" fn yuz_rt_string_chars(ptr: *const c_void) -> *mut c_void {
    owned_list_result(execute::native_string_chars(unsafe { string_ref(ptr) }))
}
extern "C" fn yuz_rt_slice_join(ptr: *const c_void, sep: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let slice = unsafe { &*(ptr as *const SliceValue) };
    owned_string_result(execute::native_slice_join(
        slice,
        unsafe { string_ref(sep) },
    ))
}
fn owned_slice_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(Value::Slice(value)) => Rc::into_raw(value) as *mut c_void,
        Ok(_) => ptr::null_mut(),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
fn slice_range(len: usize, start: i64, end: i64, flags: i32) -> Option<(usize, usize)> {
    let has_start = flags & 1 != 0;
    let has_end = flags & 2 != 0;
    let inclusive = flags & 4 != 0;
    if inclusive && !has_end {
        return None;
    }
    let start = if has_start {
        usize::try_from(start).ok()?
    } else {
        0
    };
    let end = if has_end {
        let end = usize::try_from(end).ok()?;
        if inclusive {
            end.checked_add(1)?
        } else {
            end
        }
    } else {
        len
    };
    if start > end || end > len {
        return None;
    }
    Some((start, end))
}
extern "C" fn yuz_rt_slice_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const SliceValue) };
    }
    ptr
}
extern "C" fn yuz_rt_slice_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const SliceValue)) };
    }
}
extern "C" fn yuz_rt_slice_len(ptr: *const c_void) -> i64 {
    if ptr.is_null() {
        return 0;
    }
    let slice = unsafe { &*(ptr as *const SliceValue) };
    i64::try_from(execute::native_slice_len(slice)).unwrap_or(i64::MAX)
}
extern "C" fn yuz_rt_slice_from_list(
    ptr: *const c_void,
    start: i64,
    end: i64,
    flags: i32,
) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let list = unsafe { &*(ptr as *const HeapList) };
    let Some((start, end)) = slice_range(execute::native_list_len(list), start, end, flags) else {
        return ptr::null_mut();
    };
    owned_slice_result(execute::native_slice_from_list(list, start, end))
}
extern "C" fn yuz_rt_slice_from_slice(
    ptr: *const c_void,
    start: i64,
    end: i64,
    flags: i32,
) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let slice = unsafe { &*(ptr as *const SliceValue) };
    let Some((start, end)) = slice_range(execute::native_slice_len(slice), start, end, flags)
    else {
        return ptr::null_mut();
    };
    owned_slice_result(execute::native_slice_from_slice(slice, start, end))
}
extern "C" fn yuz_rt_slice_from_list_whole(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let list = unsafe { &*(ptr as *const HeapList) };
    owned_slice_result(execute::native_slice_from_list_whole(list))
}
extern "C" fn yuz_rt_slice_get(
    ptr: *const c_void,
    index: i64,
    out_slot: *mut c_void,
    kind: i32,
) -> i32 {
    if ptr.is_null() || out_slot.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let slice = unsafe { &*(ptr as *const SliceValue) };
    let Ok(value) = execute::native_slice_get(slice, index) else {
        return 1;
    };
    let Some(bits) = encode_list_slot(value, kind) else {
        return 1;
    };
    unsafe { *(out_slot as *mut i64) = bits as i64 };
    0
}
extern "C" fn yuz_rt_slice_set(
    ptr: *const c_void,
    index: i64,
    value_slot: i64,
    kind: i32,
) -> i32 {
    if ptr.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let Some(value) = decode_list_slot(value_slot as u64, kind) else {
        return 1;
    };
    let slice = unsafe { &*(ptr as *const SliceValue) };
    if execute::native_slice_set(slice, index, value).is_err() {
        return 1;
    }
    0
}
fn owned_array_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(value) => execute::native_array_into_raw(value)
            .map(|ptr| ptr as *mut c_void)
            .unwrap_or(ptr::null_mut()),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
extern "C" fn yuz_rt_array_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const HeapStorage) };
    }
    ptr
}
extern "C" fn yuz_rt_array_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const HeapStorage)) };
    }
}
extern "C" fn yuz_rt_array_new(slots: *const c_void, len: i64, kind: i32) -> *mut c_void {
    if emit::list_kind_spec(kind).is_none() {
        return ptr::null_mut();
    }
    let Ok(len) = usize::try_from(len) else {
        execute::set_native_failure_message("Array length out of range");
        return ptr::null_mut();
    };
    let mut values = Vec::new();
    if values.try_reserve_exact(len).is_err() {
        execute::set_native_failure_message("Array allocation failed");
        return ptr::null_mut();
    }
    if len > 0 {
        if slots.is_null() {
            return ptr::null_mut();
        }
        let raw = unsafe { std::slice::from_raw_parts(slots as *const i64, len) };
        for &bits in raw {
            let Some(value) = decode_list_slot(bits as u64, kind) else {
                return ptr::null_mut();
            };
            values.push(value);
        }
    }
    owned_array_result(execute::native_array_new(values))
}
extern "C" fn yuz_rt_array_len(ptr: *const c_void) -> i64 {
    if ptr.is_null() {
        return 0;
    }
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    i64::try_from(execute::native_array_len(storage)).unwrap_or(i64::MAX)
}
extern "C" fn yuz_rt_array_clone(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    owned_array_result(execute::native_array_clone(storage))
}
extern "C" fn yuz_rt_array_get(
    ptr: *const c_void,
    index: i64,
    out_slot: *mut c_void,
    kind: i32,
) -> i32 {
    if ptr.is_null() || out_slot.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    let Ok(value) = execute::native_array_get(storage, index) else {
        return 1;
    };
    let Some(bits) = encode_list_slot(value, kind) else {
        return 1;
    };
    unsafe { *(out_slot as *mut i64) = bits as i64 };
    0
}
extern "C" fn yuz_rt_array_set(
    ptr: *const c_void,
    index: i64,
    value_slot: i64,
    kind: i32,
) -> i32 {
    if ptr.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(index) = usize::try_from(index) else {
        return 1;
    };
    let Some(value) = decode_list_slot(value_slot as u64, kind) else {
        return 1;
    };
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    if execute::native_array_set(storage, index, value).is_err() {
        return 1;
    }
    0
}
extern "C" fn yuz_rt_slice_from_array(
    ptr: *const c_void,
    start: i64,
    end: i64,
    flags: i32,
) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    let Some((start, end)) = slice_range(execute::native_array_len(storage), start, end, flags)
    else {
        return ptr::null_mut();
    };
    owned_slice_result(execute::native_slice_from_array(storage, start, end))
}
extern "C" fn yuz_rt_slice_from_array_whole(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let storage = unsafe { &*(ptr as *const HeapStorage) };
    owned_slice_result(execute::native_slice_from_array_whole(storage))
}
fn owned_struct_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(value) => execute::native_struct_into_raw(value)
            .map(|ptr| ptr as *mut c_void)
            .unwrap_or(ptr::null_mut()),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
extern "C" fn yuz_rt_struct_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const StructValue) };
    }
    ptr
}
extern "C" fn yuz_rt_struct_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const StructValue)) };
    }
}
fn descriptor_type(kind: i32) -> Option<ValueType> {
    Some(match emit::list_kind_spec(kind)? {
        emit::ListElementKind::Unit => ValueType::Unit,
        emit::ListElementKind::Bool => ValueType::Bool,
        emit::ListElementKind::Char => ValueType::Char,
        emit::ListElementKind::Int { bits, signed } => ValueType::Int { bits, signed },
        emit::ListElementKind::Float32 => ValueType::Float { bits: 32 },
        emit::ListElementKind::Float64 => ValueType::Float { bits: 64 },
        emit::ListElementKind::String => ValueType::String,
    })
}
fn read_u32(bytes: &[u8], offset: &mut usize) -> Option<u32> {
    let end = offset.checked_add(4)?;
    let slice = bytes.get(*offset..end)?;
    *offset = end;
    Some(u32::from_le_bytes(slice.try_into().ok()?))
}
fn read_bytes<'a>(bytes: &'a [u8], offset: &mut usize, len: usize) -> Option<&'a [u8]> {
    let end = offset.checked_add(len)?;
    let slice = bytes.get(*offset..end)?;
    *offset = end;
    Some(slice)
}
fn parse_struct_descriptor(bytes: &[u8], field_count: usize) -> Option<ValueType> {
    let mut offset = 0usize;
    let symbol = read_u32(bytes, &mut offset)?;
    let name_len = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
    let name = String::from_utf8(read_bytes(bytes, &mut offset, name_len)?.to_vec()).ok()?;
    let fields_len = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
    if fields_len != field_count {
        return None;
    }
    let mut fields = Vec::new();
    fields.try_reserve_exact(fields_len).ok()?;
    for _ in 0..fields_len {
        let field_name_len = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
        let field_name =
            String::from_utf8(read_bytes(bytes, &mut offset, field_name_len)?.to_vec()).ok()?;
        let kind = i32::try_from(read_u32(bytes, &mut offset)?).ok()?;
        let ty = descriptor_type(kind)?;
        fields.push(StructField {
            name: field_name,
            ty,
        });
    }
    if offset != bytes.len() {
        return None;
    }
    Some(ValueType::Struct {
        symbol,
        name,
        arguments: Vec::new(),
        fields,
    })
}
extern "C" fn yuz_rt_struct_new(
    descriptor: *const u8,
    descriptor_len: i64,
    slots: *const c_void,
    field_count: i64,
) -> *mut c_void {
    let Ok(descriptor_len) = usize::try_from(descriptor_len) else {
        execute::set_native_failure_message("invalid native struct descriptor");
        return ptr::null_mut();
    };
    if descriptor.is_null() || descriptor_len == 0 {
        execute::set_native_failure_message("invalid native struct descriptor");
        return ptr::null_mut();
    }
    let Ok(field_count) = usize::try_from(field_count) else {
        execute::set_native_failure_message("invalid native struct field count");
        return ptr::null_mut();
    };
    let bytes = unsafe { std::slice::from_raw_parts(descriptor, descriptor_len) };
    let Some(ty) = parse_struct_descriptor(bytes, field_count) else {
        execute::set_native_failure_message("invalid native struct descriptor");
        return ptr::null_mut();
    };
    let ValueType::Struct { fields, .. } = &ty else {
        unreachable!()
    };
    let mut values = Vec::new();
    if values.try_reserve_exact(field_count).is_err() {
        execute::set_native_failure_message("struct allocation failed");
        return ptr::null_mut();
    }
    if field_count > 0 && slots.is_null() {
        execute::set_native_failure_message("invalid native struct slots");
        return ptr::null_mut();
    }
    let raw = if field_count > 0 {
        Some(unsafe { std::slice::from_raw_parts(slots as *const i64, field_count) })
    } else {
        None
    };
    for (index, field) in fields.iter().enumerate() {
        let Some(kind) = emit::list_kind(&field.ty) else {
            return ptr::null_mut();
        };
        let bits = raw
            .and_then(|slots| slots.get(index))
            .copied()
            .unwrap_or(0);
        let Some(value) = decode_list_slot(bits as u64, kind) else {
            execute::set_native_failure_message("invalid native struct slot");
            return ptr::null_mut();
        };
        values.push(value);
    }
    owned_struct_result(execute::native_struct_new(ty, values))
}
extern "C" fn yuz_rt_struct_clone(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let value = unsafe { &*(ptr as *const StructValue) };
    owned_struct_result(execute::native_struct_clone(value))
}
extern "C" fn yuz_rt_struct_get(
    ptr: *const c_void,
    field: i64,
    out_slot: *mut c_void,
    kind: i32,
) -> i32 {
    if ptr.is_null() || out_slot.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(field) = usize::try_from(field) else {
        return 1;
    };
    let value = unsafe { &*(ptr as *const StructValue) };
    let Ok(field_value) = execute::native_struct_get(value, field) else {
        return 1;
    };
    let Some(bits) = encode_list_slot(field_value, kind) else {
        return 1;
    };
    unsafe { *(out_slot as *mut i64) = bits as i64 };
    0
}
extern "C" fn yuz_rt_struct_set(
    ptr: *const c_void,
    field: i64,
    value_slot: i64,
    kind: i32,
) -> i32 {
    if ptr.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let Ok(field) = usize::try_from(field) else {
        return 1;
    };
    let Some(value) = decode_list_slot(value_slot as u64, kind) else {
        return 1;
    };
    let value_ref = unsafe { &*(ptr as *const StructValue) };
    if execute::native_struct_set(value_ref, field, value).is_err() {
        return 1;
    }
    0
}
fn owned_enum_result(result: Result<Value, Diagnostic>) -> *mut c_void {
    match result {
        Ok(value) => execute::native_enum_into_raw(value)
            .map(|ptr| ptr as *mut c_void)
            .unwrap_or(ptr::null_mut()),
        Err(error) => {
            execute::set_native_failure(&error);
            ptr::null_mut()
        }
    }
}
extern "C" fn yuz_rt_enum_retain(ptr: *const c_void) -> *const c_void {
    if !ptr.is_null() {
        unsafe { Rc::increment_strong_count(ptr as *const EnumValue) };
    }
    ptr
}
extern "C" fn yuz_rt_enum_release(ptr: *const c_void) {
    if !ptr.is_null() {
        unsafe { drop(Rc::from_raw(ptr as *const EnumValue)) };
    }
}
fn parse_enum_descriptor(bytes: &[u8]) -> Option<ValueType> {
    let mut offset = 0usize;
    let symbol = read_u32(bytes, &mut offset)?;
    let name_len = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
    let name = String::from_utf8(read_bytes(bytes, &mut offset, name_len)?.to_vec()).ok()?;
    let variant_count = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
    let mut variants = Vec::new();
    variants.try_reserve_exact(variant_count).ok()?;
    for _ in 0..variant_count {
        let variant_name_len = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
        let variant_name =
            String::from_utf8(read_bytes(bytes, &mut offset, variant_name_len)?.to_vec()).ok()?;
        let payload_count = usize::try_from(read_u32(bytes, &mut offset)?).ok()?;
        let mut payload = Vec::new();
        payload.try_reserve_exact(payload_count).ok()?;
        for _ in 0..payload_count {
            let kind = i32::try_from(read_u32(bytes, &mut offset)?).ok()?;
            payload.push(descriptor_type(kind)?);
        }
        variants.push(EnumVariant {
            name: variant_name,
            payload,
        });
    }
    if offset != bytes.len() {
        return None;
    }
    Some(ValueType::Enum {
        symbol,
        name,
        arguments: Vec::new(),
        variants,
    })
}
extern "C" fn yuz_rt_enum_new(
    descriptor: *const u8,
    descriptor_len: i64,
    tag: i64,
    slots: *const c_void,
    payload_count: i64,
) -> *mut c_void {
    let Ok(descriptor_len) = usize::try_from(descriptor_len) else {
        execute::set_native_failure_message("invalid native enum descriptor");
        return ptr::null_mut();
    };
    if descriptor.is_null() || descriptor_len == 0 {
        execute::set_native_failure_message("invalid native enum descriptor");
        return ptr::null_mut();
    }
    let Ok(tag) = u32::try_from(tag) else {
        execute::set_native_failure_message("enum tag out of bounds");
        return ptr::null_mut();
    };
    let Ok(payload_count) = usize::try_from(payload_count) else {
        execute::set_native_failure_message("enum payload count mismatch");
        return ptr::null_mut();
    };
    let bytes = unsafe { std::slice::from_raw_parts(descriptor, descriptor_len) };
    let Some(ty) = parse_enum_descriptor(bytes) else {
        execute::set_native_failure_message("invalid native enum descriptor");
        return ptr::null_mut();
    };
    let ValueType::Enum { variants, .. } = &ty else {
        unreachable!()
    };
    let Some(variant) = variants.get(tag as usize) else {
        execute::set_native_failure_message("enum tag out of bounds");
        return ptr::null_mut();
    };
    if variant.payload.len() != payload_count {
        execute::set_native_failure_message("enum payload count mismatch");
        return ptr::null_mut();
    }
    let mut values = Vec::new();
    if values.try_reserve_exact(payload_count).is_err() {
        execute::set_native_failure_message("enum allocation failed");
        return ptr::null_mut();
    }
    if payload_count > 0 && slots.is_null() {
        execute::set_native_failure_message("invalid native enum slots");
        return ptr::null_mut();
    }
    let raw = if payload_count > 0 {
        Some(unsafe { std::slice::from_raw_parts(slots as *const i64, payload_count) })
    } else {
        None
    };
    for (index, field_ty) in variant.payload.iter().enumerate() {
        let Some(kind) = emit::list_kind(field_ty) else {
            return ptr::null_mut();
        };
        let bits = raw
            .and_then(|slots| slots.get(index))
            .copied()
            .unwrap_or(0);
        let Some(value) = decode_list_slot(bits as u64, kind) else {
            execute::set_native_failure_message("invalid native enum slot");
            return ptr::null_mut();
        };
        values.push(value);
    }
    owned_enum_result(execute::native_enum_new(ty, tag, values))
}
extern "C" fn yuz_rt_enum_clone(ptr: *const c_void) -> *mut c_void {
    if ptr.is_null() {
        return ptr::null_mut();
    }
    let value = unsafe { &*(ptr as *const EnumValue) };
    owned_enum_result(execute::native_enum_clone(value))
}
extern "C" fn yuz_rt_enum_tag(ptr: *const c_void) -> i64 {
    if ptr.is_null() {
        return -1;
    }
    let value = unsafe { &*(ptr as *const EnumValue) };
    i64::from(execute::native_enum_tag(value))
}
extern "C" fn yuz_rt_enum_payload(
    ptr: *const c_void,
    tag: i64,
    index: i64,
    out_slot: *mut c_void,
    kind: i32,
) -> i32 {
    if ptr.is_null() || out_slot.is_null() || emit::list_kind_spec(kind).is_none() {
        return 1;
    }
    let (Ok(tag), Ok(index)) = (u32::try_from(tag), usize::try_from(index)) else {
        execute::set_native_failure_message("enum payload tag mismatch");
        return 1;
    };
    let Ok(index) = u32::try_from(index) else {
        execute::set_native_failure_message("enum payload index out of bounds");
        return 1;
    };
    let value = unsafe { &*(ptr as *const EnumValue) };
    let payload = match execute::native_enum_payload(value, tag, index) {
        Ok(payload) => payload,
        Err(error) => {
            execute::set_native_failure(&error);
            return 1;
        }
    };
    let Some(bits) = encode_list_slot(payload, kind) else {
        return 1;
    };
    unsafe { *(out_slot as *mut i64) = bits as i64 };
    0
}
// Status: 0 success, 2 division by zero, 3 invalid Unicode scalar cast,
// 4 assertion failed, 5 assert_eq failed, 6 terminal trap diagnostic whose
// message is read from the trap instruction at the reported PC, 7 invalid or
// out-of-bounds String/List index, 8 invalid or overflowed String slice
// bounds, 9 List construction/mutation failure, 10 configured VM call-depth
// limit exceeded, 11 native call-depth safety limit exceeded and 12 managed
// String allocation/budget failure (the budget diagnostic is carried on the
// active thread). Statuses 8 and 9 also report a pending budget diagnostic when
// the bounds/operation itself was valid but the underlying allocation failed.
// On nonzero status `out` receives the failing PC. The third kernel pointer
// addresses the C-layout NativeState below (field 0 is the accumulated step
// counter).
#[repr(C)]
struct NativeState {
    steps: u64,
    base_depth: u64,
    limit: u64,
    native_depth: u64,
}
type Kernel = unsafe extern "C" fn(*const u64, *mut u64, *mut u64) -> u32;
fn error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(format!("LLVM: {}", message.into()), Span::default())
}
macro_rules! api {
    ($($field:ident : $ty:ty = $symbol:literal),+ $(,)?)=>{
        struct Api{$($field:$ty,)+ _library:Option<Library>}
        impl Api {
            fn load(path:&Path)->Result<Self,Diagnostic>{
                #[cfg(feature="llvm-static")]
                if is_linked(path){return Ok(linked_api());}
                let path=path.canonicalize().map_err(|e|error(format!("{}: {e}",path.display())))?;
                #[cfg(windows)]
                let library=unsafe{libloading::os::windows::Library::load_with_flags(&path,0x100|0x800)}.map(Library::from).map_err(|e|error(e.to_string()))?;
                #[cfg(not(windows))]
                let library=unsafe{Library::new(&path)}.map_err(|e|error(e.to_string()))?;
                Ok(Self{$($field:unsafe{library.get::<$ty>($symbol)}.map(|s|*s).map_err(|e|error(format!("missing LLVM symbol {}: {e}",String::from_utf8_lossy($symbol).trim_end_matches('\0'))))?,)+_library:Some(library)})
            }
            fn check(&self,e:Handle)->Result<(),Diagnostic>{if e.is_null(){return Ok(());}let p=unsafe{(self.get_error)(e)};let text=if p.is_null(){"unknown error".into()}else{unsafe{CStr::from_ptr(p)}.to_string_lossy().into_owned()};if !p.is_null(){unsafe{(self.dispose_error)(p)}}Err(error(text))}
            fn message(&self,p:*mut c_char)->String{if p.is_null(){return "unknown IR error".into();}let text=unsafe{CStr::from_ptr(p)}.to_string_lossy().into_owned();unsafe{(self.dispose_message)(p)}text}
        }
    }
}
api! {
    target_info:unsafe extern "C" fn()=b"LLVMInitializeX86TargetInfo\0",
    target:unsafe extern "C" fn()=b"LLVMInitializeX86Target\0",
    target_mc:unsafe extern "C" fn()=b"LLVMInitializeX86TargetMC\0",
    asm_printer:unsafe extern "C" fn()=b"LLVMInitializeX86AsmPrinter\0",
    asm_parser:unsafe extern "C" fn()=b"LLVMInitializeX86AsmParser\0",
    create_jit:unsafe extern "C" fn(*mut Handle,Handle)->Handle=b"LLVMOrcCreateLLJIT\0",
    dispose_jit:unsafe extern "C" fn(Handle)->Handle=b"LLVMOrcDisposeLLJIT\0",
    dylib:unsafe extern "C" fn(Handle)->Handle=b"LLVMOrcLLJITGetMainJITDylib\0",
    triple:unsafe extern "C" fn(Handle)->*const c_char=b"LLVMOrcLLJITGetTripleString\0",
    layout:unsafe extern "C" fn(Handle)->*const c_char=b"LLVMOrcLLJITGetDataLayoutStr\0",
    add:unsafe extern "C" fn(Handle,Handle,Handle)->Handle=b"LLVMOrcLLJITAddLLVMIRModule\0",
    lookup:unsafe extern "C" fn(Handle,*mut u64,*const c_char)->Handle=b"LLVMOrcLLJITLookup\0",
    mangle_and_intern:unsafe extern "C" fn(Handle,*const c_char)->Handle=b"LLVMOrcLLJITMangleAndIntern\0",
    define:unsafe extern "C" fn(Handle,Handle)->Handle=b"LLVMOrcJITDylibDefine\0",
    absolute_symbols:unsafe extern "C" fn(*const OrcSymbolMapPair,usize)->Handle=b"LLVMOrcAbsoluteSymbols\0",
    dispose_materialization_unit:unsafe extern "C" fn(Handle)=b"LLVMOrcDisposeMaterializationUnit\0",
    context:unsafe extern "C" fn()->Handle=b"LLVMContextCreate\0",
    dispose_context:unsafe extern "C" fn(Handle)=b"LLVMContextDispose\0",
    thread_context:unsafe extern "C" fn(Handle)->Handle=b"LLVMOrcCreateNewThreadSafeContextFromLLVMContext\0",
    dispose_thread_context:unsafe extern "C" fn(Handle)=b"LLVMOrcDisposeThreadSafeContext\0",
    thread_module:unsafe extern "C" fn(Handle,Handle)->Handle=b"LLVMOrcCreateNewThreadSafeModule\0",
    buffer:unsafe extern "C" fn(*const c_char,usize,*const c_char)->Handle=b"LLVMCreateMemoryBufferWithMemoryRangeCopy\0",
    parse:unsafe extern "C" fn(Handle,Handle,*mut Handle,*mut *mut c_char)->c_int=b"LLVMParseIRInContext\0",
    dispose_module:unsafe extern "C" fn(Handle)=b"LLVMDisposeModule\0",
    set_target:unsafe extern "C" fn(Handle,*const c_char)=b"LLVMSetTarget\0",
    set_layout:unsafe extern "C" fn(Handle,*const c_char)=b"LLVMSetDataLayout\0",
    verify:unsafe extern "C" fn(Handle,c_uint,*mut *mut c_char)->c_int=b"LLVMVerifyModule\0",
    options:unsafe extern "C" fn()->Handle=b"LLVMCreatePassBuilderOptions\0",
    dispose_options:unsafe extern "C" fn(Handle)=b"LLVMDisposePassBuilderOptions\0",
    passes:unsafe extern "C" fn(Handle,*const c_char,Handle,Handle)->Handle=b"LLVMRunPasses\0",
    get_error:unsafe extern "C" fn(Handle)->*mut c_char=b"LLVMGetErrorMessage\0",
    dispose_error:unsafe extern "C" fn(*mut c_char)=b"LLVMDisposeErrorMessage\0",
    dispose_message:unsafe extern "C" fn(*mut c_char)=b"LLVMDisposeMessage\0"
}
#[cfg(feature = "llvm-static")]
include!(concat!(env!("OUT_DIR"), "/llvm-static.rs"));
fn is_linked(path: &Path) -> bool {
    cfg!(feature = "llvm-static") && path == Path::new("<linked-llvm>")
}
// C ABI layouts mirrored from llvm-c/Orc.h for LLVM 23.1.8.
#[repr(C)]
#[derive(Clone, Copy)]
struct JitSymbolFlags {
    generic: u8,
    target: u8,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct JitEvaluatedSymbol {
    address: u64,
    flags: JitSymbolFlags,
}
#[repr(C)]
#[derive(Clone, Copy)]
struct OrcSymbolMapPair {
    name: Handle,
    symbol: JitEvaluatedSymbol,
}
const _: [(); 24] = [(); std::mem::size_of::<OrcSymbolMapPair>()];
const _: [(); 16] = [(); std::mem::size_of::<JitEvaluatedSymbol>()];
fn register_runtime_symbols(api: &Api, jit: Handle) -> Result<(), Diagnostic> {
    const EXPORTED_CALLABLE: u8 = 1 | 4;
    let entries: Vec<(&CStr, u64)> = vec![
        (
            c"yuz_rt_sin_f64",
            yuz_rt_sin_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_cos_f64",
            yuz_rt_cos_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_tan_f64",
            yuz_rt_tan_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_asin_f64",
            yuz_rt_asin_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_acos_f64",
            yuz_rt_acos_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_atan_f64",
            yuz_rt_atan_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_exp_f64",
            yuz_rt_exp_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_log_f64",
            yuz_rt_log_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_log10_f64",
            yuz_rt_log10_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_log2_f64",
            yuz_rt_log2_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_sinh_f64",
            yuz_rt_sinh_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_cosh_f64",
            yuz_rt_cosh_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_tanh_f64",
            yuz_rt_tanh_f64 as extern "C" fn(f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_pow_f64",
            yuz_rt_pow_f64 as extern "C" fn(f64, f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_atan2_f64",
            yuz_rt_atan2_f64 as extern "C" fn(f64, f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_fmod_f32",
            yuz_rt_fmod_f32 as extern "C" fn(f32, f32) -> f32 as usize as u64,
        ),
        (
            c"yuz_rt_fmod_f64",
            yuz_rt_fmod_f64 as extern "C" fn(f64, f64) -> f64 as usize as u64,
        ),
        (
            c"yuz_rt_string_retain",
            yuz_rt_string_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_release",
            yuz_rt_string_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_string_new",
            yuz_rt_string_new as extern "C" fn(*const u8, u64) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_eq",
            yuz_rt_string_eq as extern "C" fn(*const c_void, *const c_void) -> c_int as usize
                as u64,
        ),
        (
            c"yuz_rt_string_cmp",
            yuz_rt_string_cmp as extern "C" fn(*const c_void, *const c_void) -> c_int as usize
                as u64,
        ),
        (
            c"yuz_rt_string_concat",
            yuz_rt_string_concat as extern "C" fn(*const c_void, *const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_string_char_len",
            yuz_rt_string_char_len as extern "C" fn(*const c_void) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_string_char_at",
            yuz_rt_string_char_at as extern "C" fn(*const c_void, i64) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_string_slice",
            yuz_rt_string_slice as extern "C" fn(*const c_void, i64, i64, i32) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_string_contains",
            yuz_rt_string_contains as extern "C" fn(*const c_void, *const c_void) -> c_int as usize
                as u64,
        ),
        (
            c"yuz_rt_string_starts_with",
            yuz_rt_string_starts_with as extern "C" fn(*const c_void, *const c_void) -> c_int
                as usize as u64,
        ),
        (
            c"yuz_rt_string_ends_with",
            yuz_rt_string_ends_with as extern "C" fn(*const c_void, *const c_void) -> c_int as usize
                as u64,
        ),
        (
            c"yuz_rt_string_index_of",
            yuz_rt_string_index_of as extern "C" fn(*const c_void, *const c_void) -> i64 as usize
                as u64,
        ),
        (
            c"yuz_rt_string_last_index_of",
            yuz_rt_string_last_index_of as extern "C" fn(*const c_void, *const c_void) -> i64
                as usize as u64,
        ),
        (
            c"yuz_rt_string_trim",
            yuz_rt_string_trim as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_trim_start",
            yuz_rt_string_trim_start as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_trim_end",
            yuz_rt_string_trim_end as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_to_lower",
            yuz_rt_string_to_lower as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_to_upper",
            yuz_rt_string_to_upper as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_replace",
            yuz_rt_string_replace
                as extern "C" fn(*const c_void, *const c_void, *const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_list_retain",
            yuz_rt_list_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_list_release",
            yuz_rt_list_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_list_new",
            yuz_rt_list_new as extern "C" fn(*const c_void, i64, i32) -> *mut c_void as usize
                as u64,
        ),
        (
            c"yuz_rt_list_len",
            yuz_rt_list_len as extern "C" fn(*const c_void) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_list_get",
            yuz_rt_list_get as extern "C" fn(*const c_void, i64, *mut c_void, i32) -> i32 as usize
                as u64,
        ),
        (
            c"yuz_rt_list_set",
            yuz_rt_list_set as extern "C" fn(*const c_void, i64, i64, i32) -> i32 as usize as u64,
        ),
        (
            c"yuz_rt_list_push",
            yuz_rt_list_push as extern "C" fn(*const c_void, i64, i32) -> i32 as usize as u64,
        ),
        (
            c"yuz_rt_list_clone",
            yuz_rt_list_clone as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_string_split",
            yuz_rt_string_split
                as extern "C" fn(*const c_void, *const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_string_chars",
            yuz_rt_string_chars as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_slice_join",
            yuz_rt_slice_join
                as extern "C" fn(*const c_void, *const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_slice_retain",
            yuz_rt_slice_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_slice_release",
            yuz_rt_slice_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_slice_len",
            yuz_rt_slice_len as extern "C" fn(*const c_void) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_slice_from_list",
            yuz_rt_slice_from_list
                as extern "C" fn(*const c_void, i64, i64, i32) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_slice_from_slice",
            yuz_rt_slice_from_slice
                as extern "C" fn(*const c_void, i64, i64, i32) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_slice_from_list_whole",
            yuz_rt_slice_from_list_whole
                as extern "C" fn(*const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_slice_get",
            yuz_rt_slice_get as extern "C" fn(*const c_void, i64, *mut c_void, i32) -> i32 as usize
                as u64,
        ),
        (
            c"yuz_rt_slice_set",
            yuz_rt_slice_set as extern "C" fn(*const c_void, i64, i64, i32) -> i32 as usize as u64,
        ),
        (
            c"yuz_rt_array_retain",
            yuz_rt_array_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_array_release",
            yuz_rt_array_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_array_new",
            yuz_rt_array_new as extern "C" fn(*const c_void, i64, i32) -> *mut c_void as usize
                as u64,
        ),
        (
            c"yuz_rt_array_len",
            yuz_rt_array_len as extern "C" fn(*const c_void) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_array_clone",
            yuz_rt_array_clone as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_array_get",
            yuz_rt_array_get as extern "C" fn(*const c_void, i64, *mut c_void, i32) -> i32 as usize
                as u64,
        ),
        (
            c"yuz_rt_array_set",
            yuz_rt_array_set as extern "C" fn(*const c_void, i64, i64, i32) -> i32 as usize as u64,
        ),
        (
            c"yuz_rt_slice_from_array",
            yuz_rt_slice_from_array
                as extern "C" fn(*const c_void, i64, i64, i32) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_slice_from_array_whole",
            yuz_rt_slice_from_array_whole
                as extern "C" fn(*const c_void) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_struct_retain",
            yuz_rt_struct_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_struct_release",
            yuz_rt_struct_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_struct_new",
            yuz_rt_struct_new
                as extern "C" fn(*const u8, i64, *const c_void, i64) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_struct_clone",
            yuz_rt_struct_clone as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_struct_get",
            yuz_rt_struct_get as extern "C" fn(*const c_void, i64, *mut c_void, i32) -> i32
                as usize as u64,
        ),
        (
            c"yuz_rt_struct_set",
            yuz_rt_struct_set as extern "C" fn(*const c_void, i64, i64, i32) -> i32 as usize as u64,
        ),
        (
            c"yuz_rt_enum_retain",
            yuz_rt_enum_retain as extern "C" fn(*const c_void) -> *const c_void as usize as u64,
        ),
        (
            c"yuz_rt_enum_release",
            yuz_rt_enum_release as extern "C" fn(*const c_void) as usize as u64,
        ),
        (
            c"yuz_rt_enum_new",
            yuz_rt_enum_new
                as extern "C" fn(*const u8, i64, i64, *const c_void, i64) -> *mut c_void
                as usize as u64,
        ),
        (
            c"yuz_rt_enum_clone",
            yuz_rt_enum_clone as extern "C" fn(*const c_void) -> *mut c_void as usize as u64,
        ),
        (
            c"yuz_rt_enum_tag",
            yuz_rt_enum_tag as extern "C" fn(*const c_void) -> i64 as usize as u64,
        ),
        (
            c"yuz_rt_enum_payload",
            yuz_rt_enum_payload
                as extern "C" fn(*const c_void, i64, i64, *mut c_void, i32) -> i32
                as usize as u64,
        ),
    ];
    let mut pairs = Vec::with_capacity(entries.len());
    for (name, address) in entries {
        let interned = unsafe { (api.mangle_and_intern)(jit, name.as_ptr()) };
        if interned.is_null() {
            return Err(error("failed to intern runtime symbol"));
        }
        pairs.push(OrcSymbolMapPair {
            name: interned,
            symbol: JitEvaluatedSymbol {
                address,
                flags: JitSymbolFlags {
                    generic: EXPORTED_CALLABLE,
                    target: 0,
                },
            },
        });
    }
    // AbsoluteSymbols consumes the interned Name references in each pair; the
    // Vec itself remains caller-owned and is dropped after the call.
    let unit = unsafe { (api.absolute_symbols)(pairs.as_ptr(), pairs.len()) };
    if unit.is_null() {
        return Err(error(
            "failed to create absolute runtime symbol materialization unit",
        ));
    }
    let result = unsafe { (api.define)((api.dylib)(jit), unit) };
    if let Err(diagnostic) = api.check(result) {
        // Define takes ownership only on success; destroy the unit on failure.
        unsafe { (api.dispose_materialization_unit)(unit) };
        return Err(diagnostic);
    }
    Ok(())
}
struct IrOwner<'a> {
    api: &'a Api,
    context: Handle,
    thread_context: Handle,
    module: Handle,
    options: Handle,
}
impl Drop for IrOwner<'_> {
    fn drop(&mut self) {
        unsafe {
            if !self.options.is_null() {
                (self.api.dispose_options)(self.options);
            }
            if !self.module.is_null() {
                (self.api.dispose_module)(self.module);
            }
            if !self.thread_context.is_null() {
                (self.api.dispose_thread_context)(self.thread_context);
            }
            if !self.context.is_null() {
                (self.api.dispose_context)(self.context);
            }
        }
    }
}
/// Fully materialized LLVM JIT instance and its resolved scalar/String/List kernels.
/// This has no borrow of the source module, so a background worker can build
/// one from an owned module clone and transfer it to the main thread.
struct CompiledJit {
    api: std::sync::Arc<Api>,
    jit: Handle,
    kernels: BTreeMap<FunctionId, Kernel>,
    osr: BTreeMap<(FunctionId, u32), Kernel>,
    arguments: Vec<u64>,
    osr_arguments: Vec<u64>,
}
impl Drop for CompiledJit {
    fn drop(&mut self) {
        if !self.jit.is_null() {
            let result = unsafe { (self.api.dispose_jit)(self.jit) };
            let _ = self.api.check(result);
        }
    }
}
// Raw LLVM handles are only used by the thread that owns this value. A
// completed worker moves ownership to the main thread after it stops touching
// the JIT; the wrapper is the single transfer boundary.
struct SendCompiled(CompiledJit);
unsafe impl Send for SendCompiled {}
impl CompiledJit {
    fn from_emission(path: &Path, emitted: emit::Emission) -> Result<Self, Diagnostic> {
        if !cfg!(target_arch = "x86_64") {
            return Err(error("only x64 is supported"));
        }
        if emitted.functions.is_empty() {
            return Err(error("no eligible scalar, string or list functions"));
        }
        let api = shared_api(path)?;
        {
            let _guard = TARGET_INIT
                .lock()
                .map_err(|_| error("target initialization lock poisoned"))?;
            unsafe {
                (api.target_info)();
                (api.target)();
                (api.target_mc)();
                (api.asm_printer)();
                (api.asm_parser)();
            }
        }
        let mut jit = ptr::null_mut();
        api.check(unsafe { (api.create_jit)(&mut jit, ptr::null_mut()) })?;
        if jit.is_null() {
            return Err(error("LLJIT returned a null instance"));
        }
        let mut compiled = Self {
            api,
            jit,
            kernels: BTreeMap::new(),
            osr: BTreeMap::new(),
            arguments: Vec::new(),
            osr_arguments: Vec::new(),
        };
        register_runtime_symbols(&compiled.api, jit)?;
        {
            let api = &compiled.api;
            let mut owner = IrOwner {
                api,
                context: unsafe { (api.context)() },
                thread_context: ptr::null_mut(),
                module: ptr::null_mut(),
                options: ptr::null_mut(),
            };
            let buffer = unsafe {
                (api.buffer)(
                    emitted.ir.as_ptr().cast(),
                    emitted.ir.len(),
                    c"yuz".as_ptr(),
                )
            };
            let mut message = ptr::null_mut();
            if unsafe { (api.parse)(owner.context, buffer, &mut owner.module, &mut message) } != 0 {
                return Err(error(api.message(message)));
            }
            unsafe {
                (api.set_target)(owner.module, (api.triple)(jit));
                (api.set_layout)(owner.module, (api.layout)(jit));
            }
            if unsafe { (api.verify)(owner.module, 2, &mut message) } != 0 {
                return Err(error(api.message(message)));
            }
            if !message.is_null() {
                unsafe { (api.dispose_message)(message) };
                message = ptr::null_mut();
            }
            owner.options = unsafe { (api.options)() };
            api.check(unsafe {
                (api.passes)(
                    owner.module,
                    c"default<O2>".as_ptr(),
                    ptr::null_mut(),
                    owner.options,
                )
            })?;
            if unsafe { (api.verify)(owner.module, 2, &mut message) } != 0 {
                return Err(error(api.message(message)));
            }
            if !message.is_null() {
                unsafe { (api.dispose_message)(message) };
            }
            owner.thread_context = unsafe { (api.thread_context)(owner.context) };
            owner.context = ptr::null_mut();
            let thread_module = unsafe { (api.thread_module)(owner.module, owner.thread_context) };
            owner.module = ptr::null_mut();
            api.check(unsafe { (api.add)(jit, (api.dylib)(jit), thread_module) })?;
            // Resolve every emitted kernel: full emission covers all eligible
            // functions, while tiered emission includes the selected hot
            // function plus any transitive eligible scalar callees it calls.
            for &id in &emitted.functions {
                let symbol = CString::new(format!("yuz_kernel_{id}")).unwrap();
                let mut address = 0;
                api.check(unsafe { (api.lookup)(jit, &mut address, symbol.as_ptr()) })?;
                if address == 0 {
                    return Err(error("kernel address is null"));
                }
                let kernel = unsafe {
                    std::mem::transmute::<usize, Kernel>(
                        usize::try_from(address)
                            .map_err(|_| error("kernel address exceeds pointer width"))?,
                    )
                };
                compiled.kernels.insert(id, kernel);
            }
            for &(id, target) in &emitted.osr {
                let symbol = CString::new(format!("yuz_osr_{id}_{target}")).unwrap();
                let mut address = 0;
                api.check(unsafe { (api.lookup)(jit, &mut address, symbol.as_ptr()) })?;
                if address == 0 {
                    return Err(error("OSR kernel address is null"));
                }
                let kernel = unsafe {
                    std::mem::transmute::<usize, Kernel>(
                        usize::try_from(address)
                            .map_err(|_| error("OSR kernel address exceeds pointer width"))?,
                    )
                };
                compiled.osr.insert((id, target), kernel);
            }
        }
        Ok(compiled)
    }
}
pub struct Dispatcher<'m> {
    // Address of the module this dispatcher was created for. Borrowed and
    // worker-compiled dispatchers both validate against the original module's
    // identity, while never retaining an actual borrow in worker results.
    module_id: usize,
    compiled: CompiledJit,
    // Configured logical VM call-depth limit and number of VM frames enclosing
    // the next invocation; direct callers start at depth 0, while the VM sets
    // these through NativeDispatcher::set_vm_depth before each dispatch.
    call_depth_limit: Option<usize>,
    vm_depth: usize,
    pub native_calls: u64,
    _module: PhantomData<&'m Module>,
}
impl<'m> Dispatcher<'m> {
    pub fn new(module: &'m Module, path: &Path) -> Result<Self, Diagnostic> {
        Self::with_emission(module, path, emit::emit(module)?)
    }
    pub fn new_function(
        module: &'m Module,
        function: FunctionId,
        path: &Path,
    ) -> Result<Self, Diagnostic> {
        Self::with_emission(
            module,
            path,
            emit::emit_function_with_osr(module, function)?,
        )
    }
    /// Configure the logical VM call-depth limit used by direct dispatcher
    /// invocations (the VM supplies its options automatically when dispatching).
    pub fn with_call_depth_limit(mut self, limit: Option<usize>) -> Self {
        self.call_depth_limit = limit;
        self
    }
    pub fn set_call_depth_limit(&mut self, limit: Option<usize>) {
        self.call_depth_limit = limit;
    }
    fn with_emission(
        module: &'m Module,
        path: &Path,
        emitted: emit::Emission,
    ) -> Result<Self, Diagnostic> {
        Ok(Self::from_compiled(
            module,
            CompiledJit::from_emission(path, emitted)?,
        ))
    }
    fn from_compiled(module: &'m Module, compiled: CompiledJit) -> Self {
        Self {
            module_id: module as *const Module as usize,
            compiled,
            call_depth_limit: None,
            vm_depth: 0,
            native_calls: 0,
            _module: PhantomData,
        }
    }
    fn begin_invocation(&self, f: &Function) -> Result<NativeState, Diagnostic> {
        let base_depth = u64::try_from(self.vm_depth).map_err(|_| error("call depth overflow"))?;
        let depth = base_depth
            .checked_add(1)
            .ok_or_else(|| error("call depth overflow"))?;
        if let Some(limit) = self.call_depth_limit {
            let limit = u64::try_from(limit).map_err(|_| error("call depth limit overflow"))?;
            if depth > limit {
                let message = if limit == 0 {
                    "call depth limit reached before entry".to_string()
                } else {
                    format!("call depth exceeds configured limit {limit}")
                };
                return Err(Diagnostic::new(format!("LLVM: {message}"), f.span));
            }
        }
        Ok(NativeState {
            steps: 0,
            base_depth,
            limit: self.call_depth_limit.map_or(0, |limit| limit as u64),
            native_depth: 1,
        })
    }
    fn has_osr(&self, function: FunctionId, target: u32) -> bool {
        self.compiled.osr.contains_key(&(function, target))
    }
    pub fn osr(
        &mut self,
        module: &Module,
        function: FunctionId,
        target: u32,
        registers: &[Option<Value>],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        self.invoke_osr(module, function, target, registers, executed_steps)
    }
    fn invoke_osr(
        &mut self,
        module: &Module,
        function: FunctionId,
        target: u32,
        registers: &[Option<Value>],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        if self.module_id != module as *const Module as usize {
            return Err(error("dispatcher belongs to a different module"));
        }
        let Some(kernel) = self.compiled.osr.get(&(function, target)).copied() else {
            return Ok(None);
        };
        let f = module
            .functions
            .get(function as usize)
            .ok_or_else(|| error("function ID out of bounds"))?;
        if registers.len() != f.registers.len() {
            return Err(error("native register count mismatch"));
        }
        for (value, ty) in registers.iter().zip(&f.registers) {
            if let Some(value) = value
                && !value_matches(value, ty)
            {
                return Err(error("native register type mismatch"));
            }
        }
        let mut state = self.begin_invocation(f)?;
        self.compiled.osr_arguments.clear();
        self.compiled
            .osr_arguments
            .try_reserve(registers.len())
            .map_err(|_| error("native register allocation failed"))?;
        for value in registers {
            self.compiled.osr_arguments.push(match value {
                None => 0,
                Some(value) => encode(value)?,
            });
        }
        let mut out = 0;
        // Counts actual dispatcher-to-kernel invocations. Direct calls between
        // eligible kernels (including recursive calls) stay inside this single
        // native invocation.
        self.native_calls = self.native_calls.saturating_add(1);
        let limit = self.call_depth_limit;
        execute::clear_native_failure();
        let status = unsafe {
            kernel(
                self.compiled.osr_arguments.as_ptr(),
                &mut out,
                &mut state as *mut NativeState as *mut u64,
            )
        };
        *executed_steps = executed_steps.saturating_add(state.steps);
        Ok(Some(kernel_value(f, status, out, limit)?))
    }
}
fn value_matches(value: &Value, ty: &ValueType) -> bool {
    match (value, ty) {
        (Value::Unit, ValueType::Unit)
        | (Value::Bool(_), ValueType::Bool)
        | (Value::Char(_), ValueType::Char)
        | (Value::String(_), ValueType::String)
        | (Value::List(_), ValueType::List { .. })
        | (Value::Slice(_), ValueType::Slice { .. })
        | (Value::Array(_), ValueType::Array { .. })
        | (Value::Struct(_), ValueType::Struct { .. })
        | (Value::Enum(_), ValueType::Enum { .. })
        | (Value::Float32(_), ValueType::Float { bits: 32 })
        | (Value::Float64(_), ValueType::Float { bits: 64 }) => true,
        (
            Value::Int {
                value,
                bits,
                signed,
            },
            ValueType::Int { bits: b, signed: s },
        ) => bits == b && signed == s && (*bits == 64 || (*bits < 64 && *value < (1u64 << bits))),
        _ => false,
    }
}
fn encode(value: &Value) -> Result<u64, Diagnostic> {
    Ok(match value {
        Value::Unit => 0,
        Value::Bool(v) => u64::from(*v),
        Value::Char(v) => u64::from(*v as u32),
        Value::Int { value, .. } => *value,
        Value::Float32(v) => u64::from(v.to_bits()),
        Value::Float64(v) => v.to_bits(),
        // Borrowed pointer bits: the callee entry retains its own handle, so
        // encoding never changes the argument's strong count.
        Value::String(v) => Rc::as_ptr(v) as usize as u64,
        Value::List(v) => Rc::as_ptr(v) as usize as u64,
        Value::Slice(v) => Rc::as_ptr(v) as usize as u64,
        Value::Array(_) => execute::native_array_storage_ptr(value)
            .ok_or_else(|| error("invalid native array argument"))? as usize as u64,
        Value::Struct(_) => execute::native_struct_ptr(value)
            .ok_or_else(|| error("invalid native struct argument"))? as usize as u64,
        Value::Enum(_) => execute::native_enum_ptr(value)
            .ok_or_else(|| error("invalid native enum argument"))? as usize as u64,
        _ => {
            return Err(error(
                "native arguments must be scalar, string, list, view, array, struct or enum",
            ));
        }
    })
}
fn decode(bits: u64, ty: &ValueType) -> Result<Value, Diagnostic> {
    Ok(match ty {
        ValueType::Unit => Value::Unit,
        ValueType::Bool => Value::Bool(bits != 0),
        ValueType::Char => Value::Char(
            u32::try_from(bits)
                .ok()
                .and_then(char::from_u32)
                .ok_or_else(|| error("invalid Unicode scalar in native result"))?,
        ),
        ValueType::Int {
            bits: width,
            signed,
        } => Value::Int {
            value: if *width == 64 {
                bits
            } else {
                bits & ((1u64 << width) - 1)
            },
            bits: *width,
            signed: *signed,
        },
        ValueType::Float { bits: 32 } => Value::Float32(f32::from_bits(bits as u32)),
        ValueType::Float { bits: 64 } => Value::Float64(f64::from_bits(bits)),
        ValueType::String => {
            if bits == 0 {
                return Err(error("native string result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            let pointer = bits as usize as *const HeapString;
            Value::String(unsafe { Rc::from_raw(pointer) })
        }
        ValueType::List { .. } => {
            if bits == 0 {
                return Err(error("native list result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            let pointer = bits as usize as *const HeapList;
            Value::List(unsafe { Rc::from_raw(pointer) })
        }
        ValueType::Slice { .. } => {
            if bits == 0 {
                return Err(error("native view result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            let pointer = bits as usize as *const SliceValue;
            Value::Slice(unsafe { Rc::from_raw(pointer) })
        }
        ValueType::Array { .. } => {
            if bits == 0 {
                return Err(error("native array result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            execute::native_array_from_ptr(bits as usize as *const HeapStorage)
        }
        ValueType::Struct { .. } => {
            if bits == 0 {
                return Err(error("native struct result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            execute::native_struct_from_ptr(bits as usize as *const StructValue)
        }
        ValueType::Enum { .. } => {
            if bits == 0 {
                return Err(error("native enum result is null"));
            }
            // `%out` transfers exactly one owned strong reference to us.
            execute::native_enum_from_ptr(bits as usize as *const EnumValue)
        }
        _ => {
            return Err(error(
                "native result must be scalar, string, list, view, array, struct or enum",
            ));
        }
    })
}
impl NativeDispatcher for Dispatcher<'_> {
    fn call(
        &mut self,
        module: &Module,
        function: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        if self.module_id != module as *const Module as usize {
            return Err(error("dispatcher belongs to a different module"));
        }
        let Some(kernel) = self.compiled.kernels.get(&function).copied() else {
            return Ok(None);
        };
        let f = module
            .functions
            .get(function as usize)
            .ok_or_else(|| error("function ID out of bounds"))?;
        if args.len() != f.params.len() {
            return Err(error("native argument count mismatch"));
        }
        for (value, param) in args.iter().zip(&f.params) {
            if !value_matches(value, &param.ty) {
                return Err(error("native argument type mismatch"));
            }
        }
        let mut state = self.begin_invocation(f)?;
        // Reuse one argument buffer across native calls; the kernel only reads
        // it during this synchronous invocation.
        self.compiled.arguments.clear();
        self.compiled
            .arguments
            .try_reserve(args.len())
            .map_err(|_| error("native argument allocation failed"))?;
        for value in args {
            self.compiled.arguments.push(encode(value)?);
        }
        let mut out = 0;
        // Counts actual dispatcher-to-kernel invocations. Direct calls between
        // eligible kernels (including recursive calls) stay inside this single
        // native invocation.
        self.native_calls = self.native_calls.saturating_add(1);
        let limit = self.call_depth_limit;
        execute::clear_native_failure();
        let status = unsafe {
            kernel(
                self.compiled.arguments.as_ptr(),
                &mut out,
                &mut state as *mut NativeState as *mut u64,
            )
        };
        *executed_steps = executed_steps.saturating_add(state.steps);
        Ok(Some(kernel_value(f, status, out, limit)?))
    }
    fn osr(
        &mut self,
        module: &Module,
        function: FunctionId,
        target: u32,
        registers: &[Option<Value>],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        self.invoke_osr(module, function, target, registers, executed_steps)
    }
    fn set_vm_depth(&mut self, base_depth: usize, call_depth_limit: Option<usize>) {
        self.vm_depth = base_depth;
        self.call_depth_limit = call_depth_limit;
    }
    fn enforces_call_depth(&self) -> bool {
        true
    }
    fn supports_aggregate_abi(&self) -> bool {
        true
    }
}
fn is_backward_target(f: &Function, target: u32) -> bool {
    f.code
        .iter()
        .enumerate()
        .any(|(pc, instruction)| match &instruction.op {
            Op::Jump { target: edge } => *edge == target && *edge as usize <= pc,
            Op::Branch {
                if_true, if_false, ..
            } => {
                (*if_true == target && *if_true as usize <= pc)
                    || (*if_false == target && *if_false as usize <= pc)
            }
            _ => false,
        })
}
fn kernel_value(
    f: &Function,
    status: u32,
    out: u64,
    call_depth_limit: Option<usize>,
) -> Result<Value, Diagnostic> {
    match status {
        0 => decode(out, &f.return_type),
        2 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            Err(Diagnostic::new("LLVM: division by zero", span))
        }
        3 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            Err(Diagnostic::new("LLVM: invalid Unicode scalar", span))
        }
        4 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            Err(Diagnostic::new("LLVM: assertion failed", span))
        }
        5 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            Err(Diagnostic::new("LLVM: assert_eq failed", span))
        }
        6 => {
            let Some(instruction) = f.code.get(out as usize) else {
                return Err(error(format!(
                    "invalid trap status location {out}: PC out of range"
                )));
            };
            let Op::Trap { message } = &instruction.op else {
                return Err(error(format!(
                    "invalid trap status location {out}: instruction is not a trap"
                )));
            };
            Err(Diagnostic::new(message.clone(), instruction.span))
        }
        7 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            let message =
                execute::take_native_failure().unwrap_or_else(|| "index out of bounds".into());
            Err(Diagnostic::new(format!("LLVM: {message}"), span))
        }
        8 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            let message = execute::take_native_failure()
                .unwrap_or_else(|| "slice bounds out of range".into());
            Err(Diagnostic::new(format!("LLVM: {message}"), span))
        }
        9 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            let message =
                execute::take_native_failure().unwrap_or_else(|| "list operation failed".into());
            Err(Diagnostic::new(format!("LLVM: {message}"), span))
        }
        10 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            let message = match call_depth_limit {
                Some(limit) => format!("LLVM: call depth exceeds configured limit {limit}"),
                None => "LLVM: call depth exceeds configured limit".into(),
            };
            Err(Diagnostic::new(message, span))
        }
        11 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            Err(Diagnostic::new(
                format!(
                    "LLVM: native call depth exceeds limit {}",
                    emit::NATIVE_CALL_DEPTH_LIMIT
                ),
                span,
            ))
        }
        12 => {
            let span = f.code.get(out as usize).map(|i| i.span).unwrap_or(f.span);
            let message =
                execute::take_native_failure().unwrap_or_else(|| "allocation failed".into());
            Err(Diagnostic::new(format!("LLVM: {message}"), span))
        }
        _ => Err(error(format!("unexpected kernel status {status}"))),
    }
}
pub struct RunReport {
    pub execution: Execution,
    pub native_calls: u64,
    pub compiled_functions: usize,
}
pub fn library_path() -> Result<PathBuf, Diagnostic> {
    #[cfg(feature = "llvm-static")]
    {
        Ok(PathBuf::from("<linked-llvm>"))
    }
    #[cfg(not(feature = "llvm-static"))]
    {
        std::env::var_os("YUZ_LLVM_LIBRARY")
            .map(PathBuf::from)
            .ok_or_else(|| error("set YUZ_LLVM_LIBRARY to the LLVM shared library"))
    }
}
pub fn auto_library_path() -> Option<PathBuf> {
    #[cfg(feature = "llvm-static")]
    {
        library_path().ok()
    }
    #[cfg(not(feature = "llvm-static"))]
    {
        std::env::var_os("YUZ_LLVM_LIBRARY").map(PathBuf::from)
    }
}
pub fn execute(module: &Module) -> Result<Execution, Diagnostic> {
    Ok(execute_report(module, &Options::default())?.execution)
}
pub fn execute_report(module: &Module, options: &Options) -> Result<RunReport, Diagnostic> {
    execute_report_with_resources(module, options, &Default::default())
}
pub fn execute_report_with_resources(
    module: &Module,
    options: &Options,
    resources: &BTreeMap<String, Vec<u8>>,
) -> Result<RunReport, Diagnostic> {
    crate::vm::verify::verify(module)?;
    let mut dispatcher = Dispatcher::new(module, &library_path()?)?;
    // The direct entry invocation below bypasses VM frame creation, so enforce
    // the configured call-depth limit from the top-level entry depth of one.
    dispatcher.call_depth_limit = options.call_depth_limit;
    let compiled_functions = dispatcher.compiled.kernels.len();
    let mut executed_steps = 0;
    let direct = execute::with_native_budget(
        execute::MemoryStats::default(),
        options.limits,
        || dispatcher.call(module, module.entry, &[], &mut executed_steps),
    )?;
    let execution =
        if let Some(value) = direct {
            Execution {
                stdout: String::new(),
                stderr: String::new(),
                value,
                steps: executed_steps,
            }
        } else {
            execute::execute_with_native_and_resources(module, options, &mut dispatcher, resources)?
        };
    Ok(RunReport {
        execution,
        native_calls: dispatcher.native_calls,
        compiled_functions,
    })
}

#[derive(Clone, Copy)]
pub struct TieringPolicy {
    pub hot_threshold: u64,
    pub max_compiled_functions: usize,
}
impl Default for TieringPolicy {
    fn default() -> Self {
        Self {
            hot_threshold: 64,
            max_compiled_functions: 128,
        }
    }
}
pub struct TieredReport {
    pub execution: Execution,
    pub native_calls: u64,
    pub compiled_functions: usize,
    pub vm_calls: u64,
    pub compilation_failures: usize,
    pub last_compile_error: Option<Diagnostic>,
}
struct PendingJob {
    receiver: mpsc::Receiver<Result<SendCompiled, Diagnostic>>,
    handle: Option<JoinHandle<()>>,
}
impl PendingJob {
    fn poll(&self) -> Option<Result<SendCompiled, Diagnostic>> {
        match self.receiver.try_recv() {
            Ok(result) => Some(result),
            Err(mpsc::TryRecvError::Empty) => None,
            Err(mpsc::TryRecvError::Disconnected) => Some(Err(error(
                "background compilation worker terminated without reporting a result",
            ))),
        }
    }
    fn wait(&self) -> Result<SendCompiled, Diagnostic> {
        self.receiver.recv().unwrap_or_else(|_| {
            Err(error(
                "background compilation worker terminated without reporting a result",
            ))
        })
    }
    fn join(mut self) -> Result<(), Diagnostic> {
        match self.handle.take() {
            Some(handle) => handle.join().map_err(|payload| {
                error(format!(
                    "background compilation worker panicked: {}",
                    panic_message(payload)
                ))
            }),
            None => Ok(()),
        }
    }
}
impl Drop for PendingJob {
    fn drop(&mut self) {
        if let Some(handle) = self.handle.take() {
            let _ = handle.join();
        }
    }
}
fn panic_message(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_string()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        "unknown panic payload".into()
    }
}
fn finish_job(
    job: PendingJob,
    ready: Option<Result<SendCompiled, Diagnostic>>,
) -> Result<SendCompiled, Diagnostic> {
    let outcome = match ready {
        Some(outcome) => outcome,
        None => job.wait(),
    };
    let joined = job.join();
    match joined {
        Ok(()) => outcome,
        Err(join_error) => Err(join_error),
    }
}
pub struct TieredDispatcher<'m> {
    module: &'m Module,
    path: PathBuf,
    policy: TieringPolicy,
    eligible: Vec<bool>,
    counts: Vec<u64>,
    osr_counts: BTreeMap<(FunctionId, u32), u64>,
    async_compilation: bool,
    compiled: BTreeMap<FunctionId, Dispatcher<'m>>,
    pending: BTreeMap<FunctionId, PendingJob>,
    disabled: BTreeSet<FunctionId>,
    call_depth_limit: Option<usize>,
    vm_depth: usize,
    pub native_calls: u64,
    pub vm_calls: u64,
    pub compilation_failures: usize,
    pub last_compile_error: Option<Diagnostic>,
}
impl<'m> TieredDispatcher<'m> {
    /// Construct the synchronous tiered dispatcher. Hot functions compile
    /// inline and run natively on the same call, preserving exact counts.
    pub fn new(module: &'m Module, path: &Path, policy: TieringPolicy) -> Result<Self, Diagnostic> {
        Self::new_with_mode(module, path, policy, false)
    }
    /// Construct a tiered dispatcher whose hot functions compile on background
    /// worker threads. The call that spawns a job runs in the VM; completed
    /// jobs are installed by polling/draining and used by later calls.
    pub fn new_async(
        module: &'m Module,
        path: &Path,
        policy: TieringPolicy,
    ) -> Result<Self, Diagnostic> {
        Self::new_with_mode(module, path, policy, true)
    }
    fn new_with_mode(
        module: &'m Module,
        path: &Path,
        policy: TieringPolicy,
        async_compilation: bool,
    ) -> Result<Self, Diagnostic> {
        if policy.hot_threshold == 0 {
            return Err(error("hot threshold must be positive"));
        }
        let mut eligible = vec![false; module.functions.len()];
        for id in emit::eligible_functions(module)? {
            eligible[id as usize] = true;
        }
        Ok(Self {
            module,
            path: path.to_path_buf(),
            policy,
            eligible,
            counts: vec![0; module.functions.len()],
            osr_counts: BTreeMap::new(),
            async_compilation,
            compiled: BTreeMap::new(),
            pending: BTreeMap::new(),
            disabled: BTreeSet::new(),
            call_depth_limit: None,
            vm_depth: 0,
            native_calls: 0,
            vm_calls: 0,
            compilation_failures: 0,
            last_compile_error: None,
        })
    }
    /// Toggle asynchronous background compilation. Intended for construction
    /// chains before executing calls.
    pub fn with_async_compilation(mut self, enabled: bool) -> Self {
        self.async_compilation = enabled;
        self
    }
    /// Configure the logical VM call-depth limit used by direct dispatcher
    /// invocations (the VM supplies its options automatically when dispatching).
    pub fn with_call_depth_limit(mut self, limit: Option<usize>) -> Self {
        self.call_depth_limit = limit;
        self
    }
    pub fn set_call_depth_limit(&mut self, limit: Option<usize>) {
        self.call_depth_limit = limit;
    }
    pub fn compiled_functions(&self) -> usize {
        self.compiled.len()
    }
    pub fn pending_compilations(&self) -> usize {
        self.pending.len()
    }
    fn spawn_compilation(&mut self, function: FunctionId) -> Result<(), Diagnostic> {
        let module = self.module.clone();
        let path = self.path.clone();
        let (sender, receiver) = mpsc::channel();
        let handle = thread::Builder::new()
            .name(format!("yuz-jit-{function}"))
            .spawn(move || {
                let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let emitted = emit::emit_function_with_osr(&module, function)?;
                    CompiledJit::from_emission(&path, emitted)
                }));
                let outcome = match outcome {
                    Ok(result) => result.map(SendCompiled),
                    Err(payload) => Err(error(format!(
                        "background compilation worker panicked: {}",
                        panic_message(payload)
                    ))),
                };
                let _ = sender.send(outcome);
            })
            .map_err(|e| {
                error(format!(
                    "failed to spawn background compilation worker: {e}"
                ))
            })?;
        self.pending.insert(
            function,
            PendingJob {
                receiver,
                handle: Some(handle),
            },
        );
        Ok(())
    }
    fn record_compilation_failure(&mut self, function: FunctionId, e: Diagnostic) {
        self.disabled.insert(function);
        self.compilation_failures = self.compilation_failures.saturating_add(1);
        let declaration = &self.module.functions[function as usize];
        self.last_compile_error = Some(Diagnostic::new(
            format!("{}: {}", declaration.name, e.message),
            declaration.span,
        ));
    }
    fn settle_compilation(
        &mut self,
        function: FunctionId,
        outcome: Result<SendCompiled, Diagnostic>,
    ) {
        match outcome {
            Ok(compiled) => {
                let dispatcher = Dispatcher::from_compiled(self.module, compiled.0);
                self.compiled.insert(function, dispatcher);
            }
            Err(e) => self.record_compilation_failure(function, e),
        }
    }
    /// Nonblocking poll: install completed background jobs and record failed
    /// ones (disabling each failed function exactly once). Returns the number
    /// of jobs settled by this poll.
    pub fn poll_compilations(&mut self) -> usize {
        let functions: Vec<FunctionId> = self.pending.keys().copied().collect();
        let mut settled = 0usize;
        for function in functions {
            let Some(ready) = self.pending.get(&function).and_then(|job| job.poll()) else {
                continue;
            };
            let Some(job) = self.pending.remove(&function) else {
                continue;
            };
            let outcome = finish_job(job, Some(ready));
            self.settle_compilation(function, outcome);
            settled = settled.saturating_add(1);
        }
        settled
    }
    /// Block until every in-flight background compilation finishes, joining
    /// all worker threads and installing outcomes in deterministic FunctionId
    /// order. Compilation failures are recorded as disabled functions and do
    /// not return an error from this method.
    pub fn wait_for_pending(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        for (function, job) in pending {
            let outcome = finish_job(job, None);
            self.settle_compilation(function, outcome);
        }
    }
    /// Safely reclaim one compiled native kernel (and any in-flight background
    /// compilation for it). Taking `&mut self` guarantees no kernel invocation
    /// is active; the worker thread is joined and its outcome is dropped on
    /// this thread, disposing the LLJIT instance. A hot call may compile the
    /// function again later. Returns whether a compiled kernel was removed.
    pub fn reclaim_compiled(&mut self, function: FunctionId) -> bool {
        if let Some(job) = self.pending.remove(&function) {
            let _ = finish_job(job, None);
        }
        self.compiled.remove(&function).is_some()
    }
    /// Safely reclaim every compiled kernel and join/discard all pending
    /// background compilations. Returns the number of compiled kernels
    /// released; hot functions may be compiled again on later calls.
    pub fn reclaim_all_compiled(&mut self) -> usize {
        let pending = std::mem::take(&mut self.pending);
        for (_function, job) in pending {
            let _ = finish_job(job, None);
        }
        let count = self.compiled.len();
        self.compiled.clear();
        count
    }
    fn dispatch_call(
        &mut self,
        module: &Module,
        function: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        let count = {
            let count = self
                .counts
                .get_mut(function as usize)
                .ok_or_else(|| error("function ID out of bounds"))?;
            *count = count.saturating_add(1);
            *count
        };
        let vm_depth = self.vm_depth;
        let call_depth_limit = self.call_depth_limit;
        if let Some(compiled) = self.compiled.get_mut(&function) {
            compiled.vm_depth = vm_depth;
            compiled.call_depth_limit = call_depth_limit;
            self.native_calls = self.native_calls.saturating_add(1);
            return compiled.call(module, function, args, executed_steps);
        }
        if !self.disabled.contains(&function)
            && self.eligible[function as usize]
            && count >= self.policy.hot_threshold
            && !self.pending.contains_key(&function)
            && self.compiled.len().saturating_add(self.pending.len())
                < self.policy.max_compiled_functions
        {
            if self.async_compilation {
                if let Err(e) = self.spawn_compilation(function) {
                    self.record_compilation_failure(function, e);
                }
                return Ok(None);
            }
            match Dispatcher::new_function(self.module, function, &self.path) {
                Ok(mut compiled) => {
                    compiled.vm_depth = vm_depth;
                    compiled.call_depth_limit = call_depth_limit;
                    self.native_calls = self.native_calls.saturating_add(1);
                    let result = compiled.call(module, function, args, executed_steps);
                    self.compiled.insert(function, compiled);
                    return result;
                }
                Err(e) => self.record_compilation_failure(function, e),
            }
        }
        Ok(None)
    }
    fn dispatch_osr(
        &mut self,
        module: &Module,
        function: FunctionId,
        target: u32,
        registers: &[Option<Value>],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        if !self.eligible[function as usize] || self.disabled.contains(&function) {
            return Ok(None);
        }
        let code_len = self.module.functions[function as usize].code.len();
        if target as usize >= code_len {
            return Ok(None);
        }
        let vm_depth = self.vm_depth;
        let call_depth_limit = self.call_depth_limit;
        if self.compiled.contains_key(&function) {
            let has_osr = match self.compiled.get(&function) {
                Some(compiled) => compiled.has_osr(function, target),
                None => false,
            };
            if !has_osr {
                return Ok(None);
            }
            if let Some(compiled) = self.compiled.get_mut(&function) {
                compiled.vm_depth = vm_depth;
                compiled.call_depth_limit = call_depth_limit;
                self.native_calls = self.native_calls.saturating_add(1);
                return compiled.invoke_osr(module, function, target, registers, executed_steps);
            }
            return Ok(None);
        }
        let count = {
            let count = self.osr_counts.entry((function, target)).or_insert(0);
            *count = count.saturating_add(1);
            *count
        };
        if count < self.policy.hot_threshold
            || self.pending.contains_key(&function)
            || self.compiled.len().saturating_add(self.pending.len())
                >= self.policy.max_compiled_functions
        {
            return Ok(None);
        }
        if !is_backward_target(&self.module.functions[function as usize], target) {
            return Ok(None);
        }
        if self.async_compilation {
            if let Err(e) = self.spawn_compilation(function) {
                self.record_compilation_failure(function, e);
            }
            return Ok(None);
        }
        match Dispatcher::new_function(self.module, function, &self.path) {
            Ok(mut compiled) => {
                compiled.vm_depth = vm_depth;
                compiled.call_depth_limit = call_depth_limit;
                let result = if compiled.has_osr(function, target) {
                    self.native_calls = self.native_calls.saturating_add(1);
                    compiled.invoke_osr(module, function, target, registers, executed_steps)
                } else {
                    Ok(None)
                };
                self.compiled.insert(function, compiled);
                result
            }
            Err(e) => {
                self.record_compilation_failure(function, e);
                Ok(None)
            }
        }
    }
}
impl Drop for TieredDispatcher<'_> {
    fn drop(&mut self) {
        let pending = std::mem::take(&mut self.pending);
        for (_function, job) in pending {
            // Join every worker and discard results; CompiledJit disposes its
            // LLJIT on the main thread when the outcome is dropped.
            let _ = finish_job(job, None);
        }
    }
}
impl NativeDispatcher for TieredDispatcher<'_> {
    fn call(
        &mut self,
        module: &Module,
        function: FunctionId,
        args: &[Value],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        if !std::ptr::eq(module, self.module) {
            return Err(error("dispatcher belongs to a different module"));
        }
        self.poll_compilations();
        let result = self.dispatch_call(module, function, args, executed_steps);
        self.poll_compilations();
        result
    }
    fn osr(
        &mut self,
        module: &Module,
        function: FunctionId,
        target: u32,
        registers: &[Option<Value>],
        executed_steps: &mut u64,
    ) -> Result<Option<Value>, Diagnostic> {
        if !std::ptr::eq(module, self.module) {
            return Err(error("dispatcher belongs to a different module"));
        }
        if function as usize >= self.module.functions.len() {
            return Err(error("function ID out of bounds"));
        }
        self.poll_compilations();
        let result = self.dispatch_osr(module, function, target, registers, executed_steps);
        self.poll_compilations();
        result
    }
    fn on_vm_entry(&mut self, _module: &Module, _function: FunctionId) {
        self.vm_calls = self.vm_calls.saturating_add(1);
    }
    fn set_vm_depth(&mut self, base_depth: usize, call_depth_limit: Option<usize>) {
        self.vm_depth = base_depth;
        self.call_depth_limit = call_depth_limit;
    }
    fn enforces_call_depth(&self) -> bool {
        true
    }
    fn supports_aggregate_abi(&self) -> bool {
        true
    }
}
pub fn execute_tiered(
    module: &Module,
    options: &Options,
    policy: TieringPolicy,
    path: &Path,
) -> Result<TieredReport, Diagnostic> {
    execute_tiered_with_resources(module, options, policy, path, &Default::default())
}
pub fn execute_tiered_with_resources(
    module: &Module,
    options: &Options,
    policy: TieringPolicy,
    path: &Path,
    resources: &BTreeMap<String, Vec<u8>>,
) -> Result<TieredReport, Diagnostic> {
    let mut dispatcher = TieredDispatcher::new(module, path, policy)?;
    let execution =
        execute::execute_with_native_and_resources(module, options, &mut dispatcher, resources)?;
    Ok(TieredReport {
        execution,
        native_calls: dispatcher.native_calls,
        compiled_functions: dispatcher.compiled.len(),
        vm_calls: dispatcher.vm_calls,
        compilation_failures: dispatcher.compilation_failures,
        last_compile_error: dispatcher.last_compile_error.take(),
    })
}
/// Run with background tiered compilation and wait for every spawned job
/// before returning. Jobs that finish after the last VM call are still
/// installed, so `compiled_functions` includes them even if they never ran
/// natively and `native_calls` only counts actual kernel invocations.
pub fn execute_tiered_async(
    module: &Module,
    options: &Options,
    policy: TieringPolicy,
    path: &Path,
) -> Result<TieredReport, Diagnostic> {
    execute_tiered_async_with_resources(module, options, policy, path, &Default::default())
}
/// Asynchronous counterpart to `execute_tiered_with_resources`. Pending
/// background compilations are drained even when VM execution returns an
/// error, ensuring workers are joined and report counters are deterministic.
pub fn execute_tiered_async_with_resources(
    module: &Module,
    options: &Options,
    policy: TieringPolicy,
    path: &Path,
    resources: &BTreeMap<String, Vec<u8>>,
) -> Result<TieredReport, Diagnostic> {
    let mut dispatcher = TieredDispatcher::new_async(module, path, policy)?;
    let execution =
        execute::execute_with_native_and_resources(module, options, &mut dispatcher, resources);
    dispatcher.wait_for_pending();
    let execution = execution?;
    Ok(TieredReport {
        execution,
        native_calls: dispatcher.native_calls,
        compiled_functions: dispatcher.compiled.len(),
        vm_calls: dispatcher.vm_calls,
        compilation_failures: dispatcher.compilation_failures,
        last_compile_error: dispatcher.last_compile_error.take(),
    })
}
