//! Verified, bounded LLVM text for scalar, immutable String and supported
//! scalar/String List bytecode kernels. Eligible scalar/string/list functions
//! may make direct native calls to other eligible scalar/string/list functions,
//! including direct and mutual recursion. Every native call site checks the
//! configured VM call-depth limit and a fixed native call-depth safety limit
//! before entering a callee, so recursion has explicit terminal diagnostics
//! instead of an unchecked machine stack. Native
//! scalar builtins are Abs, Sqrt, Min, Max, IsFinite, IsNaN, Assert,
//! AssertEq, the rounding family Floor, Ceil, Round and Trunc, and the math
//! builtins Pow, Sin, Cos, Tan, Asin, Acos, Atan, Atan2, Exp, Log, Log10,
//! Log2, Sinh, Cosh and Tanh. Native immutable-String support covers String
//! parameters/returns/registers, String constants, `len` (Unicode scalar
//! count), String `index` (Unicode scalar `char`) and `slice` (half-open or
//! inclusive Unicode scalar substring), String concatenation and
//! ordering/equality, `assert_eq`, and the string builtins Contains,
//! StartsWith, EndsWith, IndexOf, LastIndexOf, Trim, TrimStart, TrimEnd,
//! ToLower, ToUpper, Replace, Split, Chars and Join. Native List support
//! covers List handles whose element type is a native scalar or String:
//! parameters, returns, registers, List literals, `len`, `index`,
//! `store index`, `push` and deep/scalar `clone`. Native View support covers
//! non-growing Slice handles over Lists/Views/Arrays whose element type is a
//! native scalar or String: parameters, returns, registers, View creation
//! from List/View/Array ranges, List/Array-to-View cast, `len`, `index` and
//! `store index`. Native Array support covers fixed Array handles whose
//! element type is a native scalar or String: literals, by-value parameter
//! entry copies, Copy/Cast/Clone deep clones, `len`, `index`, `store index`,
//! and Array-to-View conversion. Native Struct support covers non-generic
//! inline structs whose fields are native scalar/String values: descriptor-
//! driven construction, by-value entry copies and Copy/Cast/Clone deep clones,
//! and Field/StoreField access. Each String, List, View, Array or Struct
//! register owns one strong managed reference: entries retain borrowed
//! argument handles (Arrays/Structs deep-clone for by-value semantics),
//! register writes release the previous pointer, returns move ownership into
//! `%out`, and every return/error exit releases still-owned registers. CFG last-use
//! analysis elides retain+release pairs: a Copy or same-type Cast whose
//! managed source register is dead afterwards moves the pointer and clears the
//! source slot, and a self copy/cast is a no-op, so no refcount traffic is
//! emitted for those copies. List/View element handles are borrowed pointer
//! bits in slot arrays and `%out`. Native String/List allocations reserve
//! receipts against the active VM MemoryStats and resource limits (shared
//! live-heap/string/collection counters); allocation/budget failures report
//! terminal status 12 (or status 8/9 with a pending budget diagnostic) and
//! release live handles. Call argument/result and List/View index scratch
//! buffers reuse one entry-prologue scratch array sized to the widest single
//! instruction instead of one alloca per bytecode pc.
//! Transcendental math, float remainder and String/List helpers call host
//! runtime wrapper symbols (`@yuz_rt_*`) registered as absolute symbols in the
//! JITDylib; no direct dynamic libm lookup occurs. Trap emits terminal status
//! 6 without embedding its message in IR: the call reads the diagnostic from
//! the trap instruction at the reported PC, so direct native calls to
//! trap-containing functions are declined. Print, Println, collection
//! List/View/Array/Slice/Index/Get/Push/Clone/Join operations outside the
//! supported List subset and other managed or effectful operations stay
//! VM-executed. No execution, loader, dispatcher fallback, target selection or
//! LLVM binding. OSR emission adds one
//! `@yuz_osr_{id}_{target}` entry symbol per static backward branch target of
//! an explicitly selected function, using the same kernel ABI with every
//! register slot decoded from `%args` and String and List slots retained on
//! entry.
use crate::{
    ast::{BinaryOp, Diagnostic, Span, UnaryOp},
    vm::{ir::*, verify},
};
use std::{
    collections::BTreeSet,
    fmt::{self, Write},
};

const MAX_IR_BYTES: usize = 32 * 1024 * 1024;
/// Hard bound on nested native kernel activations, independent of VM frames.
/// Direct recursion still uses machine stack frames, so even with no configured
/// VM call-depth limit the generated call sites stop cleanly at this depth.
pub const NATIVE_CALL_DEPTH_LIMIT: u64 = 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Emission {
    pub ir: String,
    pub functions: Vec<FunctionId>,
    /// Sorted `(function, target PC)` entries emitted as `@yuz_osr_*` symbols.
    pub osr: Vec<(FunctionId, u32)>,
}

fn error(message: &str, span: Span) -> Diagnostic {
    Diagnostic::new(format!("LLVM emission: {message}"), span)
}
struct Text {
    ir: String,
    span: Span,
}
impl Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let len = self.ir.len().checked_add(text.len()).ok_or(fmt::Error)?;
        if len > MAX_IR_BYTES {
            return Err(fmt::Error);
        }
        self.ir.try_reserve(text.len()).map_err(|_| fmt::Error)?;
        self.ir.push_str(text);
        Ok(())
    }
}
impl Text {
    fn line(&mut self, args: fmt::Arguments<'_>) -> Result<(), Diagnostic> {
        self.write_fmt(args)
            .and_then(|_| self.write_char('\n'))
            .map_err(|_| error("IR exceeds 32 MiB limit or allocation failed", self.span))
    }
}
fn scalar(ty: &ValueType) -> bool {
    matches!(
        ty,
        ValueType::Unit
            | ValueType::Bool
            | ValueType::Char
            | ValueType::Int {
                bits: 8 | 16 | 32 | 64,
                ..
            }
            | ValueType::Float { bits: 32 | 64 }
    )
}
/// Deterministic kind codes shared with the native List runtime helpers.
#[cfg(feature = "llvm-jit")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ListElementKind {
    Unit,
    Bool,
    Char,
    Int { bits: u8, signed: bool },
    Float32,
    Float64,
    String,
}
pub(crate) fn list_kind(ty: &ValueType) -> Option<i32> {
    Some(match ty {
        ValueType::Unit => 0,
        ValueType::Bool => 1,
        ValueType::Char => 2,
        ValueType::Int {
            bits: 8,
            signed: true,
        } => 3,
        ValueType::Int {
            bits: 8,
            signed: false,
        } => 4,
        ValueType::Int {
            bits: 16,
            signed: true,
        } => 5,
        ValueType::Int {
            bits: 16,
            signed: false,
        } => 6,
        ValueType::Int {
            bits: 32,
            signed: true,
        } => 7,
        ValueType::Int {
            bits: 32,
            signed: false,
        } => 8,
        ValueType::Int {
            bits: 64,
            signed: true,
        } => 9,
        ValueType::Int {
            bits: 64,
            signed: false,
        } => 10,
        ValueType::Float { bits: 32 } => 11,
        ValueType::Float { bits: 64 } => 12,
        ValueType::String => 13,
        _ => return None,
    })
}
#[cfg(feature = "llvm-jit")]
pub(crate) fn list_kind_spec(kind: i32) -> Option<ListElementKind> {
    Some(match kind {
        0 => ListElementKind::Unit,
        1 => ListElementKind::Bool,
        2 => ListElementKind::Char,
        3 => ListElementKind::Int {
            bits: 8,
            signed: true,
        },
        4 => ListElementKind::Int {
            bits: 8,
            signed: false,
        },
        5 => ListElementKind::Int {
            bits: 16,
            signed: true,
        },
        6 => ListElementKind::Int {
            bits: 16,
            signed: false,
        },
        7 => ListElementKind::Int {
            bits: 32,
            signed: true,
        },
        8 => ListElementKind::Int {
            bits: 32,
            signed: false,
        },
        9 => ListElementKind::Int {
            bits: 64,
            signed: true,
        },
        10 => ListElementKind::Int {
            bits: 64,
            signed: false,
        },
        11 => ListElementKind::Float32,
        12 => ListElementKind::Float64,
        13 => ListElementKind::String,
        _ => return None,
    })
}
fn native_element(ty: &ValueType) -> bool {
    scalar(ty) || matches!(ty, ValueType::String)
}
fn native_list(ty: &ValueType) -> bool {
    matches!(ty, ValueType::List { element } if native_element(element))
}
fn native_slice(ty: &ValueType) -> bool {
    matches!(ty, ValueType::Slice { element } if native_element(element))
}
fn native_array(ty: &ValueType) -> bool {
    matches!(ty, ValueType::Array { element, .. } if native_element(element))
}
fn native_struct(ty: &ValueType) -> bool {
    matches!(
        ty,
        ValueType::Struct {
            arguments,
            fields,
            ..
        } if arguments.is_empty() && fields.iter().all(|field| native_element(&field.ty))
    )
}
fn native_enum(ty: &ValueType) -> bool {
    matches!(
        ty,
        ValueType::Enum {
            arguments,
            variants,
            ..
        } if arguments.is_empty()
            && variants
                .iter()
                .all(|variant| variant.payload.iter().all(native_element))
    )
}
fn native_collection(ty: &ValueType) -> bool {
    matches!(ty, ValueType::String)
        || native_list(ty)
        || native_slice(ty)
        || native_array(ty)
}
fn native_type(ty: &ValueType) -> bool {
    native_element(ty)
        || native_list(ty)
        || native_slice(ty)
        || native_array(ty)
        || native_struct(ty)
        || native_enum(ty)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum HandleKind {
    String,
    List,
    Slice,
    Array,
    Struct,
    Enum,
}
impl HandleKind {
    fn retain(self) -> &'static str {
        match self {
            Self::String => "yuz_rt_string_retain",
            Self::List => "yuz_rt_list_retain",
            Self::Slice => "yuz_rt_slice_retain",
            Self::Array => "yuz_rt_array_retain",
            Self::Struct => "yuz_rt_struct_retain",
            Self::Enum => "yuz_rt_enum_retain",
        }
    }
    fn release(self) -> &'static str {
        match self {
            Self::String => "yuz_rt_string_release",
            Self::List => "yuz_rt_list_release",
            Self::Slice => "yuz_rt_slice_release",
            Self::Array => "yuz_rt_array_release",
            Self::Struct => "yuz_rt_struct_release",
            Self::Enum => "yuz_rt_enum_release",
        }
    }
}
fn handle_kind(ty: &ValueType) -> Option<HandleKind> {
    match ty {
        ValueType::String => Some(HandleKind::String),
        ValueType::List { element } if native_element(element) => Some(HandleKind::List),
        ValueType::Slice { element } if native_element(element) => Some(HandleKind::Slice),
        ValueType::Array { element, .. } if native_element(element) => Some(HandleKind::Array),
        ValueType::Struct { .. } if native_struct(ty) => Some(HandleKind::Struct),
        ValueType::Enum { .. } if native_enum(ty) => Some(HandleKind::Enum),
        _ => None,
    }
}
fn list_element(ty: &ValueType) -> Option<&ValueType> {
    match ty {
        ValueType::List { element } if native_element(element) => Some(element),
        _ => None,
    }
}
fn slice_element(ty: &ValueType) -> Option<&ValueType> {
    match ty {
        ValueType::Slice { element } if native_element(element) => Some(element),
        _ => None,
    }
}
fn array_element(ty: &ValueType) -> Option<&ValueType> {
    match ty {
        ValueType::Array { element, .. } if native_element(element) => Some(element),
        _ => None,
    }
}
fn native_candidate(f: &Function) -> bool {
    native_type(&f.return_type)
        && f.params.iter().all(|p| native_type(&p.ty))
        && f.registers.iter().all(native_type)
        && f.code.iter().all(|i| {
            let register = |r: Register| &f.registers[r as usize];
            match &i.op {
                Op::Drop { .. }
                | Op::Constant { .. }
                | Op::Copy { .. }
                | Op::Unary { .. }
                | Op::Cast { .. }
                | Op::Jump { .. }
                | Op::Branch { .. }
                | Op::Call { .. }
                | Op::Return { .. }
                | Op::Trap { .. } => true,
                Op::Binary { left, .. } => !matches!(
                    register(*left),
                    ValueType::List { .. }
                        | ValueType::Slice { .. }
                        | ValueType::Array { .. }
                        | ValueType::Struct { .. }
                        | ValueType::Enum { .. }
                ),
                Op::Len { base, .. } => native_collection(register(*base)),
                Op::List { dst, .. } => native_list(register(*dst)),
                Op::Array { dst, .. } => native_array(register(*dst)),
                Op::Struct { dst, .. } => native_struct(register(*dst)),
                Op::Enum { dst, .. } => native_enum(register(*dst)),
                Op::EnumTag { src, .. } => native_enum(register(*src)),
                Op::EnumPayload { src, .. } => native_enum(register(*src)),
                Op::Field { base, .. } => native_struct(register(*base)),
                Op::StoreField { base, .. } => native_struct(register(*base)),
                Op::Clone { src, .. } => {
                    native_array(register(*src))
                        || native_list(register(*src))
                        || native_struct(register(*src))
                        || native_enum(register(*src))
                }
                Op::Index { base, .. } => native_collection(register(*base)),
                Op::StoreIndex { base, .. } => {
                    native_list(register(*base))
                        || native_slice(register(*base))
                        || native_array(register(*base))
                }
                Op::Push { dst, base, .. } => {
                    native_list(register(*base)) && register(*dst) == &ValueType::Unit
                }
                Op::Slice { base, dst, .. } => {
                    let (base, dst) = (register(*base), register(*dst));
                    (base == &ValueType::String && dst == &ValueType::String)
                        || matches!(
                            (base, dst),
                            (
                                ValueType::List { element: source }
                                    | ValueType::Slice { element: source }
                                    | ValueType::Array { element: source, .. },
                                ValueType::Slice { element: target }
                            ) if source == target
                        )
                }
                Op::Builtin { builtin, args, .. } => {
                    matches!(
                        builtin,
                        Builtin::Abs
                            | Builtin::Sqrt
                            | Builtin::Min
                            | Builtin::Max
                            | Builtin::IsFinite
                            | Builtin::IsNaN
                            | Builtin::Assert
                            | Builtin::AssertEq
                            | Builtin::Floor
                            | Builtin::Ceil
                            | Builtin::Round
                            | Builtin::Trunc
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
                            | Builtin::Contains
                            | Builtin::StartsWith
                            | Builtin::EndsWith
                            | Builtin::IndexOf
                            | Builtin::LastIndexOf
                            | Builtin::Trim
                            | Builtin::TrimStart
                            | Builtin::TrimEnd
                            | Builtin::ToLower
                            | Builtin::ToUpper
                            | Builtin::Replace
                            | Builtin::Split
                            | Builtin::Chars
                            | Builtin::Join,
                    ) && (*builtin != Builtin::AssertEq
                        || !matches!(
                            register(args[0]),
                            ValueType::List { .. }
                                | ValueType::Slice { .. }
                                | ValueType::Array { .. }
                                | ValueType::Struct { .. }
                                | ValueType::Enum { .. }
                        ))
                }
                _ => false,
            }
        })
}
fn ty(ty: &ValueType) -> String {
    match ty {
        ValueType::Unit => "i8".into(),
        ValueType::Bool => "i1".into(),
        ValueType::Char => "i32".into(),
        ValueType::Int { bits, .. } => format!("i{bits}"),
        ValueType::Float { bits: 32 } => "float".into(),
        ValueType::Float { bits: 64 } => "double".into(),
        ValueType::String => "ptr".into(),
        ValueType::List { element } if native_element(element) => "ptr".into(),
        ValueType::Slice { element } if native_element(element) => "ptr".into(),
        ValueType::Array { element, .. } if native_element(element) => "ptr".into(),
        ValueType::Struct { .. } if native_struct(ty) => "ptr".into(),
        ValueType::Enum { .. } if native_enum(ty) => "ptr".into(),
        _ => {
            unreachable!(
                "only verified scalar/string/list/view/array/struct/enum functions are emitted"
            )
        }
    }
}

/// Verify every function before eligibility selection. Skipped functions have
/// no kernel symbol: the parent's dispatcher may decline them with None.
/// A scalar, immutable-String or supported-List function is eligible only when
/// every transitive direct call target is also an eligible scalar/String/List
/// function. Direct and mutual recursion among eligible functions is allowed;
/// calls to other types or unsupported targets decline the whole calling chain.
/// Native calls enforce the configured VM call-depth limit (combined with the
/// enclosing VM frame depth) and the fixed `NATIVE_CALL_DEPTH_LIMIT` safety cap
/// at each call site. Supported native scalar builtins are Abs,
/// Sqrt, Min, Max, IsFinite, IsNaN, Assert, AssertEq, Floor, Ceil, Round,
/// Trunc, Pow, Sin, Cos, Tan, Asin, Acos, Atan, Atan2, Exp, Log, Log10, Log2,
/// Sinh, Cosh and Tanh. Native String support covers String constants, `len`
/// on String (Unicode scalar count), String `index` (Unicode scalar `char`)
/// and `slice` (half-open or inclusive Unicode scalar substring), String `+`
/// concatenation and content equality/ordering, string `assert_eq`, and the
/// string builtins Contains, StartsWith, EndsWith, IndexOf, LastIndexOf,
/// Trim, TrimStart, TrimEnd, ToLower, ToUpper and Replace, backed by
/// immutable `Rc<HeapString>` ownership helpers. Native List support covers
/// List handles whose element type is a native scalar or String, List
/// literals, `len`, `index`, `store index` and `push`, backed by
/// `Rc<HeapList>` ownership and element-slot helpers, native View support
/// uses `Rc<SliceValue>` handles over the same shared storage with
/// slice creation/len/index/store helpers, and native Array support uses
/// `Rc<HeapStorage>` handles with by-value clone/len/index/store/View helpers.
/// The String/List/View/Array index, slice and collection-operation helpers
/// report invalid or out-of-range bounds through terminal statuses 7, 8 and 9
/// instead of returning partial values. Print/Println, Snapshot/Map/Filter,
/// View/Array equality and assert_eq, Weak and other managed or effectful
/// operations stay VM-executed. Float remainder, transcendental math and String/List helpers
/// call host runtime wrappers registered as absolute symbols in the JITDylib.
/// Trap instructions are emitted as terminal status 6.
/// A function that
/// directly calls a trap-containing function is declined so the dispatcher can
/// map status 6 back to the trap instruction's own PC and message; that also
/// declines every transitive caller of a trap-containing function. A
/// trap-containing function that calls another trap-containing function is
/// declined conservatively as well. Trap-containing functions that call no
/// trap-containing function remain eligible as dispatcher-called targets, and
/// they may still directly call ordinary eligible helpers.
/// Kernel ABI: char values use i32 Unicode scalar code points in u64 bit
/// slots; String handles, supported List handles, native View handles and
/// native Array backing handles are borrowed `Rc<HeapString>`/`Rc<HeapList>`/
/// `Rc<SliceValue>`/`Rc<HeapStorage>` pointer bits in u64 slots and `%out`
/// (entry retains Strings/Lists/Views and deep-clones Arrays, return transfers
/// ownership). The third pointer addresses a
/// four-u64 runtime state: offset 0 accumulated saturating steps, offset 8 base
/// VM frame depth enclosing the kernel invocation, offset 16 configured VM
/// call-depth limit (0 means none), and offset 24 current native call depth.
/// The dispatcher initializes this state; direct native calls share it and
/// update/restore the native depth around each callee. i32 status is 0 success,
/// 2 division by zero, 3 invalid Unicode scalar cast, 4 assertion failed,
/// 5 assert_eq failed, 6 terminal trap diagnostic whose message is read from
/// the trap instruction at the reported PC, 7 invalid or out-of-bounds
/// String/List index, 8 invalid or overflowed String slice bounds, 9 List
/// construction/mutation failure, 10 configured call-depth limit exceeded,
/// 11 native call-depth safety limit exceeded, or 12 managed String
/// allocation/budget failure. Statuses 8 and 9 also carry the pending budget
/// diagnostic when the operation itself was valid. On error out contains the
/// failing PC and all still-owned String and List registers have been released.
pub fn eligible_functions(module: &Module) -> Result<Vec<FunctionId>, Diagnostic> {
    verify::verify(module)?;
    let count = module.functions.len();
    let base: Vec<bool> = module.functions.iter().map(native_candidate).collect();
    let trap: Vec<bool> = module
        .functions
        .iter()
        .map(|f| {
            f.code
                .iter()
                .any(|instruction| matches!(instruction.op, Op::Trap { .. }))
        })
        .collect();
    let dependencies: Vec<Vec<FunctionId>> = module
        .functions
        .iter()
        .map(|f| {
            f.code
                .iter()
                .filter_map(|instruction| match &instruction.op {
                    Op::Call { function, .. } => Some(*function),
                    _ => None,
                })
                .collect()
        })
        .collect();
    // Greatest fixed point over the direct-call graph: start with every
    // locally candidate function and drop any function whose direct callee is
    // missing, locally ineligible, or trap-containing. A reverse call-edge
    // worklist cascades removal to callers, declining every transitive caller
    // of an unsupported/trap target while preserving cycles of ordinary
    // eligible functions (direct and mutual recursion).
    let mut eligible = base;
    let mut callers = vec![Vec::new(); count];
    let mut queue = Vec::new();
    for id in 0..count {
        if !eligible[id] {
            continue;
        }
        for &dependency in &dependencies[id] {
            let dependency = dependency as usize;
            if dependency < count {
                callers[dependency].push(id);
            }
        }
        let bad_dependency = dependencies[id].iter().any(|&dependency| {
            let dependency = dependency as usize;
            dependency >= count || !eligible[dependency] || trap[dependency]
        });
        if bad_dependency {
            queue.push(id);
        }
    }
    while let Some(id) = queue.pop() {
        if !eligible[id] {
            continue;
        }
        eligible[id] = false;
        queue.extend(
            callers[id]
                .iter()
                .copied()
                .filter(|caller| eligible[*caller]),
        );
    }
    Ok(eligible
        .iter()
        .enumerate()
        .filter(|(_, keep)| **keep)
        .map(|(id, _)| id as FunctionId)
        .collect())
}
pub fn emit(module: &Module) -> Result<Emission, Diagnostic> {
    render(module, eligible_functions(module)?, &BTreeSet::new())
}
pub fn emit_functions(module: &Module, selected: &[FunctionId]) -> Result<Emission, Diagnostic> {
    let (functions, _) = select_functions(module, selected)?;
    render(module, functions, &BTreeSet::new())
}
/// Emit one selected eligible scalar/String function plus its transitive
/// eligible callees, adding `@yuz_osr_{id}_{target}` entries for every static
/// backward branch target of the selected function itself.
pub fn emit_function_with_osr(
    module: &Module,
    function: FunctionId,
) -> Result<Emission, Diagnostic> {
    let (functions, osr) = select_functions(module, &[function])?;
    render(module, functions, &osr)
}
fn select_functions(
    module: &Module,
    selected: &[FunctionId],
) -> Result<(Vec<FunctionId>, BTreeSet<FunctionId>), Diagnostic> {
    let eligible: BTreeSet<FunctionId> = eligible_functions(module)?.into_iter().collect();
    let selected: BTreeSet<FunctionId> = selected.iter().copied().collect();
    if selected
        .iter()
        .any(|id| *id as usize >= module.functions.len())
    {
        return Err(error("function ID out of bounds", Span::default()));
    }
    // A selected hot function may call eligible helpers; emit their transitive
    // callees into the same LLVM module so every direct kernel reference resolves.
    let mut functions = BTreeSet::new();
    let mut pending: Vec<FunctionId> = selected
        .iter()
        .copied()
        .filter(|id| eligible.contains(id))
        .collect();
    let osr: BTreeSet<FunctionId> = pending.iter().copied().collect();
    while let Some(id) = pending.pop() {
        if !functions.insert(id) {
            continue;
        }
        for instruction in &module.functions[id as usize].code {
            if let Op::Call { function, .. } = &instruction.op
                && eligible.contains(function)
            {
                pending.push(*function);
            }
        }
    }
    Ok((functions.into_iter().collect(), osr))
}
fn backward_targets(f: &Function) -> BTreeSet<u32> {
    let mut targets = BTreeSet::new();
    for (pc, instruction) in f.code.iter().enumerate() {
        match &instruction.op {
            Op::Jump { target } if *target as usize <= pc => {
                targets.insert(*target);
            }
            Op::Branch {
                if_true, if_false, ..
            } => {
                for target in [*if_true, *if_false] {
                    if target as usize <= pc {
                        targets.insert(target);
                    }
                }
            }
            _ => {}
        }
    }
    targets
}
fn render(
    module: &Module,
    functions: Vec<FunctionId>,
    osr_functions: &BTreeSet<FunctionId>,
) -> Result<Emission, Diagnostic> {
    let mut text = Text {
        ir: String::new(),
        span: Span::default(),
    };
    let mut intrinsics = BTreeSet::new();
    let mut globals = Vec::new();
    let mut next_string = 0u64;
    let mut osr = Vec::new();
    for &id in &functions {
        let f = &module.functions[id as usize];
        text.span = f.span;
        let move_pcs = elidable_moves(f);
        Kernel {
            f,
            text: &mut text,
            intrinsics: &mut intrinsics,
            globals: &mut globals,
            next_string: &mut next_string,
            next_value: 0,
            move_pcs: move_pcs.clone(),
        }
        .emit(id)?;
        if osr_functions.contains(&id) {
            for target in backward_targets(f) {
                text.span = f.span;
                Kernel {
                    f,
                    text: &mut text,
                    intrinsics: &mut intrinsics,
                    globals: &mut globals,
                    next_string: &mut next_string,
                    next_value: 0,
                    move_pcs: move_pcs.clone(),
                }
                .emit_osr(id, target)?;
                osr.push((id, target));
            }
        }
    }
    for global in globals {
        text.line(format_args!("{global}"))?;
    }
    for declaration in intrinsics {
        text.line(format_args!("{declaration}"))?;
    }
    Ok(Emission {
        ir: text.ir,
        functions,
        osr,
    })
}

// Conservative CFG liveness over register reads (Drop releases are ignored
// because moving already clears the source slot). Any allocation/dataflow
// budget overrun simply disables elision rather than failing emission.
fn elidable_moves(f: &Function) -> BTreeSet<usize> {
    let count = f.code.len();
    let regs = f.registers.len();
    let words = regs.div_ceil(64);
    if count == 0 || words == 0 {
        return BTreeSet::new();
    }
    let has_candidate = f.code.iter().any(|instruction| {
        let (src, dst) = match &instruction.op {
            Op::Copy { dst, src } | Op::Cast { dst, src } if dst != src => (*src, *dst),
            _ => return false,
        };
        handle_kind(&f.registers[dst as usize]).is_some()
            && f.registers[dst as usize] == f.registers[src as usize]
    });
    if !has_candidate {
        return BTreeSet::new();
    }
    let Some(matrix) = count.checked_mul(words) else {
        return BTreeSet::new();
    };
    if matrix > 1_000_000 {
        return BTreeSet::new();
    }
    let mut successors: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (pc, instruction) in f.code.iter().enumerate() {
        match &instruction.op {
            Op::Jump { target } => {
                if (*target as usize) < count {
                    successors[pc].push(*target as usize);
                }
            }
            Op::Branch {
                if_true, if_false, ..
            } => {
                for target in [*if_true, *if_false] {
                    if (target as usize) < count {
                        successors[pc].push(target as usize);
                    }
                }
            }
            Op::Return { .. } | Op::Trap { .. } => {}
            _ => {
                if pc + 1 < count {
                    successors[pc].push(pc + 1);
                }
            }
        }
    }
    let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (pc, next) in successors.iter().enumerate() {
        for &target in next {
            predecessors[target].push(pc);
        }
    }
    let mut live_in = vec![0u64; matrix];
    let mut queue: Vec<usize> = (0..count).rev().collect();
    let mut queued = vec![true; count];
    let mut out = vec![0u64; words];
    while let Some(pc) = queue.pop() {
        queued[pc] = false;
        out.fill(0);
        for &next in &successors[pc] {
            for (word, value) in out.iter_mut().zip(&live_in[next * words..(next + 1) * words]) {
                *word |= *value;
            }
        }
        let mut next_in = out.clone();
        if let Some(dst) = verify::destination(&f.code[pc].op) {
            let index = dst as usize;
            next_in[index / 64] &= !(1u64 << (index % 64));
        }
        verify::reads(&f.code[pc].op, |r| {
            let index = r as usize;
            next_in[index / 64] |= 1u64 << (index % 64);
        });
        let current = &mut live_in[pc * words..(pc + 1) * words];
        if current != next_in.as_slice() {
            current.copy_from_slice(&next_in);
            for &previous in &predecessors[pc] {
                if !queued[previous] {
                    queued[previous] = true;
                    queue.push(previous);
                }
            }
        }
    }
    let mut moves = BTreeSet::new();
    for (pc, instruction) in f.code.iter().enumerate() {
        let (src, dst) = match &instruction.op {
            Op::Copy { dst, src } | Op::Cast { dst, src } if dst != src => (*src, *dst),
            _ => continue,
        };
        let ty = &f.registers[dst as usize];
        if handle_kind(ty).is_none() || ty != &f.registers[src as usize] {
            continue;
        }
        let mut live_out = vec![0u64; words];
        for &next in &successors[pc] {
            for (word, value) in live_out
                .iter_mut()
                .zip(&live_in[next * words..(next + 1) * words])
            {
                *word |= *value;
            }
        }
        let index = src as usize;
        if live_out[index / 64] & (1u64 << (index % 64)) == 0 {
            moves.insert(pc);
        }
    }
    moves
}
struct Kernel<'a> {
    // Each kernel maps char registers to i32 code points and exposes the u64
    // slot ABI documented on eligible_functions, including terminal statuses.
    // String and List registers hold owned managed pointers; prologue/assign/
    // return/error paths maintain one strong reference per live register.
    f: &'a Function,
    text: &'a mut Text,
    intrinsics: &'a mut BTreeSet<String>,
    globals: &'a mut Vec<String>,
    next_string: &'a mut u64,
    next_value: u64,
    // Copy/Cast instructions whose managed source register is dead after the
    // copy: ownership can move instead of retain+release (count elision).
    move_pcs: BTreeSet<usize>,
}
impl Kernel<'_> {
    fn value(&mut self, operation: fmt::Arguments<'_>) -> Result<String, Diagnostic> {
        let name = format!("%v{}", self.next_value);
        self.next_value += 1;
        self.text.line(format_args!("  {name} = {operation}"))?;
        Ok(name)
    }
    fn declare(&mut self, declaration: &str) {
        self.intrinsics.insert(declaration.to_string());
    }
    fn load(&mut self, r: Register) -> Result<String, Diagnostic> {
        let t = ty(&self.f.registers[r as usize]);
        self.value(format_args!("load {t}, ptr %r{r}"))
    }
    fn raw_store(&mut self, r: Register, value: &str) -> Result<(), Diagnostic> {
        let t = ty(&self.f.registers[r as usize]);
        self.text
            .line(format_args!("  store {t} {value}, ptr %r{r}"))
    }
    fn call_release(&mut self, ty: &ValueType, ptr: &str) -> Result<(), Diagnostic> {
        let symbol = handle_kind(ty).expect("managed handle register").release();
        self.declare(&format!("declare void @{symbol}(ptr)"));
        self.text
            .line(format_args!("  call void @{symbol}(ptr {ptr})"))?;
        Ok(())
    }
    fn retain(&mut self, ty: &ValueType, ptr: &str) -> Result<String, Diagnostic> {
        let symbol = handle_kind(ty).expect("managed handle register").retain();
        self.declare(&format!("declare ptr @{symbol}(ptr)"));
        self.value(format_args!("call ptr @{symbol}(ptr {ptr})"))
    }
    fn own_entry_handle(
        &mut self,
        label: usize,
        ty: &ValueType,
        ptr: &str,
    ) -> Result<String, Diagnostic> {
        let clone_symbol = match handle_kind(ty) {
            Some(HandleKind::Array) => Some("yuz_rt_array_clone"),
            Some(HandleKind::Struct) => Some("yuz_rt_struct_clone"),
            Some(HandleKind::Enum) => Some("yuz_rt_enum_clone"),
            _ => None,
        };
        if let Some(symbol) = clone_symbol {
            // Fixed arrays and structs are by-value parameters: clone the
            // borrowed backing so callee mutation cannot alias the caller or
            // VM frame storage.
            self.declare(&format!("declare ptr @{symbol}(ptr)"));
            let owned = self.value(format_args!("call ptr @{symbol}(ptr {ptr})"))?;
            let failed = self.value(format_args!("icmp eq ptr {owned}, null"))?;
            self.text.line(format_args!(
                "  br i1 {failed}, label %entry_clone_failed{label}, label %entry_clone_ok{label}"
            ))?;
            self.text
                .line(format_args!("entry_clone_failed{label}:"))?;
            self.status(0, 12)?;
            self.text
                .line(format_args!("entry_clone_ok{label}:"))?;
            Ok(owned)
        } else {
            self.retain(ty, ptr)
        }
    }
    fn clone_struct_checked(&mut self, pc: usize, ptr: &str) -> Result<String, Diagnostic> {
        self.declare("declare ptr @yuz_rt_struct_clone(ptr)");
        let cloned = self.value(format_args!("call ptr @yuz_rt_struct_clone(ptr {ptr})"))?;
        let failed = self.value(format_args!("icmp eq ptr {cloned}, null"))?;
        self.text.line(format_args!(
            "  br i1 {failed}, label %struct_clone_failed{pc}, label %struct_clone_ok{pc}"
        ))?;
        self.text
            .line(format_args!("struct_clone_failed{pc}:"))?;
        self.status(pc, 12)?;
        self.text.line(format_args!("struct_clone_ok{pc}:"))?;
        Ok(cloned)
    }
    fn clone_enum_checked(&mut self, pc: usize, ptr: &str) -> Result<String, Diagnostic> {
        self.declare("declare ptr @yuz_rt_enum_clone(ptr)");
        let cloned = self.value(format_args!("call ptr @yuz_rt_enum_clone(ptr {ptr})"))?;
        let failed = self.value(format_args!("icmp eq ptr {cloned}, null"))?;
        self.text.line(format_args!(
            "  br i1 {failed}, label %enum_clone_failed{pc}, label %enum_clone_ok{pc}"
        ))?;
        self.text
            .line(format_args!("enum_clone_failed{pc}:"))?;
        self.status(pc, 12)?;
        self.text.line(format_args!("enum_clone_ok{pc}:"))?;
        Ok(cloned)
    }
    fn clone_array_checked(&mut self, pc: usize, ptr: &str) -> Result<String, Diagnostic> {
        self.declare("declare ptr @yuz_rt_array_clone(ptr)");
        let cloned = self.value(format_args!("call ptr @yuz_rt_array_clone(ptr {ptr})"))?;
        let failed = self.value(format_args!("icmp eq ptr {cloned}, null"))?;
        self.text.line(format_args!(
            "  br i1 {failed}, label %array_clone_failed{pc}, label %array_clone_ok{pc}"
        ))?;
        self.text
            .line(format_args!("array_clone_failed{pc}:"))?;
        self.status(pc, 12)?;
        self.text.line(format_args!("array_clone_ok{pc}:"))?;
        Ok(cloned)
    }
    fn clone_list_checked(&mut self, pc: usize, ptr: &str) -> Result<String, Diagnostic> {
        self.declare("declare ptr @yuz_rt_list_clone(ptr)");
        let cloned = self.value(format_args!("call ptr @yuz_rt_list_clone(ptr {ptr})"))?;
        let failed = self.value(format_args!("icmp eq ptr {cloned}, null"))?;
        self.text.line(format_args!(
            "  br i1 {failed}, label %list_clone_failed{pc}, label %list_clone_ok{pc}"
        ))?;
        self.text.line(format_args!("list_clone_failed{pc}:"))?;
        self.status(pc, 12)?;
        self.text.line(format_args!("list_clone_ok{pc}:"))?;
        Ok(cloned)
    }
    fn release_all_handles(&mut self, except: Option<Register>) -> Result<(), Diagnostic> {
        for (r, register) in self.f.registers.iter().enumerate() {
            if handle_kind(register).is_some() && Some(r as Register) != except {
                let register = register.clone();
                let ptr = self.value(format_args!("load ptr, ptr %r{r}"))?;
                self.call_release(&register, &ptr)?;
            }
        }
        Ok(())
    }
    fn release_register(&mut self, r: Register) -> Result<(), Diagnostic> {
        let register = self.f.registers[r as usize].clone();
        let ptr = self.value(format_args!("load ptr, ptr %r{r}"))?;
        self.call_release(&register, &ptr)
    }
    fn assign(&mut self, r: Register, value: &str) -> Result<(), Diagnostic> {
        if handle_kind(&self.f.registers[r as usize]).is_some() {
            self.release_register(r)?;
        }
        self.raw_store(r, value)
    }
    fn bytes_global(&mut self, prefix: &str, bytes: &[u8]) -> String {
        let index = *self.next_string;
        *self.next_string += 1;
        let name = format!("{prefix}_{index}");
        let (array_len, escaped) = if bytes.is_empty() {
            (1usize, "\\00".to_string())
        } else {
            let mut escaped = String::with_capacity(bytes.len() * 2);
            for &byte in bytes {
                match byte {
                    0x20..=0x7e if byte != b'"' && byte != b'\\' => escaped.push(byte as char),
                    _ => {
                        escaped.push('\\');
                        escaped.push_str(&format!("{byte:02x}"));
                    }
                }
            }
            (bytes.len(), escaped)
        };
        self.globals.push(format!(
            "@{name} = private unnamed_addr constant [{array_len} x i8] c\"{escaped}\", align 1"
        ));
        name
    }
    fn string_global(&mut self, value: &str) -> String {
        self.bytes_global("yuz_string", value.as_bytes())
    }
    fn struct_descriptor(&mut self, ty: &ValueType) -> Result<(String, usize), Diagnostic> {
        let ValueType::Struct {
            symbol,
            name,
            fields,
            ..
        } = ty
        else {
            unreachable!("native struct descriptor requires a struct type")
        };
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&symbol.to_le_bytes());
        let name_len = u32::try_from(name.len())
            .map_err(|_| error("struct descriptor name exceeds 4 GiB", Span::default()))?;
        bytes.extend_from_slice(&name_len.to_le_bytes());
        bytes.extend_from_slice(name.as_bytes());
        let field_count = u32::try_from(fields.len())
            .map_err(|_| error("struct descriptor has too many fields", Span::default()))?;
        bytes.extend_from_slice(&field_count.to_le_bytes());
        for field in fields {
            let field_name_len = u32::try_from(field.name.len())
                .map_err(|_| error("struct field name exceeds 4 GiB", Span::default()))?;
            bytes.extend_from_slice(&field_name_len.to_le_bytes());
            bytes.extend_from_slice(field.name.as_bytes());
            let kind = list_kind(&field.ty).ok_or_else(|| {
                error(
                    "struct field type is not a native scalar or string",
                    Span::default(),
                )
            })?;
            bytes.extend_from_slice(&(kind as u32).to_le_bytes());
        }
        let len = bytes.len();
        let global = self.bytes_global("yuz_struct_desc", &bytes);
        Ok((global, len))
    }
    fn enum_descriptor(&mut self, ty: &ValueType) -> Result<(String, usize), Diagnostic> {
        let ValueType::Enum {
            symbol,
            name,
            variants,
            ..
        } = ty
        else {
            unreachable!("native enum descriptor requires an enum type")
        };
        let mut bytes = Vec::new();
        bytes.extend_from_slice(&symbol.to_le_bytes());
        let name_len = u32::try_from(name.len())
            .map_err(|_| error("enum descriptor name exceeds 4 GiB", Span::default()))?;
        bytes.extend_from_slice(&name_len.to_le_bytes());
        bytes.extend_from_slice(name.as_bytes());
        let variant_count = u32::try_from(variants.len())
            .map_err(|_| error("enum descriptor has too many variants", Span::default()))?;
        bytes.extend_from_slice(&variant_count.to_le_bytes());
        for variant in variants {
            let variant_name_len = u32::try_from(variant.name.len())
                .map_err(|_| error("enum variant name exceeds 4 GiB", Span::default()))?;
            bytes.extend_from_slice(&variant_name_len.to_le_bytes());
            bytes.extend_from_slice(variant.name.as_bytes());
            let payload_count = u32::try_from(variant.payload.len())
                .map_err(|_| error("enum variant has too many payload fields", Span::default()))?;
            bytes.extend_from_slice(&payload_count.to_le_bytes());
            for payload in &variant.payload {
                let kind = list_kind(payload).ok_or_else(|| {
                    error(
                        "enum payload type is not a native scalar or string",
                        Span::default(),
                    )
                })?;
                bytes.extend_from_slice(&(kind as u32).to_le_bytes());
            }
        }
        let len = bytes.len();
        let global = self.bytes_global("yuz_enum_desc", &bytes);
        Ok((global, len))
    }
    fn string_bool_call(&mut self, symbol: &str, a: &str, b: &str) -> Result<String, Diagnostic> {
        self.declare(&format!("declare i32 @{symbol}(ptr, ptr)"));
        let result = self.value(format_args!("call i32 @{symbol}(ptr {a}, ptr {b})"))?;
        self.value(format_args!("icmp ne i32 {result}, 0"))
    }
    fn string_i64_call(&mut self, symbol: &str, a: &str, b: &str) -> Result<String, Diagnostic> {
        self.declare(&format!("declare i64 @{symbol}(ptr, ptr)"));
        self.value(format_args!("call i64 @{symbol}(ptr {a}, ptr {b})"))
    }
    fn string_owned_call(
        &mut self,
        pc: usize,
        symbol: &str,
        args: &[&str],
    ) -> Result<String, Diagnostic> {
        let parameters = vec!["ptr"; args.len()].join(", ");
        self.declare(&format!("declare ptr @{symbol}({parameters})"));
        let arguments = args
            .iter()
            .map(|arg| format!("ptr {arg}"))
            .collect::<Vec<_>>()
            .join(", ");
        let result = self.value(format_args!("call ptr @{symbol}({arguments})"))?;
        self.string_allocation_check(pc, &result)?;
        Ok(result)
    }
    fn string_new_checked(
        &mut self,
        pc: usize,
        global: &str,
        len: usize,
    ) -> Result<String, Diagnostic> {
        self.declare("declare ptr @yuz_rt_string_new(ptr, i64)");
        let result = self.value(format_args!(
            "call ptr @yuz_rt_string_new(ptr @{global}, i64 {len})"
        ))?;
        self.string_allocation_check(pc, &result)?;
        Ok(result)
    }
    fn string_allocation_check(&mut self, pc: usize, result: &str) -> Result<(), Diagnostic> {
        let failed = self.value(format_args!("icmp eq ptr {result}, null"))?;
        self.text.line(format_args!(
            "  br i1 {failed}, label %string_alloc_failed{pc}, label %string_alloc_ok{pc}"
        ))?;
        self.text
            .line(format_args!("string_alloc_failed{pc}:"))?;
        self.status(pc, 12)?;
        self.text.line(format_args!("string_alloc_ok{pc}:"))?;
        Ok(())
    }
    fn emit(&mut self, id: FunctionId) -> Result<(), Diagnostic> {
        self.define(id, None)
    }
    fn emit_osr(&mut self, id: FunctionId, target: u32) -> Result<(), Diagnostic> {
        self.define(id, Some(target))
    }
    fn define(&mut self, id: FunctionId, osr_target: Option<u32>) -> Result<(), Diagnostic> {
        match osr_target {
            None => self.text.line(format_args!(
                "define i32 @yuz_kernel_{id}(ptr noalias readonly %args, ptr noalias %out, ptr noalias %steps) {{"
            ))?,
            Some(target) => self.text.line(format_args!(
                "define i32 @yuz_osr_{id}_{target}(ptr noalias readonly %args, ptr noalias %out, ptr noalias %steps) {{"
            ))?,
        }
        self.text.line(format_args!("entry:"))?;
        for (r, register) in self.f.registers.iter().enumerate() {
            self.text
                .line(format_args!("  %r{r} = alloca {}", ty(register)))?;
            if handle_kind(register).is_some() {
                // Every managed register starts as an owned null handle so any
                // path that assigns, releases or releases-all never reads an
                // uninitialized alloca.
                self.text
                    .line(format_args!("  store ptr null, ptr %r{r}"))?;
            }
        }
        // Scratch slots are only live within one instruction, so every call
        // argument/result buffer, List literal slot array and List index output
        // reuses one entry-prologue `%scratch` array sized to the widest single
        // instruction instead of one alloca per bytecode pc.
        let mut has_call = false;
        let mut scratch_slots = 0usize;
        for instruction in &self.f.code {
            match &instruction.op {
                Op::Call { args, .. } => {
                    has_call = true;
                    scratch_slots = scratch_slots.max(args.len() + 1);
                }
                Op::List { values, .. } | Op::Array { values, .. } => {
                    scratch_slots = scratch_slots.max(values.len().max(1));
                }
                Op::Struct { values, .. } => {
                    scratch_slots = scratch_slots.max(values.len().max(1));
                }
                Op::Enum { values, .. } => {
                    scratch_slots = scratch_slots.max(values.len().max(1));
                }
                Op::Index { base, .. }
                    if list_element(&self.f.registers[*base as usize]).is_some()
                        || slice_element(&self.f.registers[*base as usize]).is_some()
                        || array_element(&self.f.registers[*base as usize]).is_some() =>
                {
                    scratch_slots = scratch_slots.max(1);
                }
                Op::Field { base, .. }
                    if native_struct(&self.f.registers[*base as usize]) =>
                {
                    scratch_slots = scratch_slots.max(1);
                }
                Op::EnumPayload { src, .. }
                    if native_enum(&self.f.registers[*src as usize]) =>
                {
                    scratch_slots = scratch_slots.max(1);
                }
                _ => {}
            }
        }
        if scratch_slots > 0 {
            self.text.line(format_args!(
                "  %scratch = alloca i64, i64 {scratch_slots}, align 8"
            ))?;
        }
        for (pc, instruction) in self.f.code.iter().enumerate() {
            match &instruction.op {
                Op::Call { args, .. } => {
                    let out_slot = args.len();
                    self.text.line(format_args!(
                        "  %call_args_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                    self.text.line(format_args!(
                        "  %call_out_{pc} = getelementptr i64, ptr %scratch, i64 {out_slot}"
                    ))?;
                }
                Op::List { .. } => {
                    self.text.line(format_args!(
                        "  %list_values_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Array { .. } => {
                    self.text.line(format_args!(
                        "  %array_values_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Struct { .. } => {
                    self.text.line(format_args!(
                        "  %struct_values_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Enum { .. } => {
                    self.text.line(format_args!(
                        "  %enum_values_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Field { base, .. }
                    if native_struct(&self.f.registers[*base as usize]) =>
                {
                    self.text.line(format_args!(
                        "  %struct_field_out_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::EnumPayload { src, .. }
                    if native_enum(&self.f.registers[*src as usize]) =>
                {
                    self.text.line(format_args!(
                        "  %enum_payload_out_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Index { base, .. }
                    if list_element(&self.f.registers[*base as usize]).is_some() =>
                {
                    self.text.line(format_args!(
                        "  %list_index_out_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Index { base, .. }
                    if slice_element(&self.f.registers[*base as usize]).is_some() =>
                {
                    self.text.line(format_args!(
                        "  %slice_index_out_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                Op::Index { base, .. }
                    if array_element(&self.f.registers[*base as usize]).is_some() =>
                {
                    self.text.line(format_args!(
                        "  %array_index_out_{pc} = getelementptr i64, ptr %scratch, i64 0"
                    ))?;
                }
                _ => {}
            }
        }
        if has_call {
            // The dispatcher and every direct call pass the same four-u64
            // runtime state through %steps; field 0 is the step counter.
            self.text.line(format_args!(
                "  %depth_base_ptr = getelementptr i64, ptr %steps, i64 1"
            ))?;
            self.text.line(format_args!(
                "  %depth_limit_ptr = getelementptr i64, ptr %steps, i64 2"
            ))?;
            self.text.line(format_args!(
                "  %depth_native_ptr = getelementptr i64, ptr %steps, i64 3"
            ))?;
        }
        if let Some(target) = osr_target {
            for (r, register) in self.f.registers.iter().enumerate() {
                let pointer = self.value(format_args!("getelementptr i64, ptr %args, i64 {r}"))?;
                let raw = self.value(format_args!("load i64, ptr {pointer}, align 8"))?;
                if handle_kind(register).is_some() {
                    let register = register.clone();
                    let borrowed = self.value(format_args!("inttoptr i64 {raw} to ptr"))?;
                    let owned = self.own_entry_handle(r, &register, &borrowed)?;
                    self.raw_store(r as Register, &owned)?;
                } else {
                    let value = self.decode(register, &raw)?;
                    self.raw_store(r as Register, &value)?;
                }
            }
            self.text.line(format_args!("  br label %bb{target}"))?;
        } else {
            for (r, parameter) in self.f.params.iter().enumerate() {
                let r = r as Register;
                if handle_kind(&parameter.ty).is_some() {
                    let pointer =
                        self.value(format_args!("getelementptr i64, ptr %args, i64 {r}"))?;
                    let raw = self.value(format_args!("load i64, ptr {pointer}, align 8"))?;
                    let borrowed = self.value(format_args!("inttoptr i64 {raw} to ptr"))?;
                    let owned = self.own_entry_handle(r as usize, &parameter.ty, &borrowed)?;
                    self.raw_store(r, &owned)?;
                } else {
                    let value = if parameter.ty == ValueType::Unit {
                        "0".into()
                    } else {
                        let pointer =
                            self.value(format_args!("getelementptr i64, ptr %args, i64 {r}"))?;
                        let raw = self.value(format_args!("load i64, ptr {pointer}, align 8"))?;
                        self.decode(&parameter.ty, &raw)?
                    };
                    self.raw_store(r, &value)?;
                }
            }
            self.text.line(format_args!("  br label %bb0"))?;
        }
        for (pc, instruction) in self.f.code.iter().enumerate() {
            self.text.span = instruction.span;
            self.text.line(format_args!("bb{pc}:"))?;
            self.text.line(format_args!(
                "  %steps_{pc} = load i64, ptr %steps, align 8"
            ))?;
            self.text
                .line(format_args!("  %full_{pc} = icmp eq i64 %steps_{pc}, -1"))?;
            // Unflagged LLVM add wraps; select keeps MAX instead of the wrapped zero.
            self.text
                .line(format_args!("  %incremented_{pc} = add i64 %steps_{pc}, 1"))?;
            self.text.line(format_args!(
                "  %counted_{pc} = select i1 %full_{pc}, i64 -1, i64 %incremented_{pc}"
            ))?;
            self.text.line(format_args!(
                "  store i64 %counted_{pc}, ptr %steps, align 8"
            ))?;
            self.instruction(pc, &instruction.op)?;
        }
        self.text.line(format_args!("}}"))?;
        self.text.line(format_args!(""))
    }
    fn status(&mut self, pc: usize, status: u8) -> Result<(), Diagnostic> {
        // Error exits are terminal: every still-owned managed register is
        // released before reporting the failing PC.
        self.release_all_handles(None)?;
        self.text
            .line(format_args!("  store i64 {pc}, ptr %out, align 8"))?;
        self.text.line(format_args!("  ret i32 {status}"))
    }
    fn fallthrough(&mut self, pc: usize) -> Result<(), Diagnostic> {
        if pc + 1 < self.f.code.len() {
            self.text.line(format_args!("  br label %bb{}", pc + 1))
        } else {
            // Verified code can only fall off in an unreachable block.
            self.text.line(format_args!("  unreachable"))
        }
    }
    fn instruction(&mut self, pc: usize, op: &Op) -> Result<(), Diagnostic> {
        match op {
            Op::Drop { src } => {
                if handle_kind(&self.f.registers[*src as usize]).is_some() {
                    let register = self.f.registers[*src as usize].clone();
                    let ptr = self.load(*src)?;
                    self.call_release(&register, &ptr)?;
                    self.raw_store(*src, "null")?;
                } else {
                    let zero = if matches!(self.f.registers[*src as usize], ValueType::Float { .. })
                    {
                        "0.000000e+00"
                    } else {
                        "0"
                    };
                    self.raw_store(*src, zero)?;
                }
            }
            Op::Constant { dst, value } => {
                if let (Constant::String(text), ValueType::String) =
                    (value, &self.f.registers[*dst as usize])
                {
                    let global = self.string_global(text);
                    let created = self.string_new_checked(pc, &global, text.len())?;
                    self.assign(*dst, &created)?;
                    return self.fallthrough(pc);
                }
                let value = match (value, &self.f.registers[*dst as usize]) {
                    (Constant::Unit, _) => "0".into(),
                    (Constant::Bool(v), _) => v.to_string(),
                    (Constant::Char(v), ValueType::Char) => (*v as u32).to_string(),
                    (Constant::Int(v), ValueType::Int { bits, .. }) => {
                        let mask = if *bits == 64 {
                            u64::MAX
                        } else {
                            (1u64 << bits) - 1
                        };
                        (v & mask).to_string()
                    }
                    (Constant::Float(v), ValueType::Float { bits: 32 }) => self.value(
                        format_args!("bitcast i32 {} to float", (*v as f32).to_bits()),
                    )?,
                    (Constant::Float(v), ValueType::Float { bits: 64 }) => {
                        self.value(format_args!("bitcast i64 {} to double", v.to_bits()))?
                    }
                    _ => unreachable!("verified scalar/string constant"),
                };
                self.assign(*dst, &value)?;
            }
            Op::Copy { dst, src } => {
                if dst == src {
                    return self.fallthrough(pc);
                }
                let source = self.f.registers[*src as usize].clone();
                let value = self.load(*src)?;
                if handle_kind(&source).is_some() && self.move_pcs.contains(&pc) {
                    // Source is dead after this copy: transfer ownership and
                    // clear the source slot instead of retain + release.
                    self.assign(*dst, &value)?;
                    self.raw_store(*src, "null")?;
                } else if handle_kind(&source) == Some(HandleKind::Array) {
                    let cloned = self.clone_array_checked(pc, &value)?;
                    self.assign(*dst, &cloned)?;
                } else if handle_kind(&source) == Some(HandleKind::Struct) {
                    let cloned = self.clone_struct_checked(pc, &value)?;
                    self.assign(*dst, &cloned)?;
                } else if handle_kind(&source) == Some(HandleKind::Enum) {
                    let cloned = self.clone_enum_checked(pc, &value)?;
                    self.assign(*dst, &cloned)?;
                } else {
                    let value = if handle_kind(&source).is_some() {
                        self.retain(&source, &value)?
                    } else {
                        value
                    };
                    self.assign(*dst, &value)?;
                }
            }
            Op::Unary { dst, op, src } => {
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let t = ty(&source);
                let value = match (op, source) {
                    (UnaryOp::Neg, ValueType::Float { .. }) => {
                        self.value(format_args!("fneg {t} {value}"))?
                    }
                    (UnaryOp::Neg, _) => self.value(format_args!("sub {t} 0, {value}"))?,
                    (UnaryOp::Not, _) => self.value(format_args!("xor {t} {value}, -1"))?,
                };
                self.assign(*dst, &value)?;
            }
            Op::Binary {
                dst,
                op,
                left,
                right,
            } => {
                let a = self.load(*left)?;
                let b = self.load(*right)?;
                let source = self.f.registers[*left as usize].clone();
                let value = self.binary(pc, *op, &source, &a, &b)?;
                self.assign(*dst, &value)?;
            }
            Op::Cast { dst, src } => {
                if dst == src {
                    return self.fallthrough(pc);
                }
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let target = self.f.registers[*dst as usize].clone();
                if handle_kind(&target).is_some()
                    && source == target
                    && self.move_pcs.contains(&pc)
                {
                    self.assign(*dst, &value)?;
                    self.raw_store(*src, "null")?;
                } else {
                    let value = self.cast(pc, &source, &target, &value)?;
                    self.assign(*dst, &value)?;
                }
            }
            Op::List { dst, values } => {
                let target = self.f.registers[*dst as usize].clone();
                let element = list_element(&target)
                    .expect("eligible List destination has a supported element type")
                    .clone();
                let kind = list_kind(&element).expect("supported List element kind");
                for (slot, r) in values.iter().enumerate() {
                    let source = self.f.registers[*r as usize].clone();
                    let value = self.load(*r)?;
                    let raw = self.encode(&source, &value)?;
                    let pointer = self.value(format_args!(
                        "getelementptr i64, ptr %list_values_{pc}, i64 {slot}"
                    ))?;
                    self.text
                        .line(format_args!("  store i64 {raw}, ptr {pointer}, align 8"))?;
                }
                let len = values.len();
                self.declare("declare ptr @yuz_rt_list_new(ptr, i64, i32)");
                let created = self.value(format_args!(
                    "call ptr @yuz_rt_list_new(ptr %list_values_{pc}, i64 {len}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp eq ptr {created}, null"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %list_new_failed{pc}, label %list_new_ok{pc}"
                ))?;
                self.text.line(format_args!("list_new_failed{pc}:"))?;
                self.status(pc, 9)?;
                self.text.line(format_args!("list_new_ok{pc}:"))?;
                // The helper returns a new owned Rc handle.
                self.assign(*dst, &created)?;
            }
            Op::Array { dst, values } => {
                let target = self.f.registers[*dst as usize].clone();
                let element = array_element(&target)
                    .expect("eligible Array destination has a supported element type")
                    .clone();
                let kind = list_kind(&element).expect("supported Array element kind");
                for (slot, r) in values.iter().enumerate() {
                    let source = self.f.registers[*r as usize].clone();
                    let value = self.load(*r)?;
                    let raw = self.encode(&source, &value)?;
                    let pointer = self.value(format_args!(
                        "getelementptr i64, ptr %array_values_{pc}, i64 {slot}"
                    ))?;
                    self.text
                        .line(format_args!("  store i64 {raw}, ptr {pointer}, align 8"))?;
                }
                let len = values.len();
                self.declare("declare ptr @yuz_rt_array_new(ptr, i64, i32)");
                let created = self.value(format_args!(
                    "call ptr @yuz_rt_array_new(ptr %array_values_{pc}, i64 {len}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp eq ptr {created}, null"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %array_new_failed{pc}, label %array_new_ok{pc}"
                ))?;
                self.text.line(format_args!("array_new_failed{pc}:"))?;
                self.status(pc, 12)?;
                self.text.line(format_args!("array_new_ok{pc}:"))?;
                self.assign(*dst, &created)?;
            }
            Op::Struct { dst, values } => {
                let target = self.f.registers[*dst as usize].clone();
                let ValueType::Struct { fields, .. } = &target else {
                    unreachable!("eligible Struct destination is a struct")
                };
                let fields = fields.clone();
                for (slot, r) in values.iter().enumerate() {
                    let field_ty = fields[slot].ty.clone();
                    let value = self.load(*r)?;
                    let raw = self.encode(&field_ty, &value)?;
                    let pointer = self.value(format_args!(
                        "getelementptr i64, ptr %struct_values_{pc}, i64 {slot}"
                    ))?;
                    self.text
                        .line(format_args!("  store i64 {raw}, ptr {pointer}, align 8"))?;
                }
                let (descriptor, descriptor_len) = self.struct_descriptor(&target)?;
                let field_count = values.len();
                self.declare(
                    "declare ptr @yuz_rt_struct_new(ptr, i64, ptr, i64)",
                );
                let created = self.value(format_args!(
                    "call ptr @yuz_rt_struct_new(ptr @{descriptor}, i64 {descriptor_len}, ptr %struct_values_{pc}, i64 {field_count})"
                ))?;
                let failed = self.value(format_args!("icmp eq ptr {created}, null"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %struct_new_failed{pc}, label %struct_new_ok{pc}"
                ))?;
                self.text.line(format_args!("struct_new_failed{pc}:"))?;
                self.status(pc, 12)?;
                self.text.line(format_args!("struct_new_ok{pc}:"))?;
                self.assign(*dst, &created)?;
            }
            Op::Enum { dst, tag, values } => {
                let target = self.f.registers[*dst as usize].clone();
                let ValueType::Enum { variants, .. } = &target else {
                    unreachable!("eligible Enum destination is an enum")
                };
                let payload_types = variants
                    .get(*tag as usize)
                    .expect("verified enum tag")
                    .payload
                    .clone();
                for (slot, r) in values.iter().enumerate() {
                    let payload_ty = payload_types[slot].clone();
                    let value = self.load(*r)?;
                    let raw = self.encode(&payload_ty, &value)?;
                    let pointer = self.value(format_args!(
                        "getelementptr i64, ptr %enum_values_{pc}, i64 {slot}"
                    ))?;
                    self.text
                        .line(format_args!("  store i64 {raw}, ptr {pointer}, align 8"))?;
                }
                let (descriptor, descriptor_len) = self.enum_descriptor(&target)?;
                let payload_count = values.len();
                self.declare(
                    "declare ptr @yuz_rt_enum_new(ptr, i64, i64, ptr, i64)",
                );
                let created = self.value(format_args!(
                    "call ptr @yuz_rt_enum_new(ptr @{descriptor}, i64 {descriptor_len}, i64 {tag}, ptr %enum_values_{pc}, i64 {payload_count})"
                ))?;
                let failed = self.value(format_args!("icmp eq ptr {created}, null"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %enum_new_failed{pc}, label %enum_new_ok{pc}"
                ))?;
                self.text.line(format_args!("enum_new_failed{pc}:"))?;
                self.status(pc, 12)?;
                self.text.line(format_args!("enum_new_ok{pc}:"))?;
                self.assign(*dst, &created)?;
            }
            Op::EnumTag { dst, src } => {
                let source_ty = self.f.registers[*src as usize].clone();
                debug_assert!(native_enum(&source_ty));
                let source = self.load(*src)?;
                self.declare("declare i64 @yuz_rt_enum_tag(ptr)");
                let tag = self.value(format_args!("call i64 @yuz_rt_enum_tag(ptr {source})"))?;
                self.assign(*dst, &tag)?;
            }
            Op::EnumPayload {
                dst,
                src,
                tag,
                index,
            } => {
                let field_ty = self.f.registers[*dst as usize].clone();
                let kind = list_kind(&field_ty).expect("supported enum payload kind");
                let source = self.load(*src)?;
                self.declare(
                    "declare i32 @yuz_rt_enum_payload(ptr, i64, i64, ptr, i32)",
                );
                let status = self.value(format_args!(
                    "call i32 @yuz_rt_enum_payload(ptr {source}, i64 {tag}, i64 {index}, ptr %enum_payload_out_{pc}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %enum_payload_failed{pc}, label %enum_payload_ok{pc}"
                ))?;
                self.text
                    .line(format_args!("enum_payload_failed{pc}:"))?;
                self.status(pc, 7)?;
                self.text.line(format_args!("enum_payload_ok{pc}:"))?;
                let raw = self.value(format_args!(
                    "load i64, ptr %enum_payload_out_{pc}, align 8"
                ))?;
                let value = self.decode(&field_ty, &raw)?;
                self.assign(*dst, &value)?;
            }
            Op::Field { dst, base, field } => {
                let base_ty = self.f.registers[*base as usize].clone();
                let ValueType::Struct { fields, .. } = &base_ty else {
                    unreachable!("eligible Field base is a struct")
                };
                let field_ty = fields[*field as usize].ty.clone();
                let kind = list_kind(&field_ty).expect("supported struct field kind");
                let base_ptr = self.load(*base)?;
                self.declare("declare i32 @yuz_rt_struct_get(ptr, i64, ptr, i32)");
                let status = self.value(format_args!(
                    "call i32 @yuz_rt_struct_get(ptr {base_ptr}, i64 {field}, ptr %struct_field_out_{pc}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %struct_field_failed{pc}, label %struct_field_ok{pc}"
                ))?;
                self.text.line(format_args!("struct_field_failed{pc}:"))?;
                self.status(pc, 7)?;
                self.text.line(format_args!("struct_field_ok{pc}:"))?;
                let raw =
                    self.value(format_args!("load i64, ptr %struct_field_out_{pc}, align 8"))?;
                let value = self.decode(&field_ty, &raw)?;
                self.assign(*dst, &value)?;
            }
            Op::StoreField { base, field, value } => {
                let base_ty = self.f.registers[*base as usize].clone();
                let ValueType::Struct { fields, .. } = &base_ty else {
                    unreachable!("eligible StoreField base is a struct")
                };
                let field_ty = fields[*field as usize].ty.clone();
                let kind = list_kind(&field_ty).expect("supported struct field kind");
                let base_ptr = self.load(*base)?;
                let value_ty = self.f.registers[*value as usize].clone();
                let source_value = self.load(*value)?;
                let encoded = self.encode(&value_ty, &source_value)?;
                self.declare("declare i32 @yuz_rt_struct_set(ptr, i64, i64, i32)");
                let status = self.value(format_args!(
                    "call i32 @yuz_rt_struct_set(ptr {base_ptr}, i64 {field}, i64 {encoded}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %struct_store_failed{pc}, label %struct_store_ok{pc}"
                ))?;
                self.text.line(format_args!("struct_store_failed{pc}:"))?;
                self.status(pc, 7)?;
                self.text.line(format_args!("struct_store_ok{pc}:"))?;
            }
            Op::Clone { dst, src } => {
                let source_ty = self.f.registers[*src as usize].clone();
                debug_assert_eq!(self.f.registers[*dst as usize], source_ty);
                let source = self.load(*src)?;
                let cloned = if native_array(&source_ty) {
                    self.clone_array_checked(pc, &source)?
                } else if native_struct(&source_ty) {
                    self.clone_struct_checked(pc, &source)?
                } else if native_enum(&source_ty) {
                    self.clone_enum_checked(pc, &source)?
                } else {
                    debug_assert!(native_list(&source_ty));
                    self.clone_list_checked(pc, &source)?
                };
                self.assign(*dst, &cloned)?;
            }
            Op::Index { dst, base, index } => {
                let base_ty = self.f.registers[*base as usize].clone();
                if base_ty == ValueType::String {
                    debug_assert_eq!(self.f.registers[*dst as usize], ValueType::Char);
                    debug_assert!(matches!(
                        self.f.registers[*index as usize],
                        ValueType::Int { .. }
                    ));
                    let base_ptr = self.load(*base)?;
                    let index_value = self.load(*index)?;
                    let index_ty = self.f.registers[*index as usize].clone();
                    // Widen the index to i64 like a scalar cast: signed narrow
                    // types sign-extend, unsigned types zero-extend, and 64-bit
                    // bit patterns pass through. The helper rejects negative
                    // signed values and any out-of-range index with a -1 sentinel.
                    let index_value = self.cast(pc, &index_ty, &ValueType::int(), &index_value)?;
                    self.declare("declare i64 @yuz_rt_string_char_at(ptr, i64)");
                    let char_value = self.value(format_args!(
                        "call i64 @yuz_rt_string_char_at(ptr {base_ptr}, i64 {index_value})"
                    ))?;
                    let failed = self.value(format_args!("icmp slt i64 {char_value}, 0"))?;
                    self.text.line(format_args!(
                        "  br i1 {failed}, label %string_index_failed{pc}, label %string_index_ok{pc}"
                    ))?;
                    self.text.line(format_args!("string_index_failed{pc}:"))?;
                    self.status(pc, 7)?;
                    self.text.line(format_args!("string_index_ok{pc}:"))?;
                    let value = self.value(format_args!("trunc i64 {char_value} to i32"))?;
                    self.assign(*dst, &value)?;
                } else if let Some(element) = list_element(&base_ty).cloned() {
                    debug_assert_eq!(self.f.registers[*dst as usize], element);
                    debug_assert!(matches!(
                        self.f.registers[*index as usize],
                        ValueType::Int { .. }
                    ));
                    let base_ptr = self.load(*base)?;
                    let index_value = self.load(*index)?;
                    let index_ty = self.f.registers[*index as usize].clone();
                    let index_value = self.cast(pc, &index_ty, &ValueType::int(), &index_value)?;
                    let kind = list_kind(&element).expect("supported List element kind");
                    self.declare("declare i32 @yuz_rt_list_get(ptr, i64, ptr, i32)");
                    let status = self.value(format_args!(
                        "call i32 @yuz_rt_list_get(ptr {base_ptr}, i64 {index_value}, ptr %list_index_out_{pc}, i32 {kind})"
                    ))?;
                    let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                    self.text.line(format_args!(
                        "  br i1 {failed}, label %list_index_failed{pc}, label %list_index_ok{pc}"
                    ))?;
                    self.text.line(format_args!("list_index_failed{pc}:"))?;
                    self.status(pc, 7)?;
                    self.text.line(format_args!("list_index_ok{pc}:"))?;
                    let raw =
                        self.value(format_args!("load i64, ptr %list_index_out_{pc}, align 8"))?;
                    let value = self.decode(&element, &raw)?;
                    self.assign(*dst, &value)?;
                } else if let Some(element) = slice_element(&base_ty).cloned() {
                    debug_assert_eq!(self.f.registers[*dst as usize], element);
                    debug_assert!(matches!(
                        self.f.registers[*index as usize],
                        ValueType::Int { .. }
                    ));
                    let base_ptr = self.load(*base)?;
                    let index_value = self.load(*index)?;
                    let index_ty = self.f.registers[*index as usize].clone();
                    let index_value = self.cast(pc, &index_ty, &ValueType::int(), &index_value)?;
                    let kind = list_kind(&element).expect("supported view element kind");
                    self.declare("declare i32 @yuz_rt_slice_get(ptr, i64, ptr, i32)");
                    let status = self.value(format_args!(
                        "call i32 @yuz_rt_slice_get(ptr {base_ptr}, i64 {index_value}, ptr %slice_index_out_{pc}, i32 {kind})"
                    ))?;
                    let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                    self.text.line(format_args!(
                        "  br i1 {failed}, label %slice_index_failed{pc}, label %slice_index_ok{pc}"
                    ))?;
                    self.text.line(format_args!("slice_index_failed{pc}:"))?;
                    self.status(pc, 7)?;
                    self.text.line(format_args!("slice_index_ok{pc}:"))?;
                    let raw =
                        self.value(format_args!("load i64, ptr %slice_index_out_{pc}, align 8"))?;
                    let value = self.decode(&element, &raw)?;
                    self.assign(*dst, &value)?;
                } else if let Some(element) = array_element(&base_ty).cloned() {
                    debug_assert_eq!(self.f.registers[*dst as usize], element);
                    debug_assert!(matches!(
                        self.f.registers[*index as usize],
                        ValueType::Int { .. }
                    ));
                    let base_ptr = self.load(*base)?;
                    let index_value = self.load(*index)?;
                    let index_ty = self.f.registers[*index as usize].clone();
                    let index_value = self.cast(pc, &index_ty, &ValueType::int(), &index_value)?;
                    let kind = list_kind(&element).expect("supported Array element kind");
                    self.declare("declare i32 @yuz_rt_array_get(ptr, i64, ptr, i32)");
                    let status = self.value(format_args!(
                        "call i32 @yuz_rt_array_get(ptr {base_ptr}, i64 {index_value}, ptr %array_index_out_{pc}, i32 {kind})"
                    ))?;
                    let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                    self.text.line(format_args!(
                        "  br i1 {failed}, label %array_index_failed{pc}, label %array_index_ok{pc}"
                    ))?;
                    self.text.line(format_args!("array_index_failed{pc}:"))?;
                    self.status(pc, 7)?;
                    self.text.line(format_args!("array_index_ok{pc}:"))?;
                    let raw =
                        self.value(format_args!("load i64, ptr %array_index_out_{pc}, align 8"))?;
                    let value = self.decode(&element, &raw)?;
                    self.assign(*dst, &value)?;
                } else {
                    unreachable!("eligible index base is String, List, View or Array")
                }
            }
            Op::StoreIndex { base, index, value } => {
                let base_ty = self.f.registers[*base as usize].clone();
                let (element, symbol, prefix) = if let Some(element) = list_element(&base_ty) {
                    (element.clone(), "yuz_rt_list_set", "list")
                } else if let Some(element) = slice_element(&base_ty) {
                    (element.clone(), "yuz_rt_slice_set", "slice")
                } else if let Some(element) = array_element(&base_ty) {
                    (element.clone(), "yuz_rt_array_set", "array")
                } else {
                    unreachable!("eligible store base is List, View or Array")
                };
                let kind = list_kind(&element).expect("supported collection element kind");
                debug_assert_eq!(self.f.registers[*value as usize], element);
                let base_ptr = self.load(*base)?;
                let index_value = self.load(*index)?;
                let index_ty = self.f.registers[*index as usize].clone();
                let index_value = self.cast(pc, &index_ty, &ValueType::int(), &index_value)?;
                let value_ty = self.f.registers[*value as usize].clone();
                let source_value = self.load(*value)?;
                let encoded = self.encode(&value_ty, &source_value)?;
                self.declare(&format!("declare i32 @{symbol}(ptr, i64, i64, i32)"));
                let status = self.value(format_args!(
                    "call i32 @{symbol}(ptr {base_ptr}, i64 {index_value}, i64 {encoded}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %{prefix}_store_failed{pc}, label %{prefix}_store_ok{pc}"
                ))?;
                self.text
                    .line(format_args!("{prefix}_store_failed{pc}:"))?;
                self.status(pc, 7)?;
                self.text
                    .line(format_args!("{prefix}_store_ok{pc}:"))?;
            }
            Op::Push { dst, base, value } => {
                let base_ty = self.f.registers[*base as usize].clone();
                let element = list_element(&base_ty)
                    .expect("eligible push base is List")
                    .clone();
                let kind = list_kind(&element).expect("supported List element kind");
                debug_assert_eq!(self.f.registers[*dst as usize], ValueType::Unit);
                debug_assert_eq!(self.f.registers[*value as usize], element);
                let base_ptr = self.load(*base)?;
                let value_ty = self.f.registers[*value as usize].clone();
                let source_value = self.load(*value)?;
                let encoded = self.encode(&value_ty, &source_value)?;
                self.declare("declare i32 @yuz_rt_list_push(ptr, i64, i32)");
                let status = self.value(format_args!(
                    "call i32 @yuz_rt_list_push(ptr {base_ptr}, i64 {encoded}, i32 {kind})"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %list_push_failed{pc}, label %list_push_ok{pc}"
                ))?;
                self.text.line(format_args!("list_push_failed{pc}:"))?;
                self.status(pc, 9)?;
                self.text.line(format_args!("list_push_ok{pc}:"))?;
                self.assign(*dst, "0")?;
            }
            Op::Len { dst, base } => {
                let base_ty = self.f.registers[*base as usize].clone();
                if base_ty == ValueType::String {
                    let base_ptr = self.load(*base)?;
                    self.declare("declare i64 @yuz_rt_string_char_len(ptr)");
                    let len = self.value(format_args!(
                        "call i64 @yuz_rt_string_char_len(ptr {base_ptr})"
                    ))?;
                    self.assign(*dst, &len)?;
                } else if list_element(&base_ty).is_some() {
                    let base_ptr = self.load(*base)?;
                    self.declare("declare i64 @yuz_rt_list_len(ptr)");
                    let len =
                        self.value(format_args!("call i64 @yuz_rt_list_len(ptr {base_ptr})"))?;
                    self.assign(*dst, &len)?;
                } else if slice_element(&base_ty).is_some() {
                    let base_ptr = self.load(*base)?;
                    self.declare("declare i64 @yuz_rt_slice_len(ptr)");
                    let len =
                        self.value(format_args!("call i64 @yuz_rt_slice_len(ptr {base_ptr})"))?;
                    self.assign(*dst, &len)?;
                } else if array_element(&base_ty).is_some() {
                    let base_ptr = self.load(*base)?;
                    self.declare("declare i64 @yuz_rt_array_len(ptr)");
                    let len =
                        self.value(format_args!("call i64 @yuz_rt_array_len(ptr {base_ptr})"))?;
                    self.assign(*dst, &len)?;
                } else {
                    unreachable!("eligible len base is String, List, View or Array")
                }
            }
            Op::Slice {
                dst,
                base,
                start,
                end,
                inclusive,
            } => {
                let base_ty = self.f.registers[*base as usize].clone();
                let (symbol, prefix) = if base_ty == ValueType::String {
                    debug_assert_eq!(self.f.registers[*dst as usize], ValueType::String);
                    ("yuz_rt_string_slice", "string_slice")
                } else if list_element(&base_ty).is_some() {
                    debug_assert!(slice_element(&self.f.registers[*dst as usize]).is_some());
                    ("yuz_rt_slice_from_list", "slice_bounds")
                } else if slice_element(&base_ty).is_some() {
                    debug_assert!(slice_element(&self.f.registers[*dst as usize]).is_some());
                    ("yuz_rt_slice_from_slice", "slice_bounds")
                } else if array_element(&base_ty).is_some() {
                    debug_assert!(slice_element(&self.f.registers[*dst as usize]).is_some());
                    ("yuz_rt_slice_from_array", "slice_bounds")
                } else {
                    unreachable!("eligible slice base is String, List, View or Array")
                };
                let base_ptr = self.load(*base)?;
                let start_value = match start {
                    Some(r) => {
                        debug_assert!(matches!(
                            self.f.registers[*r as usize],
                            ValueType::Int { .. }
                        ));
                        let value = self.load(*r)?;
                        let source = self.f.registers[*r as usize].clone();
                        self.cast(pc, &source, &ValueType::int(), &value)?
                    }
                    None => "0".into(),
                };
                let end_value = match end {
                    Some(r) => {
                        debug_assert!(matches!(
                            self.f.registers[*r as usize],
                            ValueType::Int { .. }
                        ));
                        let value = self.load(*r)?;
                        let source = self.f.registers[*r as usize].clone();
                        self.cast(pc, &source, &ValueType::int(), &value)?
                    }
                    None => "0".into(),
                };
                // Bit 0: start present, bit 1: end present, bit 2: inclusive.
                let flags = (start.is_some() as i32)
                    | ((end.is_some() as i32) << 1)
                    | ((*inclusive as i32) << 2);
                self.declare(&format!("declare ptr @{symbol}(ptr, i64, i64, i32)"));
                let sliced = self.value(format_args!(
                    "call ptr @{symbol}(ptr {base_ptr}, i64 {start_value}, i64 {end_value}, i32 {flags})"
                ))?;
                let failed = self.value(format_args!("icmp eq ptr {sliced}, null"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %{prefix}_failed{pc}, label %{prefix}_ok{pc}"
                ))?;
                self.text
                    .line(format_args!("{prefix}_failed{pc}:"))?;
                self.status(pc, 8)?;
                self.text.line(format_args!("{prefix}_ok{pc}:"))?;
                // The helper returns a new owned Rc; assign releases any
                // previous value in dst, including when dst aliases base.
                self.assign(*dst, &sliced)?;
            }
            Op::Jump { target } => return self.text.line(format_args!("  br label %bb{target}")),
            Op::Branch {
                condition,
                if_true,
                if_false,
            } => {
                let value = self.load(*condition)?;
                return self.text.line(format_args!(
                    "  br i1 {value}, label %bb{if_true}, label %bb{if_false}"
                ));
            }
            Op::Call {
                dst,
                function,
                args,
            } => {
                let base_depth =
                    self.value(format_args!("load i64, ptr %depth_base_ptr, align 8"))?;
                let configured_limit =
                    self.value(format_args!("load i64, ptr %depth_limit_ptr, align 8"))?;
                let native_depth =
                    self.value(format_args!("load i64, ptr %depth_native_ptr, align 8"))?;
                let next_native = self.value(format_args!("add i64 {native_depth}, 1"))?;
                let has_limit = self.value(format_args!("icmp ne i64 {configured_limit}, 0"))?;
                let total_depth =
                    self.value(format_args!("add i64 {base_depth}, {next_native}"))?;
                let over_configured = self.value(format_args!(
                    "icmp ugt i64 {total_depth}, {configured_limit}"
                ))?;
                let configured_exceeded =
                    self.value(format_args!("and i1 {has_limit}, {over_configured}"))?;
                self.text.line(format_args!(
                    "  br i1 {configured_exceeded}, label %call_depth_limit{pc}, label %call_depth_native_check{pc}"
                ))?;
                self.text.line(format_args!("call_depth_limit{pc}:"))?;
                self.status(pc, 10)?;
                self.text
                    .line(format_args!("call_depth_native_check{pc}:"))?;
                let over_native = self.value(format_args!(
                    "icmp ugt i64 {next_native}, {NATIVE_CALL_DEPTH_LIMIT}"
                ))?;
                self.text.line(format_args!(
                    "  br i1 {over_native}, label %call_depth_native{pc}, label %call_ready{pc}"
                ))?;
                self.text.line(format_args!("call_depth_native{pc}:"))?;
                self.status(pc, 11)?;
                self.text.line(format_args!("call_ready{pc}:"))?;
                self.text.line(format_args!(
                    "  store i64 {next_native}, ptr %depth_native_ptr, align 8"
                ))?;
                for (index, r) in args.iter().enumerate() {
                    let source = self.f.registers[*r as usize].clone();
                    let value = self.load(*r)?;
                    let raw = self.encode(&source, &value)?;
                    let pointer = self.value(format_args!(
                        "getelementptr i64, ptr %call_args_{pc}, i64 {index}"
                    ))?;
                    self.text
                        .line(format_args!("  store i64 {raw}, ptr {pointer}, align 8"))?;
                }
                let status = self.value(format_args!(
                    "call i32 @yuz_kernel_{function}(ptr %call_args_{pc}, ptr %call_out_{pc}, ptr %steps)"
                ))?;
                let failed = self.value(format_args!("icmp ne i32 {status}, 0"))?;
                self.text.line(format_args!(
                    "  br i1 {failed}, label %call_failed{pc}, label %call_ok{pc}"
                ))?;
                self.text.line(format_args!("call_failed{pc}:"))?;
                // The callee released its own registers before returning a
                // nonzero status; release all still-owned caller registers too.
                self.release_all_handles(None)?;
                // Propagate any callee terminal status unchanged; the caller's
                // call PC determines the diagnostic span at this boundary.
                self.text
                    .line(format_args!("  store i64 {pc}, ptr %out, align 8"))?;
                self.text.line(format_args!("  ret i32 {status}"))?;
                self.text.line(format_args!("call_ok{pc}:"))?;
                // Restore the caller's native depth before continuing its body.
                self.text.line(format_args!(
                    "  store i64 {native_depth}, ptr %depth_native_ptr, align 8"
                ))?;
                let raw = self.value(format_args!("load i64, ptr %call_out_{pc}, align 8"))?;
                let target = self.f.registers[*dst as usize].clone();
                let value = self.decode(&target, &raw)?;
                self.assign(*dst, &value)?;
            }
            Op::Return { src } => {
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let raw = self.encode(&source, &value)?;
                self.text
                    .line(format_args!("  store i64 {raw}, ptr %out, align 8"))?;
                let moved = if handle_kind(&source).is_some() {
                    // Move ownership out: clear the source slot without
                    // releasing it, then release every other managed register.
                    self.raw_store(*src, "null")?;
                    Some(*src)
                } else {
                    None
                };
                self.release_all_handles(moved)?;
                return self.text.line(format_args!("  ret i32 0"));
            }
            Op::Trap { .. } => return self.status(pc, 6),
            Op::Builtin { dst, builtin, args } => {
                if *builtin == Builtin::Assert {
                    debug_assert_eq!(self.f.registers[*dst as usize], ValueType::Unit);
                    let value = self.load(args[0])?;
                    self.text.line(format_args!(
                        "  br i1 {value}, label %assert_ok{pc}, label %assert_failed{pc}"
                    ))?;
                    self.text.line(format_args!("assert_failed{pc}:"))?;
                    self.status(pc, 4)?;
                    self.text.line(format_args!("assert_ok{pc}:"))?;
                    self.assign(*dst, "0")?;
                    return self.fallthrough(pc);
                }
                if *builtin == Builtin::AssertEq {
                    debug_assert_eq!(self.f.registers[*dst as usize], ValueType::Unit);
                    let source = self.f.registers[args[0] as usize].clone();
                    debug_assert_eq!(source, self.f.registers[args[1] as usize]);
                    let a = self.load(args[0])?;
                    let b = self.load(args[1])?;
                    let equal = match &source {
                        ValueType::Unit => "true".into(),
                        ValueType::Bool | ValueType::Char | ValueType::Int { .. } => {
                            let t = ty(&source);
                            self.value(format_args!("icmp eq {t} {a}, {b}"))?
                        }
                        ValueType::Float { .. } => {
                            let t = ty(&source);
                            self.value(format_args!("fcmp oeq {t} {a}, {b}"))?
                        }
                        ValueType::String => self.string_bool_call("yuz_rt_string_eq", &a, &b)?,
                        _ => unreachable!("verified scalar/string assert_eq operands"),
                    };
                    self.text.line(format_args!(
                        "  br i1 {equal}, label %assert_eq_ok{pc}, label %assert_eq_failed{pc}"
                    ))?;
                    self.text.line(format_args!("assert_eq_failed{pc}:"))?;
                    self.status(pc, 5)?;
                    self.text.line(format_args!("assert_eq_ok{pc}:"))?;
                    self.assign(*dst, "0")?;
                    return self.fallthrough(pc);
                }
                let source = self.f.registers[args[0] as usize].clone();
                let value = match builtin {
                    Builtin::Contains | Builtin::StartsWith | Builtin::EndsWith => {
                        let a = self.load(args[0])?;
                        let b = self.load(args[1])?;
                        let symbol = match builtin {
                            Builtin::Contains => "yuz_rt_string_contains",
                            Builtin::StartsWith => "yuz_rt_string_starts_with",
                            Builtin::EndsWith => "yuz_rt_string_ends_with",
                            _ => unreachable!(),
                        };
                        self.string_bool_call(symbol, &a, &b)?
                    }
                    Builtin::IndexOf | Builtin::LastIndexOf => {
                        let a = self.load(args[0])?;
                        let b = self.load(args[1])?;
                        let symbol = if *builtin == Builtin::IndexOf {
                            "yuz_rt_string_index_of"
                        } else {
                            "yuz_rt_string_last_index_of"
                        };
                        self.string_i64_call(symbol, &a, &b)?
                    }
                    Builtin::Trim
                    | Builtin::TrimStart
                    | Builtin::TrimEnd
                    | Builtin::ToLower
                    | Builtin::ToUpper => {
                        let a = self.load(args[0])?;
                        let symbol = match builtin {
                            Builtin::Trim => "yuz_rt_string_trim",
                            Builtin::TrimStart => "yuz_rt_string_trim_start",
                            Builtin::TrimEnd => "yuz_rt_string_trim_end",
                            Builtin::ToLower => "yuz_rt_string_to_lower",
                            Builtin::ToUpper => "yuz_rt_string_to_upper",
                            _ => unreachable!(),
                        };
                        self.string_owned_call(pc, symbol, &[a.as_str()])?
                    }
                    Builtin::Replace => {
                        let a = self.load(args[0])?;
                        let from = self.load(args[1])?;
                        let to = self.load(args[2])?;
                        self.string_owned_call(
                            pc,
                            "yuz_rt_string_replace",
                            &[a.as_str(), from.as_str(), to.as_str()],
                        )?
                    }
                    Builtin::Split => {
                        let source = self.load(args[0])?;
                        let separator = self.load(args[1])?;
                        self.declare("declare ptr @yuz_rt_string_split(ptr, ptr)");
                        let split = self.value(format_args!(
                            "call ptr @yuz_rt_string_split(ptr {source}, ptr {separator})"
                        ))?;
                        self.string_allocation_check(pc, &split)?;
                        split
                    }
                    Builtin::Chars => {
                        let source = self.load(args[0])?;
                        self.declare("declare ptr @yuz_rt_string_chars(ptr)");
                        let chars = self.value(format_args!(
                            "call ptr @yuz_rt_string_chars(ptr {source})"
                        ))?;
                        self.string_allocation_check(pc, &chars)?;
                        chars
                    }
                    Builtin::Join => {
                        let parts = self.load(args[0])?;
                        let separator = self.load(args[1])?;
                        self.declare("declare ptr @yuz_rt_slice_join(ptr, ptr)");
                        let joined = self.value(format_args!(
                            "call ptr @yuz_rt_slice_join(ptr {parts}, ptr {separator})"
                        ))?;
                        self.string_allocation_check(pc, &joined)?;
                        joined
                    }
                    Builtin::Abs => {
                        let value = self.load(args[0])?;
                        self.abs(&source, &value)?
                    }
                    Builtin::Sqrt => {
                        let value = self.load(args[0])?;
                        let value = self.cast(pc, &source, &ValueType::float(), &value)?;
                        self.intrinsics
                            .insert("declare double @llvm.sqrt.f64(double)".into());
                        self.value(format_args!("call double @llvm.sqrt.f64(double {value})"))?
                    }
                    Builtin::Min | Builtin::Max => {
                        let a = self.load(args[0])?;
                        let b = self.load(args[1])?;
                        self.min_max(*builtin, &source, &a, &b)?
                    }
                    Builtin::IsFinite => match &source {
                        ValueType::Int { .. } => "1".into(),
                        ValueType::Float { .. } => {
                            let value = self.load(args[0])?;
                            self.is_finite(&source, &value)?
                        }
                        _ => unreachable!("verified isFinite numeric argument"),
                    },
                    Builtin::Floor | Builtin::Ceil | Builtin::Round | Builtin::Trunc => {
                        let value = self.load(args[0])?;
                        let value = self.cast(pc, &source, &ValueType::float(), &value)?;
                        self.rounding(*builtin, &value)?
                    }
                    Builtin::Pow | Builtin::Atan2 => {
                        let a = self.load(args[0])?;
                        let a_source = self.f.registers[args[0] as usize].clone();
                        let a = self.cast(pc, &a_source, &ValueType::float(), &a)?;
                        let b = self.load(args[1])?;
                        let b_source = self.f.registers[args[1] as usize].clone();
                        let b = self.cast(pc, &b_source, &ValueType::float(), &b)?;
                        let symbol = if *builtin == Builtin::Pow {
                            "yuz_rt_pow_f64"
                        } else {
                            "yuz_rt_atan2_f64"
                        };
                        self.intrinsics
                            .insert(format!("declare double @{symbol}(double, double)"));
                        self.value(format_args!(
                            "call double @{symbol}(double {a}, double {b})"
                        ))?
                    }
                    Builtin::Sin
                    | Builtin::Cos
                    | Builtin::Tan
                    | Builtin::Asin
                    | Builtin::Acos
                    | Builtin::Atan
                    | Builtin::Exp
                    | Builtin::Log
                    | Builtin::Log10
                    | Builtin::Log2
                    | Builtin::Sinh
                    | Builtin::Cosh
                    | Builtin::Tanh => {
                        let value = self.load(args[0])?;
                        let value = self.cast(pc, &source, &ValueType::float(), &value)?;
                        let symbol = match builtin {
                            Builtin::Sin => "yuz_rt_sin_f64",
                            Builtin::Cos => "yuz_rt_cos_f64",
                            Builtin::Tan => "yuz_rt_tan_f64",
                            Builtin::Asin => "yuz_rt_asin_f64",
                            Builtin::Acos => "yuz_rt_acos_f64",
                            Builtin::Atan => "yuz_rt_atan_f64",
                            Builtin::Exp => "yuz_rt_exp_f64",
                            Builtin::Log => "yuz_rt_log_f64",
                            Builtin::Log10 => "yuz_rt_log10_f64",
                            Builtin::Log2 => "yuz_rt_log2_f64",
                            Builtin::Sinh => "yuz_rt_sinh_f64",
                            Builtin::Cosh => "yuz_rt_cosh_f64",
                            Builtin::Tanh => "yuz_rt_tanh_f64",
                            _ => unreachable!(),
                        };
                        self.intrinsics
                            .insert(format!("declare double @{symbol}(double)"));
                        self.value(format_args!("call double @{symbol}(double {value})"))?
                    }
                    Builtin::IsNaN => match &source {
                        ValueType::Int { .. } => "0".into(),
                        ValueType::Float { .. } => {
                            let value = self.load(args[0])?;
                            self.is_nan(&source, &value)?
                        }
                        _ => unreachable!("verified isNaN numeric argument"),
                    },
                    _ => unreachable!("unsupported builtins are ineligible"),
                };
                self.assign(*dst, &value)?;
            }
            _ => unreachable!("only eligible scalar/string instructions are emitted"),
        }
        self.fallthrough(pc)
    }
    fn encode(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        match source {
            ValueType::Unit => Ok("0".into()),
            ValueType::Bool => self.value(format_args!("zext i1 {value} to i64")),
            ValueType::Char => self.value(format_args!("zext i32 {value} to i64")),
            ValueType::Int { bits: 64, .. } => Ok(value.into()),
            ValueType::Int { bits, .. } => self.value(format_args!("zext i{bits} {value} to i64")),
            ValueType::Float { bits: 32 } => {
                let raw = self.value(format_args!("bitcast float {value} to i32"))?;
                self.value(format_args!("zext i32 {raw} to i64"))
            }
            ValueType::Float { bits: 64 } => {
                self.value(format_args!("bitcast double {value} to i64"))
            }
            ValueType::String
            | ValueType::List { .. }
            | ValueType::Slice { .. }
            | ValueType::Array { .. }
            | ValueType::Struct { .. }
            | ValueType::Enum { .. } => {
                self.value(format_args!("ptrtoint ptr {value} to i64"))
            }
            _ => unreachable!(),
        }
    }
    fn decode(&mut self, target: &ValueType, raw: &str) -> Result<String, Diagnostic> {
        match target {
            ValueType::Unit => Ok("0".into()),
            ValueType::Bool => self.value(format_args!("trunc i64 {raw} to i1")),
            ValueType::Char => self.value(format_args!("trunc i64 {raw} to i32")),
            ValueType::Int { bits: 64, .. } => Ok(raw.into()),
            ValueType::Int { bits, .. } => self.value(format_args!("trunc i64 {raw} to i{bits}")),
            ValueType::Float { bits: 32 } => {
                let low = self.value(format_args!("trunc i64 {raw} to i32"))?;
                self.value(format_args!("bitcast i32 {low} to float"))
            }
            ValueType::Float { bits: 64 } => {
                self.value(format_args!("bitcast i64 {raw} to double"))
            }
            ValueType::String
            | ValueType::List { .. }
            | ValueType::Slice { .. }
            | ValueType::Array { .. }
            | ValueType::Struct { .. }
            | ValueType::Enum { .. } => {
                self.value(format_args!("inttoptr i64 {raw} to ptr"))
            }
            _ => unreachable!(
                "only verified scalar/string/list/view/array/struct/enum result types are decoded"
            ),
        }
    }
    fn cast(
        &mut self,
        pc: usize,
        source: &ValueType,
        target: &ValueType,
        value: &str,
    ) -> Result<String, Diagnostic> {
        if source == target {
            if handle_kind(source) == Some(HandleKind::Array) {
                // Fixed arrays copy by value; a live source cast deep-clones
                // backing storage.
                return self.clone_array_checked(pc, value);
            }
            if handle_kind(source) == Some(HandleKind::Struct) {
                // Struct values copy by value; a live source cast clones the
                // struct handle backing.
                return self.clone_struct_checked(pc, value);
            }
            if handle_kind(source) == Some(HandleKind::Enum) {
                // Enum values copy by value; a live source cast clones the
                // enum handle backing.
                return self.clone_enum_checked(pc, value);
            }
            if handle_kind(source).is_some() {
                // Same-type managed casts copy the handle like Op::Copy:
                // retain produces the destination's own reference. List and
                // View copies are shallow Rc clones of the same heap handle.
                return self.retain(source, value);
            }
            return Ok(value.into());
        }
        let (s, t) = (ty(source), ty(target));
        match (source, target) {
            (ValueType::List { .. }, ValueType::Slice { .. }) => {
                self.declare("declare ptr @yuz_rt_slice_from_list_whole(ptr)");
                let sliced = self.value(format_args!(
                    "call ptr @yuz_rt_slice_from_list_whole(ptr {value})"
                ))?;
                self.string_allocation_check(pc, &sliced)?;
                Ok(sliced)
            }
            (ValueType::Array { .. }, ValueType::Slice { .. }) => {
                self.declare("declare ptr @yuz_rt_slice_from_array_whole(ptr)");
                let sliced = self.value(format_args!(
                    "call ptr @yuz_rt_slice_from_array_whole(ptr {value})"
                ))?;
                self.string_allocation_check(pc, &sliced)?;
                Ok(sliced)
            }
            (ValueType::Char, ValueType::Int { bits, .. }) => match *bits {
                32 => Ok(value.into()),
                64 => self.value(format_args!("zext i32 {value} to i64")),
                bits => self.value(format_args!("trunc i32 {value} to i{bits}")),
            },
            (ValueType::Int { bits, signed }, ValueType::Char) => {
                // Match VM semantics: reject negative signed values, code
                // points above U+10FFFF, and the surrogate range. Validation
                // uses i64 so every source width/signedness shares one branch.
                let mut invalid = if *signed {
                    Some(self.value(format_args!("icmp slt {s} {value}, 0"))?)
                } else {
                    None
                };
                let wide = if *bits == 64 {
                    value.to_string()
                } else {
                    self.value(format_args!("zext {s} {value} to i64"))?
                };
                let large = self.value(format_args!("icmp ugt i64 {wide}, 1114111"))?;
                let low = self.value(format_args!("icmp uge i64 {wide}, 55296"))?;
                let high = self.value(format_args!("icmp ule i64 {wide}, 57343"))?;
                let surrogate = self.value(format_args!("and i1 {low}, {high}"))?;
                let out_of_range = if let Some(negative) = invalid.take() {
                    self.value(format_args!("or i1 {negative}, {large}"))?
                } else {
                    large
                };
                let rejected = self.value(format_args!("or i1 {out_of_range}, {surrogate}"))?;
                self.text.line(format_args!(
                    "  br i1 {rejected}, label %cast_error{pc}, label %cast_ok{pc}"
                ))?;
                self.text.line(format_args!("cast_error{pc}:"))?;
                self.status(pc, 3)?;
                self.text.line(format_args!("cast_ok{pc}:"))?;
                self.value(format_args!("trunc i64 {wide} to i32"))
            }
            (ValueType::Int { bits: from, signed }, ValueType::Int { bits: to, .. }) => {
                if from == to {
                    return Ok(value.into());
                }
                let op = if from > to {
                    "trunc"
                } else if *signed {
                    "sext"
                } else {
                    "zext"
                };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Int { signed, .. }, ValueType::Float { .. }) => {
                let op = if *signed { "sitofp" } else { "uitofp" };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Float { bits: from }, ValueType::Float { bits: to }) => {
                let op = if from < to { "fpext" } else { "fptrunc" };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Float { bits: from }, ValueType::Int { bits: to, signed }) => {
                // Match VM casts: Rust float -> i64/u64 saturation, then target
                // width truncation. In particular 257.9 -> i8 is 1, not 127.
                let op = if *signed { "fptosi" } else { "fptoui" };
                let name = format!("llvm.{op}.sat.i64.f{from}");
                self.intrinsics.insert(format!("declare i64 @{name}({s})"));
                let wide = self.value(format_args!("call i64 @{name}({s} {value})"))?;
                if *to == 64 {
                    Ok(wide)
                } else {
                    self.value(format_args!("trunc i64 {wide} to {t}"))
                }
            }
            _ => unreachable!("verified scalar cast"),
        }
    }
    fn abs(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        let t = ty(source);
        match source {
            ValueType::Int { signed: false, .. } => Ok(value.into()),
            ValueType::Int { signed: true, .. } => {
                let negative = self.value(format_args!("icmp slt {t} {value}, 0"))?;
                let negated = self.value(format_args!("sub {t} 0, {value}"))?;
                self.value(format_args!(
                    "select i1 {negative}, {t} {negated}, {t} {value}"
                ))
            }
            ValueType::Float { bits } => {
                let name = format!("llvm.fabs.f{bits}");
                self.intrinsics.insert(format!("declare {t} @{name}({t})"));
                self.value(format_args!("call {t} @{name}({t} {value})"))
            }
            _ => unreachable!("verified abs numeric argument"),
        }
    }
    fn min_max(
        &mut self,
        builtin: Builtin,
        source: &ValueType,
        a: &str,
        b: &str,
    ) -> Result<String, Diagnostic> {
        let t = ty(source);
        let minimum = builtin == Builtin::Min;
        match source {
            ValueType::Int { signed, .. } => {
                let predicate = match (minimum, signed) {
                    (true, true) => "slt",
                    (false, true) => "sgt",
                    (true, false) => "ult",
                    (false, false) => "ugt",
                };
                let condition = self.value(format_args!("icmp {predicate} {t} {a}, {b}"))?;
                self.value(format_args!("select i1 {condition}, {t} {a}, {t} {b}"))
            }
            ValueType::Float { .. } => {
                // Match VM/Rust f32::min/max (IEEE minNum/maxNum) NaN behavior
                // with ordered comparisons and explicit NaN selects, never
                // libm: exactly one NaN yields the other operand and two NaNs
                // yield a NaN. Equal operands, including +/-0.0, select `b`.
                let predicate = if minimum { "olt" } else { "ogt" };
                let a_nan = self.value(format_args!("fcmp uno {t} {a}, {a}"))?;
                let b_nan = self.value(format_args!("fcmp uno {t} {b}, {b}"))?;
                let ordered = self.value(format_args!("fcmp {predicate} {t} {a}, {b}"))?;
                let chooses_a =
                    self.value(format_args!("select i1 {ordered}, {t} {a}, {t} {b}"))?;
                let not_b_nan =
                    self.value(format_args!("select i1 {b_nan}, {t} {a}, {t} {chooses_a}"))?;
                self.value(format_args!("select i1 {a_nan}, {t} {b}, {t} {not_b_nan}"))
            }
            _ => unreachable!("verified min/max numeric argument"),
        }
    }
    fn is_nan(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        let t = ty(source);
        debug_assert!(matches!(source, ValueType::Float { .. }));
        self.value(format_args!("fcmp uno {t} {value}, {value}"))
    }
    fn is_finite(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        let t = ty(source);
        debug_assert!(matches!(source, ValueType::Float { .. }));
        // Without fast-math flags x-x cannot fold to zero: infinities and NaN
        // produce NaN, while finite inputs satisfy both ordered predicates.
        let self_ordered = self.value(format_args!("fcmp ord {t} {value}, {value}"))?;
        let difference = self.value(format_args!("fsub {t} {value}, {value}"))?;
        let difference_ordered =
            self.value(format_args!("fcmp ord {t} {difference}, {difference}"))?;
        self.value(format_args!("and i1 {self_ordered}, {difference_ordered}"))
    }
    fn rounding(&mut self, builtin: Builtin, x: &str) -> Result<String, Diagnostic> {
        // Match Rust/VM f64 floor/ceil/round/trunc without libm symbols. For
        // finite |x| < 2^52, trunc is an exact saturating i64 round trip;
        // copysign restores the sign of a zero result (e.g. trunc(-0.5) is
        // -0.0). Values >= 2^52 in magnitude are already integral f64 values,
        // and NaN/infinities fall outside the ordered range checks and are
        // returned unchanged by the final select.
        const LIMIT: &str = "4.503599627370496e+15";
        let above_low = self.value(format_args!("fcmp ogt double {x}, -{LIMIT}"))?;
        let below_high = self.value(format_args!("fcmp olt double {x}, {LIMIT}"))?;
        let in_range = self.value(format_args!("and i1 {above_low}, {below_high}"))?;
        let trunc_name = "llvm.fptosi.sat.i64.f64";
        self.intrinsics
            .insert(format!("declare i64 @{trunc_name}(double)"));
        let truncated_int = self.value(format_args!("call i64 @{trunc_name}(double {x})"))?;
        let truncated_raw = self.value(format_args!("sitofp i64 {truncated_int} to double"))?;
        self.intrinsics
            .insert("declare double @llvm.copysign.f64(double, double)".into());
        let truncated = self.value(format_args!(
            "call double @llvm.copysign.f64(double {truncated_raw}, double {x})"
        ))?;
        let rounded = match builtin {
            Builtin::Trunc => truncated,
            Builtin::Floor => {
                let adjusted = self.value(format_args!("fsub double {truncated}, 1.000000e+00"))?;
                let needs_adjust = self.value(format_args!("fcmp ogt double {truncated}, {x}"))?;
                self.value(format_args!(
                    "select i1 {needs_adjust}, double {adjusted}, double {truncated}"
                ))?
            }
            Builtin::Ceil => {
                let adjusted = self.value(format_args!("fadd double {truncated}, 1.000000e+00"))?;
                let needs_adjust = self.value(format_args!("fcmp olt double {truncated}, {x}"))?;
                self.value(format_args!(
                    "select i1 {needs_adjust}, double {adjusted}, double {truncated}"
                ))?
            }
            Builtin::Round => {
                // Half-way cases round away from zero, signed by x.
                let fraction = self.value(format_args!("fsub double {x}, {truncated}"))?;
                let up_condition =
                    self.value(format_args!("fcmp oge double {fraction}, 5.000000e-01"))?;
                let down_condition =
                    self.value(format_args!("fcmp ole double {fraction}, -5.000000e-01"))?;
                let up = self.value(format_args!("fadd double {truncated}, 1.000000e+00"))?;
                let down = self.value(format_args!("fsub double {truncated}, 1.000000e+00"))?;
                let without_up = self.value(format_args!(
                    "select i1 {down_condition}, double {down}, double {truncated}"
                ))?;
                self.value(format_args!(
                    "select i1 {up_condition}, double {up}, double {without_up}"
                ))?
            }
            _ => unreachable!("verified rounding builtin"),
        };
        self.value(format_args!(
            "select i1 {in_range}, double {rounded}, double {x}"
        ))
    }
    fn binary(
        &mut self,
        pc: usize,
        op: BinaryOp,
        source: &ValueType,
        a: &str,
        b: &str,
    ) -> Result<String, Diagnostic> {
        use BinaryOp as B;
        if matches!(source, ValueType::String) {
            return match op {
                B::Add => self.string_owned_call(pc, "yuz_rt_string_concat", &[a, b]),
                B::Eq | B::Ne => {
                    self.declare("declare i32 @yuz_rt_string_eq(ptr, ptr)");
                    let result =
                        self.value(format_args!("call i32 @yuz_rt_string_eq(ptr {a}, ptr {b})"))?;
                    let predicate = if op == B::Eq { "ne" } else { "eq" };
                    self.value(format_args!("icmp {predicate} i32 {result}, 0"))
                }
                B::Lt | B::Le | B::Gt | B::Ge => {
                    self.declare("declare i32 @yuz_rt_string_cmp(ptr, ptr)");
                    let result = self.value(format_args!(
                        "call i32 @yuz_rt_string_cmp(ptr {a}, ptr {b})"
                    ))?;
                    let predicate = match op {
                        B::Lt => "slt",
                        B::Le => "sle",
                        B::Gt => "sgt",
                        B::Ge => "sge",
                        _ => unreachable!(),
                    };
                    self.value(format_args!("icmp {predicate} i32 {result}, 0"))
                }
                _ => unreachable!("verified string binary op"),
            };
        }
        let t = ty(source);
        let float = matches!(source, ValueType::Float { .. });
        let signed = matches!(source, ValueType::Int { signed: true, .. });
        if matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge) {
            let predicate = match op {
                B::Eq => {
                    if float {
                        "oeq"
                    } else {
                        "eq"
                    }
                }
                B::Ne => {
                    if float {
                        "une"
                    } else {
                        "ne"
                    }
                }
                B::Lt => {
                    if float {
                        "olt"
                    } else if signed {
                        "slt"
                    } else {
                        "ult"
                    }
                }
                B::Le => {
                    if float {
                        "ole"
                    } else if signed {
                        "sle"
                    } else {
                        "ule"
                    }
                }
                B::Gt => {
                    if float {
                        "ogt"
                    } else if signed {
                        "sgt"
                    } else {
                        "ugt"
                    }
                }
                B::Ge => {
                    if float {
                        "oge"
                    } else if signed {
                        "sge"
                    } else {
                        "uge"
                    }
                }
                _ => unreachable!(),
            };
            let compare = if float { "fcmp" } else { "icmp" };
            return self.value(format_args!("{compare} {predicate} {t} {a}, {b}"));
        }
        if matches!(op, B::Div | B::Rem) {
            let zero = if float {
                // Preserve language semantics: either sign of floating zero
                // is a division error. Ordered comparison leaves NaN alone.
                self.value(format_args!("fcmp oeq {t} {b}, 0.000000e+00"))?
            } else {
                self.value(format_args!("icmp eq {t} {b}, 0"))?
            };
            // Even speculative integer evaluation has a nonzero divisor.
            // The original zero predicate still controls the error status.
            let nonzero = if float {
                b.into()
            } else {
                self.value(format_args!("select i1 {zero}, {t} 1, {t} {b}"))?
            };
            self.text.line(format_args!(
                "  br i1 {zero}, label %error{pc}, label %math{pc}"
            ))?;
            self.text.line(format_args!("error{pc}:"))?;
            self.status(pc, 2)?;
            self.text.line(format_args!("math{pc}:"))?;
            if float {
                if op == B::Div {
                    return self.value(format_args!("fdiv {t} {a}, {b}"));
                }
                let symbol = match source {
                    ValueType::Float { bits: 32 } => "yuz_rt_fmod_f32",
                    ValueType::Float { bits: 64 } => "yuz_rt_fmod_f64",
                    _ => unreachable!(),
                };
                self.intrinsics
                    .insert(format!("declare {t} @{symbol}({t}, {t})"));
                return self.value(format_args!("call {t} @{symbol}({t} {a}, {t} {b})"));
            }
            let b = if let ValueType::Int { bits, signed: true } = source {
                let min = 1u64 << (*bits - 1);
                let is_min = self.value(format_args!("icmp eq {t} {a}, {min}"))?;
                let is_neg_one = self.value(format_args!("icmp eq {t} {b}, -1"))?;
                let overflow = self.value(format_args!("and i1 {is_min}, {is_neg_one}"))?;
                // Never compute MIN/-1, even transiently. MIN/1 = MIN and
                // MIN%1 = 0, exactly the wrapping language results.
                self.value(format_args!("select i1 {overflow}, {t} 1, {t} {nonzero}"))?
            } else {
                nonzero
            };
            let name = match (op, signed) {
                (B::Div, true) => "sdiv",
                (B::Rem, true) => "srem",
                (B::Div, false) => "udiv",
                (B::Rem, false) => "urem",
                _ => unreachable!(),
            };
            return self.value(format_args!("{name} {t} {a}, {b}"));
        }
        if matches!(op, B::Shl | B::Shr) {
            let ValueType::Int { bits, .. } = source else {
                unreachable!()
            };
            let shift = self.value(format_args!("and {t} {b}, {}", bits - 1))?;
            let name = if op == B::Shl {
                "shl"
            } else if signed {
                "ashr"
            } else {
                "lshr"
            };
            return self.value(format_args!("{name} {t} {a}, {shift}"));
        }
        let name = match (op, float) {
            (B::Add, true) => "fadd",
            (B::Sub, true) => "fsub",
            (B::Mul, true) => "fmul",
            (B::Add, false) => "add",
            (B::Sub, false) => "sub",
            (B::Mul, false) => "mul",
            (B::And | B::BitAnd, false) => "and",
            (B::Or | B::BitOr, false) => "or",
            (B::BitXor, false) => "xor",
            _ => unreachable!("verified scalar binary op"),
        };
        self.value(format_args!("{name} {t} {a}, {b}"))
    }
}
