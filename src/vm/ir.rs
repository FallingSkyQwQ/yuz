//! Typed register bytecode shared by lowering, verification and execution.
use crate::ast::{BinaryOp, Diagnostic, Span, UnaryOp};
use serde::{Deserialize, Serialize};

pub type Register = u32;
pub type FunctionId = u32;
pub const FORMAT_VERSION: u32 = 13;
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CallableParameter {
    pub ty: ValueType,
    pub mutable: bool,
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CallableType {
    pub params: Vec<CallableParameter>,
    pub return_type: Box<ValueType>,
    pub throws: bool,
}
pub(crate) fn callable_return_compatible(target: &ValueType, source: &ValueType) -> bool {
    match (target, source) {
        (ValueType::Nullable(target), ValueType::Nullable(source)) => {
            callable_return_compatible(target, source)
        }
        (ValueType::Nullable(target), source) => callable_return_compatible(target, source),
        (ValueType::Function(target), ValueType::Function(source)) => {
            callable_compatible(source, target)
        }
        _ => target == source,
    }
}
/// Whether a callable with `source` signature can adopt `target`'s declared
/// signature without changing its runtime arguments or identity fields.
pub(crate) fn callable_compatible(source: &CallableType, target: &CallableType) -> bool {
    target.params.len() == source.params.len()
        && target
            .params
            .iter()
            .zip(&source.params)
            .all(|(target, source)| target.mutable == source.mutable && target.ty == source.ty)
        && callable_return_compatible(&target.return_type, &source.return_type)
        && (target.throws || !source.throws)
}
pub(crate) fn interface_coercible(source: &ValueType, target: &ValueType) -> bool {
    match (source, target) {
        (ValueType::Nullable(source), ValueType::Nullable(target)) => {
            interface_coercible(source, target)
        }
        (
            ValueType::Struct { .. }
            | ValueType::StructRef { .. }
            | ValueType::Enum { .. }
            | ValueType::EnumRef { .. },
            ValueType::Interface { .. },
        ) => true,
        (ValueType::Struct { .. } | ValueType::StructRef { .. }, ValueType::Error) => true,
        _ => false,
    }
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct InterfaceCandidate {
    pub concrete: ValueType,
    pub function: FunctionId,
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum ValueType {
    Unit,
    Nullable(Box<ValueType>),
    Bool,
    Char,
    Int {
        bits: u8,
        signed: bool,
    },
    Float {
        bits: u8,
    },
    String,
    Error,
    Struct {
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
        fields: Vec<StructField>,
    },
    /// Reference to a cyclic nominal struct layout in `Module::layouts`.
    /// Non-recursive struct layouts stay inline in `Struct`.
    StructRef {
        id: u32,
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
    },
    Enum {
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
        variants: Vec<EnumVariant>,
    },
    /// Reference to a cyclic nominal enum layout in `Module::layouts`.
    /// Non-recursive enum layouts stay inline in `Enum`.
    EnumRef {
        id: u32,
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
    },
    /// Erased interface value. Runtime values retain their concrete struct/enum
    /// representation; dispatch selects the concrete implementor statically
    /// verified at the use site.
    Interface {
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
    },
    List {
        element: Box<ValueType>,
    },
    Array {
        element: Box<ValueType>,
        len: usize,
    },
    Slice {
        element: Box<ValueType>,
    },
    /// Non-owning reference to a managed List header or View backing range.
    Weak {
        target: Box<ValueType>,
    },
    /// Structured concurrency task handle. `throws` corresponds to the
    /// internal `__taskThrows` source type; handles are owner/group bound.
    Task {
        result: Box<ValueType>,
        throws: bool,
    },
    /// Named function, bound method or anonymous closure value.
    Function(CallableType),
    /// Top-level storage location handle. Only valid for parameters and registers.
    Place(Box<ValueType>),
}
impl ValueType {
    pub fn int() -> Self {
        Self::Int {
            bits: 64,
            signed: true,
        }
    }
    pub fn float() -> Self {
        Self::Float { bits: 64 }
    }
    pub fn is_numeric(&self) -> bool {
        matches!(self, Self::Int { .. } | Self::Float { .. })
    }
    pub fn is_struct(&self) -> bool {
        matches!(self, Self::Struct { .. } | Self::StructRef { .. })
    }
    pub fn is_enum(&self) -> bool {
        matches!(self, Self::Enum { .. } | Self::EnumRef { .. })
    }
    pub fn is_aggregate(&self) -> bool {
        self.is_struct() || self.is_enum()
    }
    pub fn payload(&self) -> &Self {
        let mut ty = self;
        while let Self::Nullable(inner) | Self::Place(inner) = ty {
            ty = inner;
        }
        ty
    }
    pub fn is_reference(&self) -> bool {
        matches!(self, Self::Place(_))
            || matches!(
                self.payload(),
                Self::String
                    | Self::Error
                    | Self::List { .. }
                    | Self::Array { .. }
                    | Self::Slice { .. }
                    | Self::Weak { .. }
                    | Self::Task { .. }
                    | Self::Function(_)
                    | Self::Struct { .. }
                    | Self::StructRef { .. }
                    | Self::Enum { .. }
                    | Self::EnumRef { .. }
                    | Self::Interface { .. }
            )
    }
    pub fn element(&self) -> Option<&Self> {
        match self {
            Self::List { element } | Self::Array { element, .. } | Self::Slice { element } => {
                Some(element)
            }
            _ => None,
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct StructField {
    pub name: String,
    pub ty: ValueType,
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct EnumVariant {
    pub name: String,
    pub payload: Vec<ValueType>,
}
/// Nominal recursive aggregate layout stored in `Module::layouts` and referenced
/// by `StructRef`/`EnumRef` ids. Entries are finite trees: recursive edges only
/// use ids.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum LayoutDefinition {
    Struct {
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
        fields: Vec<StructField>,
    },
    Enum {
        symbol: u32,
        name: String,
        arguments: Vec<ValueType>,
        variants: Vec<EnumVariant>,
    },
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Constant {
    Unit,
    Null,
    Bool(bool),
    Char(char),
    Int(u64),
    Float(f64),
    String(String),
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Parameter {
    pub ty: ValueType,
    pub mutable: bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CaptureKind {
    /// Snapshot the source value into a fresh cell owned by the closure.
    Copy,
    /// Share the source location cell so writes are mutually visible.
    SharedCell,
    /// A ref/receiver view that the reference evaluator refuses to capture.
    Borrowed,
}
pub use crate::stdlib::Builtin;
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Op {
    /// Method receiver ABI marker, at entry (after Throws, if present).
    /// Parameter 0 is a mutable Place(Struct) location handle.
    Method,
    /// Anonymous closure ABI marker, at entry (after Throws, if present).
    /// The last `captures` parameters are Place capture cells.
    Closure {
        captures: u32,
    },
    /// Instantiate a named function specialization as a callable value.
    MakeFunction {
        dst: Register,
        function: FunctionId,
    },
    /// Bind a method implementation to a receiver location or value snapshot.
    BindMethod {
        dst: Register,
        function: FunctionId,
        receiver: Register,
        place: bool,
    },
    /// Create an anonymous closure object owning/aliasing capture cells.
    MakeClosure {
        dst: Register,
        function: FunctionId,
        captures: Vec<Register>,
        kinds: Vec<CaptureKind>,
    },
    /// Eagerly create and run a structured task bound to the current owner or
    /// group. The child uses the closure capture ABI and stores its business
    /// result or Error in a Task handle; diagnostics still abort execution.
    TaskSpawn {
        dst: Register,
        function: FunctionId,
        captures: Vec<Register>,
        kinds: Vec<CaptureKind>,
    },
    /// Observe/wait on a Task handle; may rethrow its stored business Error.
    TaskWait {
        dst: Register,
        task: Register,
    },
    /// Adopt a declared callable signature while preserving value identity.
    CoerceCallable {
        dst: Register,
        src: Register,
    },
    /// Erase a concrete struct/enum value into an interface-typed value.
    CoerceInterface {
        dst: Register,
        src: Register,
    },
    /// Erase a collection's element type to an interface element type.
    CoerceInterfaceCollection {
        dst: Register,
        src: Register,
    },
    /// Indirect managed call through a callable value register.
    CallValue {
        dst: Register,
        callee: Register,
        args: Vec<Register>,
    },
    MethodCall {
        dst: Register,
        function: FunctionId,
        receiver: Register,
        args: Vec<Register>,
    },
    /// Dynamic interface method dispatch through a receiver location.
    InterfaceCall {
        dst: Register,
        receiver: Register,
        dispatch: Register,
        args: Vec<Register>,
        candidates: Vec<InterfaceCandidate>,
    },
    /// Bind an interface method value to a receiver location or value snapshot.
    BindInterfaceMethod {
        dst: Register,
        receiver: Register,
        place: bool,
        candidates: Vec<InterfaceCandidate>,
    },
    /// Construct the selected declaration-order discriminant and typed payload.
    Enum {
        dst: Register,
        tag: u32,
        values: Vec<Register>,
    },
    EnumTag {
        dst: Register,
        src: Register,
    },
    /// Copy a payload value. The runtime checks the actual tag, even for
    /// malformed decision chains; this is never an unchecked union projection.
    EnumPayload {
        dst: Register,
        src: Register,
        tag: u32,
        index: u32,
    },
    /// Values are in declaration order; source evaluation order was preserved by lowering.
    Struct {
        dst: Register,
        values: Vec<Register>,
    },
    Field {
        dst: Register,
        base: Register,
        field: u32,
    },
    /// Compiler-only backing alias for nested aggregate receiver locations.
    ProjectField {
        dst: Register,
        base: Register,
        field: u32,
    },
    StoreField {
        base: Register,
        field: u32,
        value: Register,
    },
    /// Move a value into a fresh root location cell.
    PlaceNew {
        dst: Register,
        src: Register,
    },
    /// Copy the current value out of a location.
    LoadPlace {
        dst: Register,
        place: Register,
    },
    /// Replace the current value stored in a location.
    StorePlace {
        place: Register,
        src: Register,
    },
    /// Resolve a struct field dynamically through a location handle.
    PlaceField {
        dst: Register,
        base: Register,
        field: u32,
    },
    /// Resolve a collection element dynamically through a location handle.
    PlaceIndex {
        dst: Register,
        base: Register,
        index: Register,
    },
    /// Compiler-only backing alias; ordinary Index still copies aggregate values.
    ProjectIndex {
        dst: Register,
        base: Register,
        index: Register,
    },
    /// Effect marker: a fallible function stays on the managed VM ABI.
    Throws,
    Panic {
        src: Register,
    },
    ErrorNew {
        dst: Register,
        message: Register,
    },
    ErrorMessage {
        dst: Register,
        src: Register,
    },
    /// Build a new Error preserving a custom Error struct's fields when it
    /// exposes a `message` field, or replacing the message of standard Error.
    ErrorMessageUpdate {
        dst: Register,
        old: Register,
        message: Register,
    },
    Throw {
        src: Register,
    },
    ReadText {
        dst: Register,
        key: Register,
        resource: bool,
    },
    /// Direct typed standard helper, using the VM managed/Error cleanup ABI.
    /// Callback helpers pass a callable register invoked on the managed VM ABI.
    HostCall {
        dst: Register,
        call: crate::stdlib::HostCall,
        args: Vec<Register>,
    },
    /// Snapshot a collection and map each element through a value callback.
    CollectionMap {
        dst: Register,
        base: Register,
        callback: Register,
    },
    /// Snapshot a collection and retain elements whose predicate returns true.
    CollectionFilter {
        dst: Register,
        base: Register,
        callback: Register,
    },
    /// Paired lexical regions for task owner/group lifecycle. Groups finish
    /// before deferred cleanup and propagate the first unobserved failure.
    TaskOwnerEnter {
        end: u32,
    },
    TaskOwnerExit,
    TaskGroupEnter {
        end: u32,
    },
    TaskGroupExit {
        fallible: bool,
    },
    /// Paired lexical region; owners are released only after its defers.
    ScopeEnter {
        end: u32,
        owned: Vec<Register>,
    },
    ScopeExit,
    HandlerEnter {
        end: u32,
        target: u32,
        error: Register,
    },
    HandlerExit,
    /// Inline compiled body is skipped at registration, entered during unwind.
    Defer {
        end: u32,
        captures: Vec<Register>,
    },
    CleanupEnd,
    /// Outward control transfer, with cleanup before resuming at target.
    Transfer {
        target: u32,
    },
    Drop {
        src: Register,
    },
    Constant {
        dst: Register,
        value: Constant,
    },
    Copy {
        dst: Register,
        src: Register,
    },
    /// Receiver handle snapshot, including Array backing, without value-copy.
    Alias {
        dst: Register,
        src: Register,
    },
    /// Nonempty payloads retain their existing Value representation.
    Wrap {
        dst: Register,
        src: Register,
    },
    /// Checks null at runtime; never an unchecked nullable-to-payload cast.
    Unwrap {
        dst: Register,
        src: Register,
    },
    /// Checked receiver projection; aliases reference payload backing only.
    UnwrapAlias {
        dst: Register,
        src: Register,
    },
    IsNull {
        dst: Register,
        src: Register,
    },
    Pop {
        dst: Register,
        base: Register,
    },
    Get {
        dst: Register,
        base: Register,
        index: Register,
    },
    Unary {
        dst: Register,
        op: UnaryOp,
        src: Register,
    },
    Binary {
        dst: Register,
        op: BinaryOp,
        left: Register,
        right: Register,
    },
    Cast {
        dst: Register,
        src: Register,
    },
    Jump {
        target: u32,
    },
    Branch {
        condition: Register,
        if_true: u32,
        if_false: u32,
    },
    Call {
        dst: Register,
        function: FunctionId,
        args: Vec<Register>,
    },
    Return {
        src: Register,
    },
    /// Unconditional diagnostic termination; not a language throw.
    Trap {
        message: String,
    },
    Array {
        dst: Register,
        values: Vec<Register>,
    },
    List {
        dst: Register,
        values: Vec<Register>,
    },
    Push {
        dst: Register,
        base: Register,
        value: Register,
    },
    Clone {
        dst: Register,
        src: Register,
    },
    /// Downgrade a managed List or View handle without retaining its target.
    WeakNew {
        dst: Register,
        src: Register,
    },
    /// Upgrade a Weak handle to a nullable target value, or null when expired.
    WeakGet {
        dst: Register,
        src: Register,
    },
    Snapshot {
        dst: Register,
        src: Register,
    },
    Index {
        dst: Register,
        base: Register,
        index: Register,
    },
    StoreIndex {
        base: Register,
        index: Register,
        value: Register,
    },
    Slice {
        dst: Register,
        base: Register,
        start: Option<Register>,
        end: Option<Register>,
        inclusive: bool,
    },
    Len {
        dst: Register,
        base: Register,
    },
    Builtin {
        dst: Register,
        builtin: Builtin,
        args: Vec<Register>,
    },
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Instruction {
    pub op: Op,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub params: Vec<Parameter>,
    pub return_type: ValueType,
    /// Parameters occupy registers 0..params.len().
    pub registers: Vec<ValueType>,
    pub code: Vec<Instruction>,
    #[serde(default)]
    pub preserve: Vec<Register>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Module {
    pub version: u32,
    pub entry: FunctionId,
    pub functions: Vec<Function>,
    /// Indirect nominal layouts for recursive aggregates, indexed by the `id`
    /// carried in `StructRef`/`EnumRef`.
    #[serde(default)]
    pub layouts: Vec<LayoutDefinition>,
}
#[derive(Debug, Clone, PartialEq)]
pub enum LowerError {
    Unsupported(Diagnostic),
    Invalid(Diagnostic),
}
impl LowerError {
    pub fn unsupported(message: impl Into<String>, span: Span) -> Self {
        Self::Unsupported(Diagnostic::new(message, span))
    }
    pub fn invalid(message: impl Into<String>, span: Span) -> Self {
        Self::Invalid(Diagnostic::new(message, span))
    }
    pub fn diagnostic(&self) -> &Diagnostic {
        match self {
            Self::Unsupported(d) | Self::Invalid(d) => d,
        }
    }
}
impl std::fmt::Display for LowerError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.diagnostic().fmt(f)
    }
}
impl std::error::Error for LowerError {}
