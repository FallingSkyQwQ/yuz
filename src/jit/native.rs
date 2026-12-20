use super::emit;
use crate::ast::{Diagnostic, Span};
use crate::vm::{
    execute::{self, Execution, NativeDispatcher, Options, Value},
    ir::{FunctionId, Module, Op, ValueType},
};
use libloading::Library;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::{CStr, CString, c_char, c_int, c_uint, c_void},
    path::{Path, PathBuf},
    ptr,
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
// Host runtime wrappers for floating-point math and remainder. The JIT
// registers these as absolute symbols (@yuz_rt_*) in the main JITDylib so
// emitted kernels never need dynamic libm symbol lookup.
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
// Status: 0 success, 2 division by zero, 3 invalid Unicode scalar cast,
// 4 assertion failed, 5 assert_eq failed, 6 terminal trap diagnostic whose
// message is read from the trap instruction at the reported PC. On nonzero
// status `out` receives the failing PC.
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
    let entries: [(&CStr, u64); 17] = [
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
pub struct Dispatcher<'m> {
    module: &'m Module,
    api: std::sync::Arc<Api>,
    jit: Handle,
    kernels: BTreeMap<FunctionId, Kernel>,
    arguments: Vec<u64>,
    pub native_calls: u64,
}
impl Drop for Dispatcher<'_> {
    fn drop(&mut self) {
        if !self.jit.is_null() {
            let result = unsafe { (self.api.dispose_jit)(self.jit) };
            let _ = self.api.check(result);
        }
    }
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
        Self::with_emission(module, path, emit::emit_functions(module, &[function])?)
    }
    fn with_emission(
        module: &'m Module,
        path: &Path,
        emitted: emit::Emission,
    ) -> Result<Self, Diagnostic> {
        if !cfg!(target_arch = "x86_64") {
            return Err(error("only x64 is supported"));
        }
        if emitted.functions.is_empty() {
            return Err(error("no eligible scalar functions"));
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
        let mut dispatcher = Self {
            module,
            api,
            jit,
            kernels: BTreeMap::new(),
            arguments: Vec::new(),
            native_calls: 0,
        };
        register_runtime_symbols(&dispatcher.api, jit)?;
        {
            let api = &dispatcher.api;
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
            for id in emitted.functions {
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
                dispatcher.kernels.insert(id, kernel);
            }
        }
        Ok(dispatcher)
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
        _ => return Err(error("native arguments must be scalar")),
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
        _ => return Err(error("native result must be scalar")),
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
        if !std::ptr::eq(module, self.module) {
            return Err(error("dispatcher belongs to a different module"));
        }
        let Some(kernel) = self.kernels.get(&function).copied() else {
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
            let valid = match (value, &param.ty) {
                (Value::Unit, ValueType::Unit)
                | (Value::Bool(_), ValueType::Bool)
                | (Value::Char(_), ValueType::Char)
                | (Value::Float32(_), ValueType::Float { bits: 32 })
                | (Value::Float64(_), ValueType::Float { bits: 64 }) => true,
                (
                    Value::Int {
                        value,
                        bits,
                        signed,
                    },
                    ValueType::Int { bits: b, signed: s },
                ) => bits == b && signed == s && (*bits == 64 || *value < (1u64 << bits)),
                _ => false,
            };
            if !valid {
                return Err(error("native argument type mismatch"));
            }
        }
        // Reuse one argument buffer across native calls; the kernel only reads
        // it during this synchronous invocation.
        self.arguments.clear();
        self.arguments
            .try_reserve(args.len())
            .map_err(|_| error("native argument allocation failed"))?;
        for value in args {
            self.arguments.push(encode(value)?);
        }
        let mut out = 0;
        // Counts actual dispatcher-to-kernel invocations. Direct calls between
        // eligible scalar kernels stay inside this single native invocation.
        self.native_calls = self.native_calls.saturating_add(1);
        let status = unsafe { kernel(self.arguments.as_ptr(), &mut out, executed_steps) };
        match status {
            0 => Ok(Some(decode(out, &f.return_type)?)),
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
            _ => Err(error(format!("unexpected kernel status {status}"))),
        }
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
    let compiled_functions = dispatcher.kernels.len();
    let mut executed_steps = 0;
    let execution =
        if let Some(value) = dispatcher.call(module, module.entry, &[], &mut executed_steps)? {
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
pub struct TieredDispatcher<'m> {
    module: &'m Module,
    path: PathBuf,
    policy: TieringPolicy,
    eligible: Vec<bool>,
    counts: Vec<u64>,
    compiled: BTreeMap<FunctionId, Dispatcher<'m>>,
    disabled: BTreeSet<FunctionId>,
    pub native_calls: u64,
    pub vm_calls: u64,
    pub compilation_failures: usize,
    pub last_compile_error: Option<Diagnostic>,
}
impl<'m> TieredDispatcher<'m> {
    pub fn new(module: &'m Module, path: &Path, policy: TieringPolicy) -> Result<Self, Diagnostic> {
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
            compiled: BTreeMap::new(),
            disabled: BTreeSet::new(),
            native_calls: 0,
            vm_calls: 0,
            compilation_failures: 0,
            last_compile_error: None,
        })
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
        let count = self
            .counts
            .get_mut(function as usize)
            .ok_or_else(|| error("function ID out of bounds"))?;
        *count = count.saturating_add(1);
        if let Some(compiled) = self.compiled.get_mut(&function) {
            self.native_calls = self.native_calls.saturating_add(1);
            return compiled.call(module, function, args, executed_steps);
        }
        if !self.disabled.contains(&function)
            && self.eligible[function as usize]
            && *count >= self.policy.hot_threshold
            && self.compiled.len() < self.policy.max_compiled_functions
        {
            match Dispatcher::new_function(self.module, function, &self.path) {
                Ok(mut compiled) => {
                    self.native_calls = self.native_calls.saturating_add(1);
                    let result = compiled.call(module, function, args, executed_steps);
                    self.compiled.insert(function, compiled);
                    return result;
                }
                Err(e) => {
                    self.disabled.insert(function);
                    self.compilation_failures = self.compilation_failures.saturating_add(1);
                    let declaration = &self.module.functions[function as usize];
                    self.last_compile_error = Some(Diagnostic::new(
                        format!("{}: {}", declaration.name, e.message),
                        declaration.span,
                    ));
                }
            }
        }
        Ok(None)
    }
    fn on_vm_entry(&mut self, _module: &Module, _function: FunctionId) {
        self.vm_calls = self.vm_calls.saturating_add(1);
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
        last_compile_error: dispatcher.last_compile_error,
    })
}
