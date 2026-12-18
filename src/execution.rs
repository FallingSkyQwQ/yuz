//! Machine-readable execution evidence. Counters describe observed execution,
//! not a claim that every operation has a native lowering.
use serde::Serialize;
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Statistics {
    pub engine: String,
    pub entry: String,
    pub reference_fallback: bool,
    pub fallback_reason: Option<String>,
    pub lowered_functions: usize,
    pub compiled_functions: usize,
    pub native_calls: u64,
    pub vm_calls: Option<u64>,
    pub compilation_failures: usize,
    pub last_compile_error: Option<String>,
    pub steps: u64,
}
