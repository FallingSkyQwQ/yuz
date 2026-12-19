#![allow(dead_code)]
use yuz::vm::execute::{Options, ResourceLimits};

// Deliberately bounded fault-injection fixtures; the product default has none.
pub fn bounded_options() -> Options {
    Options {
        call_depth_limit: Some(4096),
        limits: ResourceLimits {
            heap_bytes: Some(64 * 1024 * 1024),
            collection_elements: Some(1_048_576),
            string_bytes: Some(16 * 1024 * 1024),
            output_bytes: Some(16 * 1024 * 1024),
            live_slots: Some(1_048_576),
            control_records: Some(65_536),
        },
    }
}
