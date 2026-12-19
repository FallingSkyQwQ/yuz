//! Shared synchronous host operations. No VM, native ABI, or task scheduler here.
pub(crate) mod call;
pub(crate) mod collection;
pub(crate) mod environment;
pub(crate) mod fs;
pub(crate) mod io;
pub(crate) mod number;
pub(crate) mod process;
pub(crate) mod stdio;
pub(crate) mod time;

/// Business failures and runtime defects must remain distinct at every bridge.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum HostFailure {
    Business(String),
    Diagnostic(String),
}
impl HostFailure {
    pub(crate) fn io(error: std::io::Error) -> Self {
        if error.kind() == std::io::ErrorKind::OutOfMemory {
            Self::Diagnostic(format!("host allocation failed: {error}"))
        } else {
            Self::Business(error.to_string())
        }
    }
    pub(crate) fn allocation(error: std::collections::TryReserveError) -> Self {
        Self::Diagnostic(format!("host allocation failed: {error}"))
    }
}
impl From<crate::output::OutputError> for HostFailure {
    fn from(error: crate::output::OutputError) -> Self {
        Self::Diagnostic(error.message())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn allocation_failures_are_diagnostics_not_catchable_business_errors() {
        assert!(matches!(
            HostFailure::io(std::io::Error::from(std::io::ErrorKind::OutOfMemory)),
            HostFailure::Diagnostic(_)
        ));
        assert!(matches!(
            HostFailure::io(std::io::Error::from(std::io::ErrorKind::NotFound)),
            HostFailure::Business(_)
        ));
    }
}
