//! System and monotonic clock helpers. No scheduler or uncancellable sleep API.
use super::HostFailure;
use std::{
    sync::OnceLock,
    time::{Instant, SystemTime, UNIX_EPOCH},
};

static MONOTONIC_ORIGIN: OnceLock<Instant> = OnceLock::new();

pub(crate) fn unix_millis() -> Result<i64, HostFailure> {
    system_time_millis(SystemTime::now())
}
fn system_time_millis(time: SystemTime) -> Result<i64, HostFailure> {
    let milliseconds = match time.duration_since(UNIX_EPOCH) {
        Ok(duration) => i128::try_from(duration.as_millis()),
        Err(error) => {
            // Millisecond timestamps are floored, including before the epoch.
            let nanos = error.duration().as_nanos();
            i128::try_from(nanos.div_ceil(1_000_000)).map(|value| -value)
        }
    }
    .map_err(|_| HostFailure::Business("system timestamp is out of int range".into()))?;
    i64::try_from(milliseconds)
        .map_err(|_| HostFailure::Business("system timestamp is out of int range".into()))
}
pub(crate) fn monotonic_millis() -> Result<u64, HostFailure> {
    let origin = MONOTONIC_ORIGIN.get_or_init(Instant::now);
    u64::try_from(origin.elapsed().as_millis())
        .map_err(|_| HostFailure::Diagnostic("monotonic timestamp overflow".into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    #[test]
    fn epoch_and_pre_epoch_timestamp_rounding_are_explicit() {
        assert_eq!(system_time_millis(UNIX_EPOCH), Ok(0));
        assert_eq!(
            system_time_millis(UNIX_EPOCH + Duration::from_millis(7)),
            Ok(7)
        );
        assert_eq!(
            system_time_millis(UNIX_EPOCH - Duration::from_nanos(100)),
            Ok(-1)
        );
        assert_eq!(
            system_time_millis(UNIX_EPOCH - Duration::from_millis(7)),
            Ok(-7)
        );
    }
}
