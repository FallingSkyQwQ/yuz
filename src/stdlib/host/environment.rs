//! Read-only process environment. Never mutates shared global environment state.
use super::HostFailure;

pub(crate) fn get(key: &str) -> Result<Option<String>, HostFailure> {
    if key.is_empty() || (key.contains('=') || key.contains('\0')) {
        return Err(HostFailure::Business(
            "invalid environment variable name".into(),
        ));
    }
    match std::env::var(key) {
        Ok(value) => Ok(Some(value)),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(std::env::VarError::NotUnicode(_)) => Err(HostFailure::Business(
            "environment value is not valid Unicode".into(),
        )),
    }
}
pub(crate) fn args() -> Result<Vec<String>, HostFailure> {
    let mut args = Vec::new();
    for arg in std::env::args_os() {
        let arg = arg
            .into_string()
            .map_err(|_| HostFailure::Business("process argument is not valid Unicode".into()))?;
        args.try_reserve(1).map_err(HostFailure::allocation)?;
        args.push(arg);
    }
    Ok(args)
}
pub(crate) fn cwd() -> Result<String, HostFailure> {
    std::env::current_dir()
        .map_err(HostFailure::io)?
        .into_os_string()
        .into_string()
        .map_err(|_| HostFailure::Business("working directory is not valid Unicode".into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn invalid_keys_do_not_reach_platform_environment_apis() {
        for key in ["", "a=b", "a\0b"] {
            assert!(get(key).is_err());
        }
    }
}
