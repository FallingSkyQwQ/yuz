//! Explicit command execution. Never inserts a shell or changes global state.
use super::HostFailure;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessOutput {
    pub code: Option<i32>,
    pub success: bool,
    pub stdout: String,
    pub stderr: String,
}
type ReaderResult = Result<Vec<u8>, HostFailure>;
type Reader = std::thread::JoinHandle<ReaderResult>;

/// Capture owns a single child and every reader. On any failure, terminate/reap
/// precedes joining still-blocked pipe readers. No command restart or replay.
struct Capture {
    child: std::process::Child,
    reaped: bool,
    stdout: Option<Reader>,
    stderr: Option<Reader>,
}
impl Capture {
    fn terminate(&mut self) -> Result<(), HostFailure> {
        if self.reaped {
            return Ok(());
        }
        if let Ok(Some(_)) = self.child.try_wait() {
            self.reaped = true;
            return Ok(());
        }
        let kill = self.child.kill();
        // A kill race with normal exit is resolved by wait, not another spawn.
        match self.child.wait() {
            Ok(_) => {
                self.reaped = true;
                Ok(())
            }
            Err(error) => Err(HostFailure::Diagnostic(match kill {
                Ok(()) => format!("could not reap failed process: {error}"),
                Err(kill) => format!("could not terminate/reap process: {kill}; {error}"),
            })),
        }
    }
    fn fail(&mut self, mut primary: HostFailure) -> HostFailure {
        if let Err(error) = self.terminate() {
            primary = combine(primary, error, "process cleanup");
        }
        for reader in [&mut self.stdout, &mut self.stderr] {
            if let Some(reader) = reader.take() {
                if let Err(error) = join_reader(reader) {
                    primary = combine(primary, error, "pipe cleanup");
                }
            }
        }
        primary
    }
    fn collect(&mut self) -> Result<(std::process::ExitStatus, Vec<u8>, Vec<u8>), HostFailure> {
        let mut status = None;
        let mut stdout = None;
        let mut stderr = None;
        loop {
            if self
                .stdout
                .as_ref()
                .is_some_and(|reader| reader.is_finished())
            {
                stdout = Some(join_reader(
                    self.stdout.take().expect("finished stdout reader"),
                )?);
            }
            if self
                .stderr
                .as_ref()
                .is_some_and(|reader| reader.is_finished())
            {
                stderr = Some(join_reader(
                    self.stderr.take().expect("finished stderr reader"),
                )?);
            }
            if status.is_none() {
                status = self.child.try_wait().map_err(HostFailure::io)?;
                if status.is_some() {
                    self.reaped = true;
                }
            }
            if status.is_some() && stdout.is_some() && stderr.is_some() {
                return Ok((
                    status.take().expect("reaped process status"),
                    stdout.take().expect("captured stdout"),
                    stderr.take().expect("captured stderr"),
                ));
            }
            // This services pipe completion, not a language cancellation poll,
            // instruction quota, task scheduler, or blocking-I/O isolation ABI.
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    }
}
impl Drop for Capture {
    fn drop(&mut self) {
        // Explicit failure handling reports cleanup errors. This is a final
        // best-effort panic/unwind guard; never detach a started pipe reader.
        if !self.reaped {
            let _ = self.terminate();
        }
        if let Some(reader) = self.stdout.take() {
            let _ = reader.join();
        }
        if let Some(reader) = self.stderr.take() {
            let _ = reader.join();
        }
    }
}
fn join_reader(reader: Reader) -> ReaderResult {
    reader.join().unwrap_or_else(|_| {
        Err(HostFailure::Diagnostic(
            "process pipe reader panicked".into(),
        ))
    })
}
fn start_reader(mut pipe: impl std::io::Read + Send + 'static) -> Result<Reader, HostFailure> {
    std::thread::Builder::new()
        .spawn(move || super::io::read_all(&mut pipe))
        .map_err(|error| {
            HostFailure::Diagnostic(format!("could not start process pipe reader: {error}"))
        })
}
fn combine(primary: HostFailure, secondary: HostFailure, context: &str) -> HostFailure {
    let diagnostic = matches!(&primary, HostFailure::Diagnostic(_))
        || matches!(&secondary, HostFailure::Diagnostic(_));
    let primary = match primary {
        HostFailure::Business(message) | HostFailure::Diagnostic(message) => message,
    };
    let secondary = match secondary {
        HostFailure::Business(message) | HostFailure::Diagnostic(message) => message,
    };
    let message = format!("{primary}; {context}: {secondary}");
    if diagnostic {
        HostFailure::Diagnostic(message)
    } else {
        HostFailure::Business(message)
    }
}
pub(crate) fn run(
    program: &str,
    args: &[impl AsRef<std::ffi::OsStr>],
) -> Result<ProcessOutput, HostFailure> {
    let mut command = std::process::Command::new(program);
    command
        .args(args)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped());
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        const CREATE_NO_WINDOW: u32 = 0x0800_0000;
        command.creation_flags(CREATE_NO_WINDOW);
    }
    let child = command.spawn().map_err(HostFailure::io)?;
    let mut capture = Capture {
        child,
        reaped: false,
        stdout: None,
        stderr: None,
    };
    let stdout = capture.child.stdout.take().ok_or_else(|| {
        capture.fail(HostFailure::Diagnostic(
            "missing process stdout pipe".into(),
        ))
    })?;
    let stderr = capture.child.stderr.take().ok_or_else(|| {
        capture.fail(HostFailure::Diagnostic(
            "missing process stderr pipe".into(),
        ))
    })?;
    let stdout_reader = start_reader(stdout).map_err(|error| capture.fail(error))?;
    capture.stdout = Some(stdout_reader);
    let stderr_reader = start_reader(stderr).map_err(|error| capture.fail(error))?;
    capture.stderr = Some(stderr_reader);
    let (status, stdout, stderr) = capture.collect().map_err(|error| capture.fail(error))?;
    // Decode only after normal child completion, preserving its side effects.
    // Both pipes have been joined and the child reaped before encoding Error.
    Ok(ProcessOutput {
        code: status.code(),
        success: status.success(),
        stdout: decode(stdout, "stdout")?,
        stderr: decode(stderr, "stderr")?,
    })
}
fn decode(bytes: Vec<u8>, stream: &str) -> Result<String, HostFailure> {
    String::from_utf8(bytes)
        .map_err(|_| HostFailure::Business(format!("process {stream} is not valid UTF-8")))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn secondary_diagnostics_are_not_swallowed_by_business_failure() {
        assert!(
            matches!(combine(HostFailure::Business("read failure".into()),HostFailure::Diagnostic("reap failure".into()),"cleanup"),HostFailure::Diagnostic(message) if message.contains("read failure") && message.contains("reap failure"))
        );
    }
    #[test]
    fn reader_allocation_error_is_joined_and_not_replayed() {
        use std::sync::{
            Arc,
            atomic::{AtomicUsize, Ordering},
        };
        struct FailingReader {
            reads: Arc<AtomicUsize>,
            drops: Arc<AtomicUsize>,
        }
        impl std::io::Read for FailingReader {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                self.reads.fetch_add(1, Ordering::Relaxed);
                Err(std::io::ErrorKind::OutOfMemory.into())
            }
        }
        impl Drop for FailingReader {
            fn drop(&mut self) {
                self.drops.fetch_add(1, Ordering::Relaxed);
            }
        }
        let reads = Arc::new(AtomicUsize::new(0));
        let drops = Arc::new(AtomicUsize::new(0));
        let reader = start_reader(FailingReader {
            reads: reads.clone(),
            drops: drops.clone(),
        })
        .unwrap();
        assert!(matches!(
            join_reader(reader),
            Err(HostFailure::Diagnostic(_))
        ));
        assert_eq!(reads.load(Ordering::Relaxed), 1);
        assert_eq!(drops.load(Ordering::Relaxed), 1);
    }
    #[test]
    fn output_decoding_is_strict_and_preserves_empty_and_nul() {
        assert_eq!(decode(Vec::new(), "stdout"), Ok(String::new()));
        assert_eq!(
            decode("猫\0".as_bytes().to_vec(), "stderr"),
            Ok("猫\0".into())
        );
        assert!(matches!(
            decode(vec![0xff], "stdout"),
            Err(HostFailure::Business(_))
        ));
    }
}
