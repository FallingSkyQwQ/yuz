//! Shared stdout/stderr capture and thread-local realtime process output.
//! VM and reference execution use the same writer so formatting, limits, and
//! ordering cannot drift between execution paths.
use std::{
    cell::Cell,
    fmt,
    io::{self, Write},
};

thread_local! {
    static REALTIME_OUTPUT: Cell<bool> = const { Cell::new(false) };
}

/// Restores the previous thread-local realtime-output setting on drop,
/// including unwinding paths.
pub struct RealtimeOutputGuard {
    previous: bool,
}
impl Drop for RealtimeOutputGuard {
    fn drop(&mut self) {
        REALTIME_OUTPUT.with(|flag| flag.set(self.previous));
    }
}

/// Streams `std.io` output directly to the process while this guard lives.
pub fn install_realtime_output() -> RealtimeOutputGuard {
    let previous = REALTIME_OUTPUT.with(|flag| flag.replace(true));
    RealtimeOutputGuard { previous }
}

pub fn realtime_output_active() -> bool {
    REALTIME_OUTPUT.with(|flag| flag.get())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OutputStream {
    Stdout,
    Stderr,
}
impl OutputStream {
    fn name(self) -> &'static str {
        match self {
            Self::Stdout => "stdout",
            Self::Stderr => "stderr",
        }
    }
}

#[derive(Debug)]
pub(crate) enum OutputError {
    Limit {
        stream: OutputStream,
    },
    Allocation {
        stream: OutputStream,
    },
    Format {
        stream: OutputStream,
    },
    Write {
        stream: OutputStream,
        error: io::Error,
    },
    Flush {
        stream: OutputStream,
        error: io::Error,
    },
}
impl OutputError {
    pub(crate) fn message(&self) -> String {
        match self {
            Self::Limit { stream } | Self::Allocation { stream } => {
                format!(
                    "{} exceeds configured output limit or allocation failed",
                    stream.name()
                )
            }
            Self::Format { stream } => format!("failed to format {} output", stream.name()),
            Self::Write { stream, error } => format!("failed to write {}: {error}", stream.name()),
            Self::Flush { stream, error } => {
                format!("failed to flush {}: {error}", stream.name())
            }
        }
    }
}

struct LimitedBuffer {
    text: String,
    stream: OutputStream,
    remaining: Option<usize>,
    failure: Option<OutputError>,
}
impl LimitedBuffer {
    fn new(stream: OutputStream, remaining: Option<usize>) -> Self {
        Self {
            text: String::new(),
            stream,
            remaining,
            failure: None,
        }
    }
}
impl fmt::Write for LimitedBuffer {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        if let Some(remaining) = self.remaining
            && text.len() > remaining
        {
            self.failure = Some(OutputError::Limit {
                stream: self.stream,
            });
            return Err(fmt::Error);
        }
        if self.text.try_reserve(text.len()).is_err() {
            self.failure = Some(OutputError::Allocation {
                stream: self.stream,
            });
            return Err(fmt::Error);
        }
        self.text.push_str(text);
        if let Some(remaining) = &mut self.remaining {
            *remaining -= text.len();
        }
        Ok(())
    }
}

#[derive(Debug, Default)]
pub(crate) struct OutputState {
    stdout: String,
    stderr: String,
    stdout_bytes: usize,
    stderr_bytes: usize,
}
impl OutputState {
    pub(crate) fn new() -> Self {
        Self::default()
    }
    fn used(&self, stream: OutputStream) -> usize {
        match stream {
            OutputStream::Stdout => self.stdout_bytes,
            OutputStream::Stderr => self.stderr_bytes,
        }
    }
    fn set_used(&mut self, stream: OutputStream, bytes: usize) {
        match stream {
            OutputStream::Stdout => self.stdout_bytes = bytes,
            OutputStream::Stderr => self.stderr_bytes = bytes,
        }
    }
    /// Formats one complete call into a temporary fallible buffer before
    /// committing it, so a limit failure emits no prefix of that call.
    pub(crate) fn write_display(
        &mut self,
        stream: OutputStream,
        value: &(impl fmt::Display + ?Sized),
        newline: bool,
        limit: Option<usize>,
    ) -> Result<(), OutputError> {
        let used = self.used(stream);
        let remaining = limit.map(|limit| limit.saturating_sub(used));
        let mut buffer = LimitedBuffer::new(stream, remaining);
        if fmt::write(&mut buffer, format_args!("{value}")).is_err() {
            return Err(buffer
                .failure
                .take()
                .unwrap_or(OutputError::Format { stream }));
        }
        if newline && fmt::Write::write_str(&mut buffer, "\n").is_err() {
            return Err(buffer
                .failure
                .take()
                .unwrap_or(OutputError::Format { stream }));
        }
        let text = buffer.text;
        let total = used
            .checked_add(text.len())
            .ok_or(OutputError::Limit { stream })?;
        if limit.is_some_and(|limit| total > limit) {
            return Err(OutputError::Limit { stream });
        }
        if realtime_output_active() {
            process_stream(stream, &text)?;
        } else {
            let target = match stream {
                OutputStream::Stdout => &mut self.stdout,
                OutputStream::Stderr => &mut self.stderr,
            };
            target
                .try_reserve(text.len())
                .map_err(|_| OutputError::Allocation { stream })?;
            target.push_str(&text);
        }
        self.set_used(stream, total);
        Ok(())
    }
    pub(crate) fn flush(&mut self) -> Result<(), OutputError> {
        if !realtime_output_active() {
            return Ok(());
        }
        let mut failure = None;
        for stream in [OutputStream::Stdout, OutputStream::Stderr] {
            if let Err(error) = flush_stream(stream)
                && failure.is_none()
            {
                failure = Some(error);
            }
        }
        if let Some(error) = failure {
            Err(error)
        } else {
            Ok(())
        }
    }
    pub(crate) fn take_stdout(&mut self) -> String {
        self.stdout_bytes = 0;
        std::mem::take(&mut self.stdout)
    }
    pub(crate) fn take_stderr(&mut self) -> String {
        self.stderr_bytes = 0;
        std::mem::take(&mut self.stderr)
    }
}

fn write_retry(writer: &mut impl Write, mut bytes: &[u8]) -> io::Result<()> {
    while !bytes.is_empty() {
        match writer.write(bytes) {
            Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
            Ok(count) if count <= bytes.len() => bytes = &bytes[count..],
            Ok(_) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "host writer returned an invalid byte count",
                ));
            }
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn process_stream(stream: OutputStream, text: &str) -> Result<(), OutputError> {
    let bytes = text.as_bytes();
    match stream {
        OutputStream::Stdout => {
            let stdout = io::stdout();
            let mut handle = stdout.lock();
            write_retry(&mut handle, bytes)
                .map_err(|error| OutputError::Write { stream, error })?;
            handle
                .flush()
                .map_err(|error| OutputError::Flush { stream, error })
        }
        OutputStream::Stderr => {
            let stderr = io::stderr();
            let mut handle = stderr.lock();
            write_retry(&mut handle, bytes)
                .map_err(|error| OutputError::Write { stream, error })?;
            handle
                .flush()
                .map_err(|error| OutputError::Flush { stream, error })
        }
    }
}

fn flush_stream(stream: OutputStream) -> Result<(), OutputError> {
    let result = match stream {
        OutputStream::Stdout => {
            let stdout = io::stdout();
            let mut handle = stdout.lock();
            handle.flush()
        }
        OutputStream::Stderr => {
            let stderr = io::stderr();
            let mut handle = stderr.lock();
            handle.flush()
        }
    };
    result.map_err(|error| OutputError::Flush { stream, error })
}
