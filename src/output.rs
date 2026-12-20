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

const REALTIME_SCRATCH_LIMIT: usize = 64 * 1024;

fn write_limited(
    text: &mut String,
    remaining: &mut Option<usize>,
    stream: OutputStream,
    failure: &mut Option<OutputError>,
    value: &str,
) -> fmt::Result {
    if let Some(limit) = *remaining
        && value.len() > limit
    {
        *failure = Some(OutputError::Limit { stream });
        return Err(fmt::Error);
    }
    if text.try_reserve(value.len()).is_err() {
        *failure = Some(OutputError::Allocation { stream });
        return Err(fmt::Error);
    }
    text.push_str(value);
    if let Some(limit) = remaining {
        *limit -= value.len();
    }
    Ok(())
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
        write_limited(
            &mut self.text,
            &mut self.remaining,
            self.stream,
            &mut self.failure,
            text,
        )
    }
}

struct DirectBuffer<'a> {
    text: &'a mut String,
    stream: OutputStream,
    remaining: Option<usize>,
    failure: Option<OutputError>,
}
impl fmt::Write for DirectBuffer<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        write_limited(
            &mut *self.text,
            &mut self.remaining,
            self.stream,
            &mut self.failure,
            text,
        )
    }
}

#[derive(Debug, Default)]
pub(crate) struct OutputState {
    stdout: String,
    stderr: String,
    stdout_bytes: usize,
    stderr_bytes: usize,
    scratch: String,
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
    fn recycle_scratch(&mut self, mut text: String) {
        text.clear();
        if text.capacity() <= REALTIME_SCRATCH_LIMIT {
            self.scratch = text;
        }
    }
    /// Formats one complete call with fallible writes before committing it, so
    /// a limit failure emits no prefix of that call. Buffered output commits in
    /// place and truncates on failure; realtime output uses a bounded reusable
    /// scratch buffer because it cannot retract process bytes.
    pub(crate) fn write_display(
        &mut self,
        stream: OutputStream,
        value: &(impl fmt::Display + ?Sized),
        newline: bool,
        limit: Option<usize>,
    ) -> Result<(), OutputError> {
        let used = self.used(stream);
        let remaining = limit.map(|limit| limit.saturating_sub(used));
        if realtime_output_active() {
            let mut buffer = LimitedBuffer::new(stream, remaining);
            buffer.text = std::mem::take(&mut self.scratch);
            if fmt::write(&mut buffer, format_args!("{value}")).is_err() {
                let failure = buffer
                    .failure
                    .take()
                    .unwrap_or(OutputError::Format { stream });
                self.recycle_scratch(buffer.text);
                return Err(failure);
            }
            if newline && fmt::Write::write_str(&mut buffer, "\n").is_err() {
                let failure = buffer
                    .failure
                    .take()
                    .unwrap_or(OutputError::Format { stream });
                self.recycle_scratch(buffer.text);
                return Err(failure);
            }
            let text = std::mem::take(&mut buffer.text);
            let total = match used.checked_add(text.len()) {
                Some(total) => total,
                None => {
                    self.recycle_scratch(text);
                    return Err(OutputError::Limit { stream });
                }
            };
            if limit.is_some_and(|limit| total > limit) {
                self.recycle_scratch(text);
                return Err(OutputError::Limit { stream });
            }
            if let Err(error) = process_stream(stream, &text) {
                self.recycle_scratch(text);
                return Err(error);
            }
            self.set_used(stream, total);
            self.recycle_scratch(text);
            return Ok(());
        }
        let original_len;
        let added;
        {
            let target = match stream {
                OutputStream::Stdout => &mut self.stdout,
                OutputStream::Stderr => &mut self.stderr,
            };
            original_len = target.len();
            let mut buffer = DirectBuffer {
                text: target,
                stream,
                remaining,
                failure: None,
            };
            let mut result = fmt::write(&mut buffer, format_args!("{value}"));
            if result.is_ok() && newline {
                result = fmt::Write::write_str(&mut buffer, "\n");
            }
            if result.is_err() {
                let failure = buffer
                    .failure
                    .take()
                    .unwrap_or(OutputError::Format { stream });
                buffer.text.truncate(original_len);
                return Err(failure);
            }
            added = buffer.text.len() - original_len;
        }
        let total = match used.checked_add(added) {
            Some(total) => total,
            None => {
                self.truncate_stream(stream, original_len);
                return Err(OutputError::Limit { stream });
            }
        };
        if limit.is_some_and(|limit| total > limit) {
            self.truncate_stream(stream, original_len);
            return Err(OutputError::Limit { stream });
        }
        self.set_used(stream, total);
        Ok(())
    }
    fn truncate_stream(&mut self, stream: OutputStream, len: usize) {
        match stream {
            OutputStream::Stdout => self.stdout.truncate(len),
            OutputStream::Stderr => self.stderr.truncate(len),
        }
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
