//! Standard input helpers shared by VM and reference execution.
use super::{HostFailure, io};
use std::io::BufRead;

fn read_until_newline(reader: &mut impl BufRead) -> Result<Option<Vec<u8>>, HostFailure> {
    let mut bytes = Vec::new();
    loop {
        let (take, done) = loop {
            match reader.fill_buf() {
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(HostFailure::io(error)),
                Ok(available) if available.is_empty() => {
                    return if bytes.is_empty() {
                        Ok(None)
                    } else {
                        Ok(Some(bytes))
                    };
                }
                Ok(available) => {
                    let newline = available.iter().position(|&byte| byte == b'\n');
                    let take = newline.map_or(available.len(), |index| index + 1);
                    bytes.try_reserve(take).map_err(HostFailure::allocation)?;
                    bytes.extend_from_slice(&available[..take]);
                    break (take, newline.is_some());
                }
            }
        };
        reader.consume(take);
        if done {
            return Ok(Some(bytes));
        }
    }
}

/// Reads one line from the process-wide stdin buffer. The trailing `\n` and
/// an immediately preceding `\r` are removed; clean EOF before any byte is
/// `None`. Invalid UTF-8 and I/O failures are catchable business errors.
pub(crate) fn read_line() -> Result<Option<String>, HostFailure> {
    let stdin = std::io::stdin();
    let mut reader = stdin.lock();
    let Some(mut line) = read_until_newline(&mut reader)? else {
        return Ok(None);
    };
    if line.last() == Some(&b'\n') {
        line.pop();
        if line.last() == Some(&b'\r') {
            line.pop();
        }
    }
    String::from_utf8(line)
        .map(Some)
        .map_err(|_| HostFailure::Business("stream did not contain valid UTF-8".into()))
}

/// Reads all remaining stdin bytes from the same process-wide buffered handle.
pub(crate) fn read_text() -> Result<String, HostFailure> {
    let stdin = std::io::stdin();
    let mut reader = stdin.lock();
    let bytes = io::read_all(&mut reader)?;
    String::from_utf8(bytes)
        .map_err(|_| HostFailure::Business("stream did not contain valid UTF-8".into()))
}
