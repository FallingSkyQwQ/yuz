//! Fallible host byte/string buffers. No artificial content or work quota.
use super::HostFailure;
use std::io::{Read, Write};

pub(crate) fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), HostFailure> {
    values
        .try_reserve(additional)
        .map_err(HostFailure::allocation)
}
pub(crate) fn copy_bytes(bytes: &[u8]) -> Result<Vec<u8>, HostFailure> {
    let mut result = Vec::new();
    reserve(&mut result, bytes.len())?;
    result.extend_from_slice(bytes);
    Ok(result)
}
pub(crate) fn copy_text(text: &str) -> Result<String, HostFailure> {
    // Input already is UTF-8; fallible reserve precedes its one copy.
    let mut result = String::new();
    result
        .try_reserve(text.len())
        .map_err(HostFailure::allocation)?;
    result.push_str(text);
    Ok(result)
}
pub(crate) fn read_all(reader: &mut impl Read) -> Result<Vec<u8>, HostFailure> {
    read_all_with(reader, reserve)
}
fn read_all_with(
    reader: &mut impl Read,
    mut reserve: impl FnMut(&mut Vec<u8>, usize) -> Result<(), HostFailure>,
) -> Result<Vec<u8>, HostFailure> {
    let mut bytes = Vec::new();
    let mut buffer = [0u8; 8192];
    loop {
        let count = match reader.read(&mut buffer) {
            Ok(0) => return Ok(bytes),
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(HostFailure::io(error)),
        };
        if count > buffer.len() {
            return Err(HostFailure::Diagnostic(
                "host reader returned an invalid byte count".into(),
            ));
        }
        reserve(&mut bytes, count)?;
        // No reader restart/replay if allocation fails after bytes were read.
        bytes.extend_from_slice(&buffer[..count]);
    }
}
pub(crate) fn write_all(writer: &mut impl Write, mut bytes: &[u8]) -> Result<(), HostFailure> {
    while !bytes.is_empty() {
        match writer.write(bytes) {
            Ok(0) => return Err(HostFailure::io(std::io::ErrorKind::WriteZero.into())),
            Ok(count) if count <= bytes.len() => bytes = &bytes[count..],
            Ok(_) => {
                return Err(HostFailure::Diagnostic(
                    "host writer returned an invalid byte count".into(),
                ));
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(HostFailure::io(error)),
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    struct Reader {
        calls: usize,
        fail_after: Option<usize>,
    }
    impl Read for Reader {
        fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
            self.calls += 1;
            if self.fail_after == Some(self.calls) {
                return Err(std::io::ErrorKind::PermissionDenied.into());
            }
            if self.calls > 2 {
                return Ok(0);
            }
            buffer[0] = self.calls as u8;
            Ok(1)
        }
    }
    #[test]
    fn allocation_failure_does_not_restart_or_read_again() {
        let mut reader = Reader {
            calls: 0,
            fail_after: None,
        };
        let mut reservations = 0;
        let error = read_all_with(&mut reader, |bytes, additional| {
            reservations += 1;
            if reservations == 2 {
                return Err(HostFailure::Diagnostic(
                    "injected allocation failure".into(),
                ));
            }
            reserve(bytes, additional)
        })
        .unwrap_err();
        assert!(matches!(error, HostFailure::Diagnostic(_)));
        assert_eq!(reader.calls, 2);
        assert_eq!(reservations, 2);
    }
    #[test]
    fn io_failure_is_not_replayed_and_empty_reads_allocate_nothing() {
        let mut reader = Reader {
            calls: 0,
            fail_after: Some(2),
        };
        assert!(matches!(
            read_all(&mut reader),
            Err(HostFailure::Business(_))
        ));
        assert_eq!(reader.calls, 2);
        let mut empty = std::io::empty();
        let bytes =
            read_all_with(&mut empty, |_, _| panic!("empty input must not reserve")).unwrap();
        assert!(bytes.is_empty());
        assert_eq!(bytes.capacity(), 0);
        assert_eq!(copy_text("猫\0").unwrap(), "猫\0");
    }
    struct Writer {
        written: Vec<u8>,
        calls: usize,
        fail: bool,
    }
    impl Write for Writer {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.calls += 1;
            if self.calls == 1 {
                return Err(std::io::ErrorKind::Interrupted.into());
            }
            if self.fail && self.calls == 3 {
                return Err(std::io::ErrorKind::BrokenPipe.into());
            }
            self.written.push(bytes[0]);
            Ok(1)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    #[test]
    fn partial_write_resumes_at_offset_and_failure_never_replays_prefix() {
        let mut writer = Writer {
            written: Vec::new(),
            calls: 0,
            fail: false,
        };
        write_all(&mut writer, &[1, 2, 3]).unwrap();
        assert_eq!(writer.written, vec![1, 2, 3]);
        let mut writer = Writer {
            written: Vec::new(),
            calls: 0,
            fail: true,
        };
        assert!(matches!(
            write_all(&mut writer, &[1, 2, 3]),
            Err(HostFailure::Business(_))
        ));
        assert_eq!(writer.written, vec![1]);
        assert_eq!(writer.calls, 3);
        struct Zero;
        impl Write for Zero {
            fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
                Ok(0)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        assert!(write_all(&mut Zero, &[1]).is_err());
    }
}

#[cfg(test)]
mod malformed_io_tests {
    use super::*;
    #[test]
    fn a_bad_host_implementation_cannot_panic_the_buffer_slice() {
        struct BadRead;
        impl Read for BadRead {
            fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
                Ok(buffer.len() + 1)
            }
        }
        struct BadWrite;
        impl Write for BadWrite {
            fn write(&mut self, buffer: &[u8]) -> std::io::Result<usize> {
                Ok(buffer.len() + 1)
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        assert!(matches!(
            read_all(&mut BadRead),
            Err(HostFailure::Diagnostic(_))
        ));
        assert!(matches!(
            write_all(&mut BadWrite, &[1]),
            Err(HostFailure::Diagnostic(_))
        ));
    }
}
