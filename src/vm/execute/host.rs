//! Real VM-to-host helper bridge. Never calls the AST/reference evaluator.
//! This synchronous bridge does not claim task cancellation or I/O isolation.
use super::*;
use crate::output::{OutputState, OutputStream};
use crate::stdlib::{
    HostCall,
    host::{self, HostFailure},
};

pub(super) enum HostOutcome {
    Value(Value),
    Throw(Value),
}
impl Budget {
    pub(super) fn host_call(
        &mut self,
        call: HostCall,
        args: &[Value],
        result: &ValueType,
        span: Span,
        output: &mut OutputState,
    ) -> Result<HostOutcome, Diagnostic> {
        match self.host_value(call, args, result, span, output) {
            Ok(value) => Ok(HostOutcome::Value(value)),
            Err(HostFailure::Business(message)) => {
                let Value::String(message) = self.owned_string(message, span)? else {
                    unreachable!()
                };
                Ok(HostOutcome::Throw(Value::Error(message)))
            }
            Err(HostFailure::Diagnostic(message)) => Err(error(message, span)),
        }
    }
    fn host_value(
        &mut self,
        call: HostCall,
        args: &[Value],
        result: &ValueType,
        span: Span,
        output: &mut OutputState,
    ) -> Result<Value, HostFailure> {
        let string = |index: usize| -> Result<&str, HostFailure> {
            match args.get(index) {
                Some(Value::String(s)) => Ok(s.as_ref().as_ref()),
                _ => Err(HostFailure::Diagnostic(
                    "host requires string argument".into(),
                )),
            }
        };
        let bridge = |d: Diagnostic| HostFailure::Diagnostic(d.message);
        let int = |value: u64, bits: u8, signed: bool| Value::Int {
            value,
            bits,
            signed,
        };
        use HostCall::*;
        if args.iter().any(|value| matches!(value, Value::Place(_))) {
            return Err(HostFailure::Diagnostic(
                "host call requires values, not reference/location handles".into(),
            ));
        }
        Ok(match call {
            ReadBytes => {
                let bytes = host::fs::read_bytes(string(0)?)?;
                let scratch = self.scratch(bytes.capacity(), span).map_err(bridge)?;
                let (mut values, receipt) = self.values(bytes.len(), span).map_err(bridge)?;
                values.extend(bytes.iter().map(|b| int(u64::from(*b), 8, false)));
                drop(bytes);
                drop(scratch);
                self.list(
                    Rc::new(HeapStorage {
                        data: RefCell::new(values),
                        _receipt: receipt,
                    }),
                    span,
                )
                .map_err(bridge)?
            }
            WriteText => {
                host::fs::write_text(string(0)?, string(1)?)?;
                Value::Unit
            }
            WriteBytes => {
                let value = args
                    .get(1)
                    .ok_or_else(|| HostFailure::Diagnostic("missing byte view".into()))?;
                let (storage, start, len) = collection(value).ok_or_else(|| {
                    HostFailure::Diagnostic("writeBytes requires byte View".into())
                })?;
                let data = storage
                    .try_borrow()
                    .map_err(|_| HostFailure::Diagnostic("byte backing is borrowed".into()))?;
                let end = start
                    .checked_add(len)
                    .ok_or_else(|| HostFailure::Diagnostic("byte view offset overflow".into()))?;
                let source = data
                    .get(start..end)
                    .ok_or_else(|| HostFailure::Diagnostic("invalid byte view range".into()))?;
                let mut scratch = self.scratch(len, span).map_err(bridge)?;
                let mut bytes = Vec::new();
                bytes
                    .try_reserve_exact(len)
                    .map_err(HostFailure::allocation)?;
                scratch.resize(bytes.capacity(), span).map_err(bridge)?;
                for v in source {
                    let Value::Int {
                        value,
                        bits: 8,
                        signed: false,
                    } = v
                    else {
                        return Err(HostFailure::Diagnostic(
                            "writeBytes requires uint8 elements".into(),
                        ));
                    };
                    let byte = u8::try_from(*value)
                        .map_err(|_| HostFailure::Diagnostic("invalid represented byte".into()))?;
                    bytes.push(byte);
                }
                // Call once: failures cannot replay a partial write.
                host::fs::write_bytes(string(0)?, &bytes)?;
                Value::Unit
            }
            CreateDir => {
                host::fs::create_dir(string(0)?)?;
                Value::Unit
            }
            CreateDirAll => {
                host::fs::create_dir_all(string(0)?)?;
                Value::Unit
            }
            RemoveFile => {
                host::fs::remove_file(string(0)?)?;
                Value::Unit
            }
            RemoveDir => {
                host::fs::remove_dir(string(0)?)?;
                Value::Unit
            }
            ReadDir => self
                .string_list(host::fs::read_dir(string(0)?)?, span)
                .map_err(bridge)?,
            ParseInt8 | ParseInt16 | ParseInt32 | ParseInt64 => {
                let bits = match call {
                    ParseInt8 => 8,
                    ParseInt16 => 16,
                    ParseInt32 => 32,
                    _ => 64,
                };
                let value = host::number::parse_int(string(0)?, bits)?;
                let raw = value as u64;
                let mask = if bits == 64 {
                    u64::MAX
                } else {
                    (1u64 << bits) - 1
                };
                int(raw & mask, bits, true)
            }
            ParseUInt8 | ParseUInt16 | ParseUInt32 | ParseUInt64 => {
                let bits = match call {
                    ParseUInt8 => 8,
                    ParseUInt16 => 16,
                    ParseUInt32 => 32,
                    _ => 64,
                };
                int(host::number::parse_uint(string(0)?, bits)?, bits, false)
            }
            ParseFloat32 => Value::Float32(host::number::parse_float32(string(0)?)?),
            ParseFloat64 => Value::Float64(host::number::parse_float(string(0)?)?),
            FormatNumber => {
                let text = match args.first() {
                    Some(Value::Int {
                        value,
                        bits,
                        signed: true,
                    }) => host::number::format_int(signed_value(*value, *bits))?,
                    Some(Value::Int {
                        value,
                        signed: false,
                        ..
                    }) => host::number::format_uint(*value)?,
                    Some(Value::Float32(value)) => host::number::format_float32(*value)?,
                    Some(Value::Float64(value)) => host::number::format_float(*value)?,
                    _ => {
                        return Err(HostFailure::Diagnostic(
                            "format requires numeric input".into(),
                        ));
                    }
                };
                self.owned_string(text, span).map_err(bridge)?
            }
            EnvGet => match host::environment::get(string(0)?)? {
                Some(text) => self.owned_string(text, span).map_err(bridge)?,
                None => Value::Null,
            },
            EnvArgs => self
                .string_list(host::environment::args()?, span)
                .map_err(bridge)?,
            EnvCwd => self
                .owned_string(host::environment::cwd()?, span)
                .map_err(bridge)?,
            UnixMillis => int(host::time::unix_millis()? as u64, 64, true),
            MonotonicMillis => int(host::time::monotonic_millis()?, 64, false),
            ProcessRun => {
                let value = args
                    .get(1)
                    .ok_or_else(|| HostFailure::Diagnostic("missing process args".into()))?;
                let (storage, start, len) = collection(value).ok_or_else(|| {
                    HostFailure::Diagnostic("process requires string View".into())
                })?;
                let data = storage.try_borrow().map_err(|_| {
                    HostFailure::Diagnostic("process args backing is borrowed".into())
                })?;
                let end = start
                    .checked_add(len)
                    .ok_or_else(|| HostFailure::Diagnostic("process args range overflow".into()))?;
                let source = data
                    .get(start..end)
                    .ok_or_else(|| HostFailure::Diagnostic("invalid process args range".into()))?;
                let bytes = len
                    .checked_mul(size_of::<&str>())
                    .ok_or_else(|| HostFailure::Diagnostic("process args size overflow".into()))?;
                let mut scratch = self.scratch(bytes, span).map_err(bridge)?;
                let mut strings: Vec<&str> = Vec::new();
                strings
                    .try_reserve_exact(len)
                    .map_err(HostFailure::allocation)?;
                scratch
                    .resize(
                        strings
                            .capacity()
                            .checked_mul(size_of::<&str>())
                            .ok_or_else(|| {
                                HostFailure::Diagnostic("process args size overflow".into())
                            })?,
                        span,
                    )
                    .map_err(bridge)?;
                for value in source {
                    let Value::String(s) = value else {
                        return Err(HostFailure::Diagnostic(
                            "process requires string args".into(),
                        ));
                    };
                    strings.push(s.as_ref().as_ref());
                }
                let output = host::process::run(string(0)?, &strings)?;
                drop(strings);
                drop(scratch);
                drop(data);
                let (mut values, receipt) = self.field_values(4, span).map_err(bridge)?;
                values.push(
                    output
                        .code
                        .map_or(Value::Null, |code| int(i64::from(code) as u64, 64, true)),
                );
                values.push(Value::Bool(output.success));
                values.push(self.owned_string(output.stdout, span).map_err(bridge)?);
                values.push(self.owned_string(output.stderr, span).map_err(bridge)?);
                self.structure(result, values, receipt, span)
                    .map_err(bridge)?
            }
            EPrint | EPrintln => {
                let value = args
                    .first()
                    .ok_or_else(|| HostFailure::Diagnostic("eprint requires a value".into()))?;
                output.write_display(
                    OutputStream::Stderr,
                    value,
                    call == EPrintln,
                    self.limits.output_bytes,
                )?;
                Value::Unit
            }
            Flush => {
                output.flush()?;
                Value::Unit
            }
            ReadLine => match host::stdio::read_line()? {
                Some(text) => self.owned_string(text, span).map_err(bridge)?,
                None => Value::Null,
            },
            ReadText => {
                let text = host::stdio::read_text()?;
                self.owned_string(text, span).map_err(bridge)?
            }
            CollectionAny | CollectionAll | CollectionFind | CollectionFold | CollectionSorted => {
                return Err(HostFailure::Diagnostic(
                    "host callback requires callable ABI".into(),
                ));
            }
        })
    }
    fn scratch(&self, bytes: usize, span: Span) -> Result<Receipt, Diagnostic> {
        Receipt::reserve(&self.stats, bytes, self.limits.heap_bytes, span)
    }
    fn owned_string(&mut self, text: String, span: Span) -> Result<Value, Diagnostic> {
        check_limit(
            text.len(),
            self.limits.string_bytes,
            "string byte count",
            span,
        )?;
        let receipt = Receipt::reserve(
            &self.stats,
            string_allocation_bytes(text.capacity(), span)?,
            self.limits.heap_bytes,
            span,
        )?;
        Ok(managed_string(text, receipt))
    }
    fn string_list(&mut self, strings: Vec<String>, span: Span) -> Result<Value, Diagnostic> {
        let bytes = strings
            .capacity()
            .checked_mul(size_of::<String>())
            .ok_or_else(|| error("host string list size overflow", span))?;
        let scratch = self.scratch(bytes, span)?;
        let (mut values, receipt) = self.values(strings.len(), span)?;
        for text in strings {
            values.push(self.owned_string(text, span)?);
        }
        drop(scratch);
        self.list(
            Rc::new(HeapStorage {
                data: RefCell::new(values),
                _receipt: receipt,
            }),
            span,
        )
    }
}
