//! Approved fs/number/read-only environment calls; checker/VM integration is
//! coordinated by the owner. This registry is not native/runtime acceptance.
use crate::stdlib::{CallContract, CallEffect, ParameterConstraint as P, ResultConstraint as R};
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum HostCall {
    ReadBytes,
    WriteText,
    WriteBytes,
    CreateDir,
    CreateDirAll,
    RemoveFile,
    RemoveDir,
    ReadDir,
    ParseInt8,
    ParseInt16,
    ParseInt32,
    ParseInt64,
    ParseUInt8,
    ParseUInt16,
    ParseUInt32,
    ParseUInt64,
    ParseFloat32,
    ParseFloat64,
    FormatNumber,
    EnvGet,
    EnvArgs,
    EnvCwd,
    UnixMillis,
    MonotonicMillis,
    CollectionAny,
    CollectionAll,
    CollectionFind,
    CollectionFold,
    CollectionSorted,
    ProcessRun,
    EPrint,
    EPrintln,
    Flush,
    ReadLine,
    ReadText,
}
pub const HOST_CALLS: &[HostCall] = &[
    HostCall::ReadBytes,
    HostCall::WriteText,
    HostCall::WriteBytes,
    HostCall::CreateDir,
    HostCall::CreateDirAll,
    HostCall::RemoveFile,
    HostCall::RemoveDir,
    HostCall::ReadDir,
    HostCall::ParseInt8,
    HostCall::ParseInt16,
    HostCall::ParseInt32,
    HostCall::ParseInt64,
    HostCall::ParseUInt8,
    HostCall::ParseUInt16,
    HostCall::ParseUInt32,
    HostCall::ParseUInt64,
    HostCall::ParseFloat32,
    HostCall::ParseFloat64,
    HostCall::FormatNumber,
    HostCall::EnvGet,
    HostCall::EnvArgs,
    HostCall::EnvCwd,
    HostCall::UnixMillis,
    HostCall::MonotonicMillis,
    HostCall::CollectionAny,
    HostCall::CollectionAll,
    HostCall::CollectionFind,
    HostCall::CollectionFold,
    HostCall::CollectionSorted,
    HostCall::ProcessRun,
    HostCall::EPrint,
    HostCall::EPrintln,
    HostCall::Flush,
    HostCall::ReadLine,
    HostCall::ReadText,
];
pub const NUMERIC_ALIASES: &[(&str, HostCall)] = &[
    ("num::parseInt", HostCall::ParseInt64),
    ("num::parseUInt", HostCall::ParseUInt64),
    ("num::parseFloat", HostCall::ParseFloat64),
];
impl HostCall {
    pub fn from_name(name: &str) -> Option<Self> {
        let name = name.strip_prefix("std::").unwrap_or(name);
        HOST_CALLS
            .iter()
            .copied()
            .find(|call| call.name() == name)
            .or_else(|| {
                NUMERIC_ALIASES
                    .iter()
                    .find(|(alias, _)| *alias == name)
                    .map(|(_, call)| *call)
            })
    }
    pub fn name(self) -> &'static str {
        match self {
            Self::ReadBytes => "fs::readBytes",
            Self::WriteText => "fs::writeText",
            Self::WriteBytes => "fs::writeBytes",
            Self::CreateDir => "fs::createDir",
            Self::CreateDirAll => "fs::createDirAll",
            Self::RemoveFile => "fs::removeFile",
            Self::RemoveDir => "fs::removeDir",
            Self::ReadDir => "fs::readDir",
            Self::ParseInt8 => "num::parseInt8",
            Self::ParseInt16 => "num::parseInt16",
            Self::ParseInt32 => "num::parseInt32",
            Self::ParseInt64 => "num::parseInt64",
            Self::ParseUInt8 => "num::parseUInt8",
            Self::ParseUInt16 => "num::parseUInt16",
            Self::ParseUInt32 => "num::parseUInt32",
            Self::ParseUInt64 => "num::parseUInt64",
            Self::ParseFloat32 => "num::parseFloat32",
            Self::ParseFloat64 => "num::parseFloat64",
            Self::FormatNumber => "num::format",
            Self::EnvGet => "env::get",
            Self::EnvArgs => "env::args",
            Self::EnvCwd => "env::cwd",
            Self::UnixMillis => "time::unixMillis",
            Self::MonotonicMillis => "time::monotonicMillis",
            Self::CollectionAny => "collection::any",
            Self::CollectionAll => "collection::all",
            Self::CollectionFind => "collection::find",
            Self::CollectionFold => "collection::fold",
            Self::CollectionSorted => "collection::sorted",
            Self::ProcessRun => "process::run",
            Self::EPrint => "io::eprint",
            Self::EPrintln => "io::eprintln",
            Self::Flush => "io::flush",
            Self::ReadLine => "io::readLine",
            Self::ReadText => "io::readText",
        }
    }
    pub fn contract(self) -> CallContract {
        let (parameters, result): (&'static [P], R) = match self {
            Self::ReadBytes => (&[P::String], R::ByteList),
            Self::WriteText => (&[P::String, P::String], R::Unit),
            Self::WriteBytes => (&[P::String, P::ByteView], R::Unit),
            Self::CreateDir => (&[P::String], R::Unit),
            Self::CreateDirAll => (&[P::String], R::Unit),
            Self::RemoveFile => (&[P::String], R::Unit),
            Self::RemoveDir => (&[P::String], R::Unit),
            Self::ReadDir => (&[P::String], R::StringList),
            Self::ParseInt8 => (
                &[P::String],
                R::Int {
                    bits: 8,
                    signed: true,
                },
            ),
            Self::ParseInt16 => (
                &[P::String],
                R::Int {
                    bits: 16,
                    signed: true,
                },
            ),
            Self::ParseInt32 => (
                &[P::String],
                R::Int {
                    bits: 32,
                    signed: true,
                },
            ),
            Self::ParseInt64 => (
                &[P::String],
                R::Int {
                    bits: 64,
                    signed: true,
                },
            ),
            Self::ParseUInt8 => (
                &[P::String],
                R::Int {
                    bits: 8,
                    signed: false,
                },
            ),
            Self::ParseUInt16 => (
                &[P::String],
                R::Int {
                    bits: 16,
                    signed: false,
                },
            ),
            Self::ParseUInt32 => (
                &[P::String],
                R::Int {
                    bits: 32,
                    signed: false,
                },
            ),
            Self::ParseUInt64 => (
                &[P::String],
                R::Int {
                    bits: 64,
                    signed: false,
                },
            ),
            Self::ParseFloat32 => (&[P::String], R::Float32),
            Self::ParseFloat64 => (&[P::String], R::Float64),
            Self::FormatNumber => (&[P::Numeric], R::String),
            Self::EnvGet => (&[P::String], R::NullableString),
            Self::EnvArgs => (&[], R::StringList),
            Self::EnvCwd => (&[], R::String),
            Self::UnixMillis => (
                &[],
                R::Int {
                    bits: 64,
                    signed: true,
                },
            ),
            Self::MonotonicMillis => (
                &[],
                R::Int {
                    bits: 64,
                    signed: false,
                },
            ),
            Self::CollectionAny | Self::CollectionAll => {
                (&[P::CollectionView, P::PredicateOfFirst], R::Bool)
            }
            Self::CollectionFind => (
                &[P::CollectionView, P::PredicateOfFirst],
                R::ElementOfFirstNullable,
            ),
            Self::CollectionFold => (&[P::CollectionView, P::Any, P::FoldStep], R::SameAsSecond),
            Self::CollectionSorted => (&[P::CollectionView, P::LessOfFirst], R::ListOfFirst),
            Self::ProcessRun => (&[P::String, P::StringView], R::Record("process::Output")),
            Self::EPrint | Self::EPrintln => (&[P::Any], R::Unit),
            Self::Flush => (&[], R::Unit),
            Self::ReadLine => (&[], R::NullableString),
            Self::ReadText => (&[], R::String),
        };
        CallContract {
            parameters,
            result,
            effect: match self {
                Self::FormatNumber
                | Self::MonotonicMillis
                | Self::EPrint
                | Self::EPrintln
                | Self::Flush => CallEffect::None,
                Self::CollectionAny
                | Self::CollectionAll
                | Self::CollectionFind
                | Self::CollectionSorted => CallEffect::Callback(1),
                Self::CollectionFold => CallEffect::Callback(2),
                _ => CallEffect::BusinessError,
            },
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn approved_host_signatures_and_aliases_keep_exact_widths() {
        assert_eq!(
            HostCall::WriteBytes.contract().parameters,
            &[P::String, P::ByteView]
        );
        assert_eq!(HostCall::ReadBytes.contract().result, R::ByteList);
        assert_eq!(
            HostCall::ParseUInt8.contract().result,
            R::Int {
                bits: 8,
                signed: false
            }
        );
        assert!(HostCall::ReadDir.contract().throws());
        assert!(!HostCall::FormatNumber.contract().throws());
        for (name, call) in NUMERIC_ALIASES {
            assert_eq!(HostCall::from_name(name), Some(*call));
        }
    }
}
