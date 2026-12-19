//! Locale-independent numeric parsing and width-preserving formatting.
use super::HostFailure;

fn ascii(input: &str) -> Result<(), HostFailure> {
    if input.is_ascii() {
        Ok(())
    } else {
        Err(HostFailure::Business("numeric input must be ASCII".into()))
    }
}
pub(crate) fn parse_int(input: &str, bits: u8) -> Result<i64, HostFailure> {
    ascii(input)?;
    let result = match bits {
        8 => input.parse::<i8>().map(i64::from),
        16 => input.parse::<i16>().map(i64::from),
        32 => input.parse::<i32>().map(i64::from),
        64 => input.parse::<i64>(),
        _ => {
            return Err(HostFailure::Diagnostic(
                "invalid signed parsing width".into(),
            ));
        }
    };
    result.map_err(|error| HostFailure::Business(format!("invalid decimal int{bits}: {error}")))
}
pub(crate) fn parse_uint(input: &str, bits: u8) -> Result<u64, HostFailure> {
    ascii(input)?;
    let result = match bits {
        8 => input.parse::<u8>().map(u64::from),
        16 => input.parse::<u16>().map(u64::from),
        32 => input.parse::<u32>().map(u64::from),
        64 => input.parse::<u64>(),
        _ => {
            return Err(HostFailure::Diagnostic(
                "invalid unsigned parsing width".into(),
            ));
        }
    };
    result.map_err(|error| HostFailure::Business(format!("invalid decimal uint{bits}: {error}")))
}
fn explicit_infinity(input: &str) -> bool {
    let input = input
        .strip_prefix('+')
        .or_else(|| input.strip_prefix('-'))
        .unwrap_or(input);
    input.eq_ignore_ascii_case("inf") || input.eq_ignore_ascii_case("infinity")
}
pub(crate) fn parse_float(input: &str) -> Result<f64, HostFailure> {
    ascii(input)?;
    let value = input
        .parse::<f64>()
        .map_err(|error| HostFailure::Business(format!("invalid float64: {error}")))?;
    if value.is_infinite() && !explicit_infinity(input) {
        return Err(HostFailure::Business(
            "float64 input is out of range".into(),
        ));
    }
    Ok(value)
}
pub(crate) fn parse_float32(input: &str) -> Result<f32, HostFailure> {
    ascii(input)?;
    // Parse directly at f32 precision: no f64 intermediate or double rounding.
    let value = input
        .parse::<f32>()
        .map_err(|error| HostFailure::Business(format!("invalid float32: {error}")))?;
    if value.is_infinite() && !explicit_infinity(input) {
        return Err(HostFailure::Business(
            "float32 input is out of range".into(),
        ));
    }
    Ok(value)
}
struct FormatBuffer {
    text: String,
    failure: Option<std::collections::TryReserveError>,
}
impl std::fmt::Write for FormatBuffer {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        if let Err(error) = self.text.try_reserve(text.len()) {
            self.failure = Some(error);
            return Err(std::fmt::Error);
        }
        self.text.push_str(text);
        Ok(())
    }
}
fn format_number(value: impl std::fmt::Display) -> Result<String, HostFailure> {
    use std::fmt::Write;
    let mut buffer = FormatBuffer {
        text: String::new(),
        failure: None,
    };
    if write!(&mut buffer, "{value}").is_err() {
        return Err(buffer
            .failure
            .map(HostFailure::allocation)
            .unwrap_or_else(|| HostFailure::Diagnostic("numeric formatting failed".into())));
    }
    Ok(buffer.text)
}
pub(crate) fn format_int(value: i64) -> Result<String, HostFailure> {
    format_number(value)
}
pub(crate) fn format_uint(value: u64) -> Result<String, HostFailure> {
    format_number(value)
}
pub(crate) fn format_float(value: f64) -> Result<String, HostFailure> {
    format_number(value)
}
pub(crate) fn format_float32(value: f32) -> Result<String, HostFailure> {
    format_number(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn decimal_parsing_is_ascii_exact_and_checked() {
        assert_eq!(parse_int("-9223372036854775808", 64), Ok(i64::MIN));
        assert_eq!(parse_uint("18446744073709551615", 64), Ok(u64::MAX));
        for input in [
            "",
            " ",
            " 1",
            "1 ",
            "0x10",
            "1_0",
            "１",
            "猫",
            "1\0",
            "9223372036854775808",
        ] {
            assert!(
                matches!(parse_int(input, 64), Err(HostFailure::Business(_))),
                "{input:?}"
            );
        }
        for input in ["-1", "18446744073709551616"] {
            assert!(matches!(
                parse_uint(input, 64),
                Err(HostFailure::Business(_))
            ));
        }
    }
    #[test]
    fn every_integer_width_parses_directly_and_rejects_out_of_range() {
        for (bits, min, max, too_low, too_high) in [
            (8, "-128", "127", "-129", "128"),
            (16, "-32768", "32767", "-32769", "32768"),
            (32, "-2147483648", "2147483647", "-2147483649", "2147483648"),
            (
                64,
                "-9223372036854775808",
                "9223372036854775807",
                "-9223372036854775809",
                "9223372036854775808",
            ),
        ] {
            assert!(parse_int(min, bits).is_ok());
            assert!(parse_int(max, bits).is_ok());
            assert!(matches!(
                parse_int(too_low, bits),
                Err(HostFailure::Business(_))
            ));
            assert!(matches!(
                parse_int(too_high, bits),
                Err(HostFailure::Business(_))
            ));
        }
        for (bits, max, too_high) in [
            (8, "255", "256"),
            (16, "65535", "65536"),
            (32, "4294967295", "4294967296"),
            (64, "18446744073709551615", "18446744073709551616"),
        ] {
            assert!(parse_uint(max, bits).is_ok());
            assert!(matches!(
                parse_uint(too_high, bits),
                Err(HostFailure::Business(_))
            ));
            assert!(matches!(
                parse_uint("-1", bits),
                Err(HostFailure::Business(_))
            ));
        }
    }
    #[test]
    fn decimal_float_overflow_is_error_but_explicit_infinity_and_underflow_are_valid() {
        assert!(matches!(
            parse_float("1e1000"),
            Err(HostFailure::Business(_))
        ));
        assert!(matches!(
            parse_float32("1e100"),
            Err(HostFailure::Business(_))
        ));
        assert_eq!(parse_float("1e-1000"), Ok(0.0));
        assert_eq!(parse_float32("1e-100"), Ok(0.0));
        assert_eq!(parse_float32("-inf"), Ok(f32::NEG_INFINITY));
        assert!(parse_float32("NaN").unwrap().is_nan());
        assert_eq!(parse_float32("1.23456789"), Ok(1.23456789_f32));
    }
    #[test]
    fn float_parsing_and_formatting_preserve_width_and_special_values() {
        assert_eq!(parse_float("1.25e2"), Ok(125.0));
        assert!(parse_float("NaN").unwrap().is_nan());
        assert_eq!(parse_float("inf"), Ok(f64::INFINITY));
        assert!(parse_float("-0").unwrap().is_sign_negative());
        for input in ["", " 1.0", "1.0 ", "1_0", "１.０", "猫", "1.0\0"] {
            assert!(parse_float(input).is_err(), "{input:?}");
        }
        let f = 1.2345679_f32;
        assert_eq!(format_float32(f).unwrap(), f.to_string());
        assert_ne!(format_float32(f).unwrap(), format_float(f as f64).unwrap());
        assert_eq!(format_uint(u64::MAX).unwrap(), "18446744073709551615");
        assert_eq!(format_int(i64::MIN).unwrap(), "-9223372036854775808");
        assert_eq!(format_float(-0.0).unwrap(), "-0");
    }
}
