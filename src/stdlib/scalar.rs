//! Allocation-free scalar semantics. Backends still own values, calls and RC.
use super::Builtin;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FloatUnary {
    Sqrt,
    Floor,
    Ceil,
    Round,
    Sin,
    Cos,
    Tan,
    Asin,
    Acos,
    Atan,
    Exp,
    Log,
    Log10,
    Log2,
    Sinh,
    Cosh,
    Tanh,
    Trunc,
}
impl FloatUnary {
    pub(crate) fn from_builtin(builtin: Builtin) -> Option<Self> {
        Some(match builtin {
            Builtin::Sqrt => Self::Sqrt,
            Builtin::Floor => Self::Floor,
            Builtin::Ceil => Self::Ceil,
            Builtin::Round => Self::Round,
            Builtin::Sin => Self::Sin,
            Builtin::Cos => Self::Cos,
            Builtin::Tan => Self::Tan,
            Builtin::Asin => Self::Asin,
            Builtin::Acos => Self::Acos,
            Builtin::Atan => Self::Atan,
            Builtin::Exp => Self::Exp,
            Builtin::Log => Self::Log,
            Builtin::Log10 => Self::Log10,
            Builtin::Log2 => Self::Log2,
            Builtin::Sinh => Self::Sinh,
            Builtin::Cosh => Self::Cosh,
            Builtin::Tanh => Self::Tanh,
            Builtin::Trunc => Self::Trunc,
            _ => return None,
        })
    }
    pub(crate) fn apply(self, value: f64) -> f64 {
        match self {
            Self::Sqrt => value.sqrt(),
            Self::Floor => value.floor(),
            Self::Ceil => value.ceil(),
            Self::Round => value.round(),
            Self::Sin => value.sin(),
            Self::Cos => value.cos(),
            Self::Tan => value.tan(),
            Self::Asin => value.asin(),
            Self::Acos => value.acos(),
            Self::Atan => value.atan(),
            Self::Exp => value.exp(),
            Self::Log => value.ln(),
            Self::Log10 => value.log10(),
            Self::Log2 => value.log2(),
            Self::Sinh => value.sinh(),
            Self::Cosh => value.cosh(),
            Self::Tanh => value.tanh(),
            Self::Trunc => value.trunc(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TextPredicate {
    Contains,
    StartsWith,
    EndsWith,
}
impl TextPredicate {
    pub(crate) fn from_builtin(builtin: Builtin) -> Option<Self> {
        Some(match builtin {
            Builtin::Contains => Self::Contains,
            Builtin::StartsWith => Self::StartsWith,
            Builtin::EndsWith => Self::EndsWith,
            _ => return None,
        })
    }
    pub(crate) fn apply(self, text: &str, pattern: &str) -> bool {
        match self {
            Self::Contains => text.contains(pattern),
            Self::StartsWith => text.starts_with(pattern),
            Self::EndsWith => text.ends_with(pattern),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_operations_keep_domain_and_rounding_semantics() {
        assert!(FloatUnary::Sqrt.apply(-1.0).is_nan());
        assert!(FloatUnary::Log.apply(-1.0).is_nan());
        assert_eq!(FloatUnary::Log.apply(0.0), f64::NEG_INFINITY);
        assert_eq!(FloatUnary::Round.apply(-2.5), -3.0);
        assert_eq!(FloatUnary::Round.apply(2.5), 3.0);
        assert!(FloatUnary::Sin.apply(-0.0).is_sign_negative());
        assert!(FloatUnary::Exp.apply(1000.0).is_infinite());
        assert_eq!(FloatUnary::from_builtin(Builtin::Pow), None);
    }

    #[test]
    fn predicates_are_literal_unicode_and_empty_pattern_aware() {
        assert!(TextPredicate::Contains.apply("A猫😀B", "猫😀"));
        assert!(!TextPredicate::Contains.apply("a.b", "a*b"));
        assert!(!TextPredicate::Contains.apply("é", "e\u{301}"));
        for op in [
            TextPredicate::Contains,
            TextPredicate::StartsWith,
            TextPredicate::EndsWith,
        ] {
            assert!(op.apply("", ""));
            assert!(op.apply("猫😀", ""));
            assert!(!op.apply("", "猫"));
        }
        assert_eq!(TextPredicate::from_builtin(Builtin::Trim), None);
    }
}
