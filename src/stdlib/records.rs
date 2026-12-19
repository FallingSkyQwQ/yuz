//! Builtin record schemas shared with frontend/runtime integration owners.
use super::ResultConstraint as R;
use crate::ast::{FieldDef, Span, StructDef};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecordFieldContract {
    pub name: &'static str,
    pub result: R,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecordContract {
    pub name: &'static str,
    pub fields: &'static [RecordFieldContract],
}
pub const PROCESS_OUTPUT_RECORD: RecordContract = RecordContract {
    name: "process::Output",
    fields: &[
        RecordFieldContract {
            name: "code",
            result: R::NullableInt64,
        },
        RecordFieldContract {
            name: "success",
            result: R::Bool,
        },
        RecordFieldContract {
            name: "stdout",
            result: R::String,
        },
        RecordFieldContract {
            name: "stderr",
            result: R::String,
        },
    ],
};
pub const RECORDS: &[RecordContract] = &[PROCESS_OUTPUT_RECORD];
pub fn record_contract(name: &str) -> Option<RecordContract> {
    let name = name.strip_prefix("std::").unwrap_or(name);
    RECORDS.iter().copied().find(|record| record.name == name)
}
impl RecordContract {
    pub fn definition(self, span: Span) -> StructDef {
        StructDef {
            name: self.name.into(),
            public: true,
            generics: vec![],
            span,
            fields: self
                .fields
                .iter()
                .map(|field| FieldDef {
                    name: field.name.into(),
                    ty: field
                        .result
                        .concrete_type()
                        .expect("concrete builtin record field"),
                    public: true,
                    span,
                })
                .collect(),
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::Type;
    #[test]
    fn process_record_has_a_qualified_canonical_type_and_nullable_exit_status() {
        let definition = PROCESS_OUTPUT_RECORD.definition(Span::default());
        assert_eq!(definition.name, "process::Output");
        assert_eq!(
            definition.fields[0].ty,
            Type::Nullable(Box::new(Type::named("int64")))
        );
        assert_eq!(
            record_contract("std::process::Output"),
            Some(PROCESS_OUTPUT_RECORD)
        );
        assert_eq!(
            record_contract("process::Output"),
            Some(PROCESS_OUTPUT_RECORD)
        );
        assert_eq!(record_contract("process::Output::extra"), None);
    }
}
