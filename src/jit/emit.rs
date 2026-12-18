//! Verified, bounded LLVM text for scalar leaf bytecode kernels.
//! No execution, loader, dispatcher fallback, target selection or LLVM binding.
use crate::{
    ast::{BinaryOp, Diagnostic, Span, UnaryOp},
    vm::{ir::*, verify},
};
use std::{
    collections::BTreeSet,
    fmt::{self, Write},
};

const MAX_IR_BYTES: usize = 32 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Emission {
    pub ir: String,
    pub functions: Vec<FunctionId>,
}

fn error(message: &str, span: Span) -> Diagnostic {
    Diagnostic::new(format!("LLVM emission: {message}"), span)
}
struct Text {
    ir: String,
    span: Span,
}
impl Write for Text {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let len = self.ir.len().checked_add(text.len()).ok_or(fmt::Error)?;
        if len > MAX_IR_BYTES {
            return Err(fmt::Error);
        }
        self.ir.try_reserve(text.len()).map_err(|_| fmt::Error)?;
        self.ir.push_str(text);
        Ok(())
    }
}
impl Text {
    fn line(&mut self, args: fmt::Arguments<'_>) -> Result<(), Diagnostic> {
        self.write_fmt(args)
            .and_then(|_| self.write_char('\n'))
            .map_err(|_| error("IR exceeds 32 MiB limit or allocation failed", self.span))
    }
}
fn scalar(ty: &ValueType) -> bool {
    matches!(
        ty,
        ValueType::Unit
            | ValueType::Bool
            | ValueType::Int {
                bits: 8 | 16 | 32 | 64,
                ..
            }
            | ValueType::Float { bits: 32 | 64 }
    )
}
fn eligible(f: &Function) -> bool {
    scalar(&f.return_type)
        && f.params.iter().all(|p| scalar(&p.ty))
        && f.registers.iter().all(scalar)
        && f.code.iter().all(|i| {
            // Floating remainder may lower to external fmod/fmodf. Until the
            // loader resolves libm symbols, decline the entire function (even
            // if the remainder is unreachable) rather than inventing semantics.
            if let Op::Binary {
                op: BinaryOp::Rem,
                left,
                ..
            } = i.op
            {
                if matches!(f.registers[left as usize], ValueType::Float { .. }) {
                    return false;
                }
            }
            matches!(
                i.op,
                Op::Drop { .. }
                    | Op::Constant { .. }
                    | Op::Copy { .. }
                    | Op::Unary { .. }
                    | Op::Binary { .. }
                    | Op::Cast { .. }
                    | Op::Jump { .. }
                    | Op::Branch { .. }
                    | Op::Return { .. }
                    | Op::Builtin {
                        builtin: Builtin::Abs | Builtin::Sqrt,
                        ..
                    }
            )
        })
}
fn ty(ty: &ValueType) -> String {
    match ty {
        ValueType::Unit => "i8".into(),
        ValueType::Bool => "i1".into(),
        ValueType::Int { bits, .. } => format!("i{bits}"),
        ValueType::Float { bits: 32 } => "float".into(),
        ValueType::Float { bits: 64 } => "double".into(),
        _ => unreachable!("only verified scalar functions are emitted"),
    }
}

/// Verify every function before eligibility selection. Skipped functions have
/// no kernel symbol: the parent's dispatcher may decline them with None.
/// Kernel ABI: u64 argument/value bit slots, u64 remaining budget, i32 status
/// (0 success, 1 exhausted, 2 division by zero). On error out contains the PC.
pub fn eligible_functions(module: &Module) -> Result<Vec<FunctionId>, Diagnostic> {
    verify::verify(module)?;
    Ok(module
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| eligible(f))
        .map(|(id, _)| id as FunctionId)
        .collect())
}
pub fn emit(module: &Module) -> Result<Emission, Diagnostic> {
    render(module, eligible_functions(module)?)
}
pub fn emit_functions(module: &Module, selected: &[FunctionId]) -> Result<Emission, Diagnostic> {
    let eligible = eligible_functions(module)?;
    let selected: BTreeSet<FunctionId> = selected.iter().copied().collect();
    if selected
        .iter()
        .any(|id| *id as usize >= module.functions.len())
    {
        return Err(error("function ID out of bounds", Span::default()));
    }
    render(
        module,
        eligible
            .into_iter()
            .filter(|id| selected.contains(id))
            .collect(),
    )
}
fn render(module: &Module, functions: Vec<FunctionId>) -> Result<Emission, Diagnostic> {
    let mut text = Text {
        ir: String::new(),
        span: Span::default(),
    };
    let mut intrinsics = BTreeSet::new();
    for &id in &functions {
        let f = &module.functions[id as usize];
        text.span = f.span;
        Kernel {
            f,
            text: &mut text,
            intrinsics: &mut intrinsics,
            next_value: 0,
        }
        .emit(id)?;
    }
    for declaration in intrinsics {
        text.line(format_args!("{declaration}"))?;
    }
    Ok(Emission {
        ir: text.ir,
        functions,
    })
}

struct Kernel<'a> {
    f: &'a Function,
    text: &'a mut Text,
    intrinsics: &'a mut BTreeSet<String>,
    next_value: u64,
}
impl Kernel<'_> {
    fn value(&mut self, operation: fmt::Arguments<'_>) -> Result<String, Diagnostic> {
        let name = format!("%v{}", self.next_value);
        self.next_value += 1;
        self.text.line(format_args!("  {name} = {operation}"))?;
        Ok(name)
    }
    fn load(&mut self, r: Register) -> Result<String, Diagnostic> {
        let t = ty(&self.f.registers[r as usize]);
        self.value(format_args!("load {t}, ptr %r{r}"))
    }
    fn store(&mut self, r: Register, value: &str) -> Result<(), Diagnostic> {
        let t = ty(&self.f.registers[r as usize]);
        self.text
            .line(format_args!("  store {t} {value}, ptr %r{r}"))
    }
    fn emit(&mut self, id: FunctionId) -> Result<(), Diagnostic> {
        self.text.line(format_args!("define i32 @yuz_kernel_{id}(ptr noalias readonly %args, ptr noalias %out, ptr noalias %budget) {{"))?;
        self.text.line(format_args!("entry:"))?;
        for (r, register) in self.f.registers.iter().enumerate() {
            self.text
                .line(format_args!("  %r{r} = alloca {}", ty(register)))?;
        }
        for (r, parameter) in self.f.params.iter().enumerate() {
            let r = r as Register;
            let value = if parameter.ty == ValueType::Unit {
                "0".into()
            } else {
                let pointer = self.value(format_args!("getelementptr i64, ptr %args, i64 {r}"))?;
                let raw = self.value(format_args!("load i64, ptr {pointer}, align 8"))?;
                match parameter.ty {
                    ValueType::Bool => self.value(format_args!("trunc i64 {raw} to i1"))?,
                    ValueType::Int { bits: 64, .. } => raw,
                    ValueType::Int { bits, .. } => {
                        self.value(format_args!("trunc i64 {raw} to i{bits}"))?
                    }
                    ValueType::Float { bits: 32 } => {
                        let low = self.value(format_args!("trunc i64 {raw} to i32"))?;
                        self.value(format_args!("bitcast i32 {low} to float"))?
                    }
                    ValueType::Float { bits: 64 } => {
                        self.value(format_args!("bitcast i64 {raw} to double"))?
                    }
                    _ => unreachable!(),
                }
            };
            self.store(r, &value)?;
        }
        self.text.line(format_args!("  br label %bb0"))?;
        for (pc, instruction) in self.f.code.iter().enumerate() {
            self.text.span = instruction.span;
            self.text.line(format_args!("bb{pc}:"))?;
            self.text.line(format_args!(
                "  %budget_{pc} = load i64, ptr %budget, align 8"
            ))?;
            self.text
                .line(format_args!("  %empty_{pc} = icmp eq i64 %budget_{pc}, 0"))?;
            self.text.line(format_args!(
                "  br i1 %empty_{pc}, label %limit{pc}, label %op{pc}"
            ))?;
            self.text.line(format_args!("limit{pc}:"))?;
            self.status(pc, 1)?;
            self.text.line(format_args!("op{pc}:"))?;
            self.text
                .line(format_args!("  %remaining_{pc} = sub i64 %budget_{pc}, 1"))?;
            self.text.line(format_args!(
                "  store i64 %remaining_{pc}, ptr %budget, align 8"
            ))?;
            self.instruction(pc, &instruction.op)?;
        }
        self.text.line(format_args!("}}"))?;
        self.text.line(format_args!(""))
    }
    fn status(&mut self, pc: usize, status: u8) -> Result<(), Diagnostic> {
        self.text
            .line(format_args!("  store i64 {pc}, ptr %out, align 8"))?;
        self.text.line(format_args!("  ret i32 {status}"))
    }
    fn fallthrough(&mut self, pc: usize) -> Result<(), Diagnostic> {
        if pc + 1 < self.f.code.len() {
            self.text.line(format_args!("  br label %bb{}", pc + 1))
        } else {
            // Verified code can only fall off in an unreachable block.
            self.text.line(format_args!("  unreachable"))
        }
    }
    fn instruction(&mut self, pc: usize, op: &Op) -> Result<(), Diagnostic> {
        match op {
            Op::Drop { src } => {
                let zero = if matches!(self.f.registers[*src as usize], ValueType::Float { .. }) {
                    "0.000000e+00"
                } else {
                    "0"
                };
                self.store(*src, zero)?;
            }
            Op::Constant { dst, value } => {
                let value = match (value, &self.f.registers[*dst as usize]) {
                    (Constant::Unit, _) => "0".into(),
                    (Constant::Bool(v), _) => v.to_string(),
                    (Constant::Int(v), ValueType::Int { bits, .. }) => {
                        let mask = if *bits == 64 {
                            u64::MAX
                        } else {
                            (1u64 << bits) - 1
                        };
                        (v & mask).to_string()
                    }
                    (Constant::Float(v), ValueType::Float { bits: 32 }) => self.value(
                        format_args!("bitcast i32 {} to float", (*v as f32).to_bits()),
                    )?,
                    (Constant::Float(v), ValueType::Float { bits: 64 }) => {
                        self.value(format_args!("bitcast i64 {} to double", v.to_bits()))?
                    }
                    _ => unreachable!("verified scalar constant"),
                };
                self.store(*dst, &value)?;
            }
            Op::Copy { dst, src } => {
                let value = self.load(*src)?;
                self.store(*dst, &value)?;
            }
            Op::Unary { dst, op, src } => {
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let t = ty(&source);
                let value = match (op, source) {
                    (UnaryOp::Neg, ValueType::Float { .. }) => {
                        self.value(format_args!("fneg {t} {value}"))?
                    }
                    (UnaryOp::Neg, _) => self.value(format_args!("sub {t} 0, {value}"))?,
                    (UnaryOp::Not, _) => self.value(format_args!("xor {t} {value}, -1"))?,
                };
                self.store(*dst, &value)?;
            }
            Op::Binary {
                dst,
                op,
                left,
                right,
            } => {
                let a = self.load(*left)?;
                let b = self.load(*right)?;
                let source = self.f.registers[*left as usize].clone();
                let value = self.binary(pc, *op, &source, &a, &b)?;
                self.store(*dst, &value)?;
            }
            Op::Cast { dst, src } => {
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let target = self.f.registers[*dst as usize].clone();
                let value = self.cast(&source, &target, &value)?;
                self.store(*dst, &value)?;
            }
            Op::Jump { target } => return self.text.line(format_args!("  br label %bb{target}")),
            Op::Branch {
                condition,
                if_true,
                if_false,
            } => {
                let value = self.load(*condition)?;
                return self.text.line(format_args!(
                    "  br i1 {value}, label %bb{if_true}, label %bb{if_false}"
                ));
            }
            Op::Return { src } => {
                let value = self.load(*src)?;
                let source = self.f.registers[*src as usize].clone();
                let raw = self.encode(&source, &value)?;
                self.text
                    .line(format_args!("  store i64 {raw}, ptr %out, align 8"))?;
                return self.text.line(format_args!("  ret i32 0"));
            }
            Op::Builtin { dst, builtin, args } => {
                let source = self.f.registers[args[0] as usize].clone();
                let value = self.load(args[0])?;
                let value = match builtin {
                    Builtin::Abs => self.abs(&source, &value)?,
                    Builtin::Sqrt => {
                        let value = self.cast(&source, &ValueType::float(), &value)?;
                        self.intrinsics
                            .insert("declare double @llvm.sqrt.f64(double)".into());
                        self.value(format_args!("call double @llvm.sqrt.f64(double {value})"))?
                    }
                    _ => unreachable!("unsupported builtins are ineligible"),
                };
                self.store(*dst, &value)?;
            }
            _ => unreachable!("only eligible scalar leaf instructions are emitted"),
        }
        self.fallthrough(pc)
    }
    fn encode(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        match source {
            ValueType::Unit => Ok("0".into()),
            ValueType::Bool => self.value(format_args!("zext i1 {value} to i64")),
            ValueType::Int { bits: 64, .. } => Ok(value.into()),
            ValueType::Int { bits, .. } => self.value(format_args!("zext i{bits} {value} to i64")),
            ValueType::Float { bits: 32 } => {
                let raw = self.value(format_args!("bitcast float {value} to i32"))?;
                self.value(format_args!("zext i32 {raw} to i64"))
            }
            ValueType::Float { bits: 64 } => {
                self.value(format_args!("bitcast double {value} to i64"))
            }
            _ => unreachable!(),
        }
    }
    fn cast(
        &mut self,
        source: &ValueType,
        target: &ValueType,
        value: &str,
    ) -> Result<String, Diagnostic> {
        if source == target {
            return Ok(value.into());
        }
        let (s, t) = (ty(source), ty(target));
        match (source, target) {
            (ValueType::Int { bits: from, signed }, ValueType::Int { bits: to, .. }) => {
                if from == to {
                    return Ok(value.into());
                }
                let op = if from > to {
                    "trunc"
                } else if *signed {
                    "sext"
                } else {
                    "zext"
                };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Int { signed, .. }, ValueType::Float { .. }) => {
                let op = if *signed { "sitofp" } else { "uitofp" };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Float { bits: from }, ValueType::Float { bits: to }) => {
                let op = if from < to { "fpext" } else { "fptrunc" };
                self.value(format_args!("{op} {s} {value} to {t}"))
            }
            (ValueType::Float { bits: from }, ValueType::Int { bits: to, signed }) => {
                // Match VM casts: Rust float -> i64/u64 saturation, then target
                // width truncation. In particular 257.9 -> i8 is 1, not 127.
                let op = if *signed { "fptosi" } else { "fptoui" };
                let name = format!("llvm.{op}.sat.i64.f{from}");
                self.intrinsics.insert(format!("declare i64 @{name}({s})"));
                let wide = self.value(format_args!("call i64 @{name}({s} {value})"))?;
                if *to == 64 {
                    Ok(wide)
                } else {
                    self.value(format_args!("trunc i64 {wide} to {t}"))
                }
            }
            _ => unreachable!("verified scalar cast"),
        }
    }
    fn abs(&mut self, source: &ValueType, value: &str) -> Result<String, Diagnostic> {
        let t = ty(source);
        match source {
            ValueType::Int { signed: false, .. } => Ok(value.into()),
            ValueType::Int { signed: true, .. } => {
                let negative = self.value(format_args!("icmp slt {t} {value}, 0"))?;
                let negated = self.value(format_args!("sub {t} 0, {value}"))?;
                self.value(format_args!(
                    "select i1 {negative}, {t} {negated}, {t} {value}"
                ))
            }
            ValueType::Float { bits } => {
                let name = format!("llvm.fabs.f{bits}");
                self.intrinsics.insert(format!("declare {t} @{name}({t})"));
                self.value(format_args!("call {t} @{name}({t} {value})"))
            }
            _ => unreachable!("verified abs numeric argument"),
        }
    }
    fn binary(
        &mut self,
        pc: usize,
        op: BinaryOp,
        source: &ValueType,
        a: &str,
        b: &str,
    ) -> Result<String, Diagnostic> {
        use BinaryOp as B;
        let t = ty(source);
        let float = matches!(source, ValueType::Float { .. });
        let signed = matches!(source, ValueType::Int { signed: true, .. });
        if matches!(op, B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge) {
            let predicate = match op {
                B::Eq => {
                    if float {
                        "oeq"
                    } else {
                        "eq"
                    }
                }
                B::Ne => {
                    if float {
                        "une"
                    } else {
                        "ne"
                    }
                }
                B::Lt => {
                    if float {
                        "olt"
                    } else if signed {
                        "slt"
                    } else {
                        "ult"
                    }
                }
                B::Le => {
                    if float {
                        "ole"
                    } else if signed {
                        "sle"
                    } else {
                        "ule"
                    }
                }
                B::Gt => {
                    if float {
                        "ogt"
                    } else if signed {
                        "sgt"
                    } else {
                        "ugt"
                    }
                }
                B::Ge => {
                    if float {
                        "oge"
                    } else if signed {
                        "sge"
                    } else {
                        "uge"
                    }
                }
                _ => unreachable!(),
            };
            let compare = if float { "fcmp" } else { "icmp" };
            return self.value(format_args!("{compare} {predicate} {t} {a}, {b}"));
        }
        if matches!(op, B::Div | B::Rem) {
            let zero = if float {
                // Preserve language semantics: either sign of floating zero
                // is a division error. Ordered comparison leaves NaN alone.
                self.value(format_args!("fcmp oeq {t} {b}, 0.000000e+00"))?
            } else {
                self.value(format_args!("icmp eq {t} {b}, 0"))?
            };
            // Even speculative integer evaluation has a nonzero divisor.
            // The original zero predicate still controls the error status.
            let nonzero = if float {
                b.into()
            } else {
                self.value(format_args!("select i1 {zero}, {t} 1, {t} {b}"))?
            };
            self.text.line(format_args!(
                "  br i1 {zero}, label %error{pc}, label %math{pc}"
            ))?;
            self.text.line(format_args!("error{pc}:"))?;
            self.status(pc, 2)?;
            self.text.line(format_args!("math{pc}:"))?;
            if float {
                // Float Rem stays ineligible until libm symbols are registered.
                debug_assert_eq!(op, B::Div);
                return self.value(format_args!("fdiv {t} {a}, {b}"));
            }
            let b = if let ValueType::Int { bits, signed: true } = source {
                let min = 1u64 << (*bits - 1);
                let is_min = self.value(format_args!("icmp eq {t} {a}, {min}"))?;
                let is_neg_one = self.value(format_args!("icmp eq {t} {b}, -1"))?;
                let overflow = self.value(format_args!("and i1 {is_min}, {is_neg_one}"))?;
                // Never compute MIN/-1, even transiently. MIN/1 = MIN and
                // MIN%1 = 0, exactly the wrapping language results.
                self.value(format_args!("select i1 {overflow}, {t} 1, {t} {nonzero}"))?
            } else {
                nonzero
            };
            let name = match (op, signed) {
                (B::Div, true) => "sdiv",
                (B::Rem, true) => "srem",
                (B::Div, false) => "udiv",
                (B::Rem, false) => "urem",
                _ => unreachable!(),
            };
            return self.value(format_args!("{name} {t} {a}, {b}"));
        }
        if matches!(op, B::Shl | B::Shr) {
            let ValueType::Int { bits, .. } = source else {
                unreachable!()
            };
            let shift = self.value(format_args!("and {t} {b}, {}", bits - 1))?;
            let name = if op == B::Shl {
                "shl"
            } else if signed {
                "ashr"
            } else {
                "lshr"
            };
            return self.value(format_args!("{name} {t} {a}, {shift}"));
        }
        let name = match (op, float) {
            (B::Add, true) => "fadd",
            (B::Sub, true) => "fsub",
            (B::Mul, true) => "fmul",
            (B::Add, false) => "add",
            (B::Sub, false) => "sub",
            (B::Mul, false) => "mul",
            (B::And | B::BitAnd, false) => "and",
            (B::Or | B::BitOr, false) => "or",
            (B::BitXor, false) => "xor",
            _ => unreachable!("verified scalar binary op"),
        };
        self.value(format_args!("{name} {t} {a}, {b}"))
    }
}
