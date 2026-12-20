//! Export verified IR syntax, proof obligations, and independently checkable
//! analysis certificates. Exporting source does not run the Lean kernel.

use std::collections::BTreeSet;
use std::fmt::{self, Write};
use std::sync::LazyLock;

use ir_core::ast::{
    Access, BarrierReason, Binary, Binding, Bits, Block, BlockId, Edge, Endian, FpFormat, FpInst,
    FpKind, FpPolicy, Function, Inst, NanPolicy, Op, Operand, RegId, Term, Tininess, TrapReason,
    Unary, ValueId, Width,
};
use ir_core::verify::verify;

pub mod certify;
pub mod rules;

/// Lean syntax types (`CustomIR.Function` and friends). Leaves `namespace CustomIR` open.
pub const PRELUDE: &str = include_str!("data.lean");
/// Pure-operation and function-level operational semantics (`CustomIR.runFunction`).
/// Opens and closes its own `namespace CustomIR`; place it after the prelude is closed.
pub const SEMANTICS: &str = include_str!("semantics.lean");

/// Verify `function`, then emit Lean source defining `CustomIR.exportedFunction`.
/// The function name is stored as data, never used as a Lean identifier.
/// Errors are the IR verifier's diagnostics.
pub fn export(function: &Function) -> Result<String, String> {
    Ok(format!("{PRELUDE}{}\nend CustomIR\n", definition(function, "exportedFunction")?))
}

/// Lean 4 keywords, commands and core sorts an emitted `def` name must not take:
/// each would either fail to parse or silently mean something else.
const RESERVED: &[&str] = &[
    "Prop", "Sort", "Type", "abbrev", "admit", "at", "attribute", "axiom", "break", "builtin_initialize", "by",
    "calc", "catch", "class", "continue", "declare_syntax_cat", "decreasing_by", "def", "deriving", "do", "elab",
    "elab_rules", "else", "end", "example", "export", "extends", "false", "finally", "for", "forall", "from", "fun",
    "have", "if", "import", "in", "include", "inductive", "infix", "infixl", "infixr", "initialize", "instance",
    "let", "local", "macro", "macro_rules", "match", "mut", "mutual", "namespace", "nofun", "nomatch",
    "noncomputable", "notation", "omit", "opaque", "open", "partial", "postfix", "prefix", "private", "protected",
    "return", "scoped", "section", "set_option", "show", "sorry", "structure", "suffices", "syntax",
    "termination_by", "then", "theorem", "true", "try", "universe", "unless", "unsafe", "variable", "where",
    "while", "with",
];

/// Unqualified names [`PRELUDE`] and [`SEMANTICS`] declare in `namespace CustomIR`,
/// private ones and derived instances (`inst<Class><Type>`) included. A definition
/// with one of these names is a duplicate declaration, or shadows the prelude type.
static PRELUDE_NAMES: LazyLock<BTreeSet<String>> = LazyLock::new(|| {
    const MODIFIERS: &[&str] = &["private", "protected", "noncomputable", "partial", "unsafe"];
    const DECLARATIONS: &[&str] =
        &["abbrev", "axiom", "class", "def", "inductive", "instance", "opaque", "structure", "theorem"];
    let mut names = BTreeSet::new();
    for source in [PRELUDE, SEMANTICS] {
        let mut declared = "";
        for line in source.lines() {
            if let Some(classes) = line.trim_start().strip_prefix("deriving ") {
                for class in classes.split(',').map(str::trim) {
                    names.insert(format!("inst{class}{declared}"));
                }
                continue;
            }
            // Commands start in column 0; indented lines are bodies, fields or constructors.
            if line.starts_with(char::is_whitespace) {
                continue;
            }
            let mut words = line.split_whitespace();
            let Some(keyword) = words.find(|word| !MODIFIERS.contains(word)) else { continue };
            if !DECLARATIONS.contains(&keyword) {
                continue;
            }
            // Dotted names (`Word.ofNat`) live in their type's namespace.
            let Some(name) = words.next().filter(|name| !name.contains('.')) else { continue };
            let name = name.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
            declared = name;
            names.insert(name.to_owned());
        }
    }
    names
});

/// Verify `function`, then emit only `def <ident> : Function := …`, to be placed
/// inside `namespace CustomIR` after [`PRELUDE`]. Several definitions can share
/// one Lean file. `ident` must be an ASCII Lean identifier (`[A-Za-z_][A-Za-z0-9_]*`)
/// other than a Lean keyword or a name the prelude or semantics already declare.
pub fn definition(function: &Function, ident: &str) -> Result<String, String> {
    let mut chars = ident.chars();
    if !chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(format!("invalid Lean identifier {ident:?}"));
    }
    if RESERVED.contains(&ident) {
        return Err(format!("Lean keyword {ident:?} cannot name a definition"));
    }
    if PRELUDE_NAMES.contains(ident) {
        return Err(format!("Lean identifier {ident:?} is already declared by the CustomIR prelude"));
    }
    if function.blocks.iter().flat_map(|b| &b.insts).any(|inst| matches!(inst.op, Op::Observe(_))) {
        return Err("Lean export does not support replay observers".into());
    }
    verify(function)?;
    if function.blocks.iter().flat_map(|b| &b.insts).any(|inst| matches!(inst.op, Op::Havoc(_))) {
        return Err("the Lean semantics runs executions; havoc leaves a value no execution determines".into());
    }
    let mut lean = Emit(String::new());
    lean.function(function, ident);
    Ok(lean.0)
}

struct Emit(String);

impl Emit {
    fn text(&mut self, text: &str) {
        self.0.push_str(text);
    }

    fn write(&mut self, args: fmt::Arguments<'_>) {
        self.0
            .write_fmt(args)
            .expect("writing to String is infallible");
    }

    fn items<T>(&mut self, values: &[T], separator: &str, emit: fn(&mut Self, &T)) {
        for (i, value) in values.iter().enumerate() {
            if i != 0 {
                self.text(separator);
            }
            emit(self, value);
        }
    }

    fn list<T>(&mut self, values: &[T], emit: fn(&mut Self, &T)) {
        self.text("[");
        self.items(values, ", ", emit);
        self.text("]");
    }

    fn name(&mut self, name: &str) {
        // Lean's \u escape has four digits. Encode supplementary scalars as
        // numeric data rather than inserting any raw non-ASCII source characters.
        if name.chars().any(|ch| u32::from(ch) > 0xffff) {
            self.text("String.ofList [");
            for (i, ch) in name.chars().enumerate() {
                if i != 0 {
                    self.text(", ");
                }
                self.write(format_args!("Char.ofNat 0x{:x}", u32::from(ch)));
            }
            self.text("]");
            return;
        }
        self.text("\"");
        for ch in name.chars() {
            match ch {
                '"' => self.text("\\\""),
                '\\' => self.text("\\\\"),
                '\n' => self.text("\\n"),
                '\r' => self.text("\\r"),
                '\t' => self.text("\\t"),
                ' '..='~' => self.0.push(ch),
                ch => self.write(format_args!("\\u{:04x}", u32::from(ch))),
            }
        }
        self.text("\"");
    }

    fn bits(&mut self, bits: &Bits) {
        self.write(format_args!("(BitVec.ofNat {} 0x", bits.width().bits()));
        if let Some(value) = bits.as_biguint() {
            self.write(format_args!("{value:x})"));
        } else {
            self.write(format_args!("{:x})", bits.low_u64()));
        }
    }

    fn binding(
        &mut self,
        &Binding {
            id: ValueId(id),
            width,
        }: &Binding,
    ) {
        self.write(format_args!("{{ id := {id}, width := {} }}", width.bits()));
    }

    fn operand(&mut self, operand: &Operand) {
        match operand {
            Operand::Value(ValueId(id)) => self.write(format_args!(".value {id}")),
            Operand::Imm(bits) => {
                self.text(".imm ");
                self.bits(bits);
            }
        }
    }

    fn access(
        &mut self,
        &Access {
            width,
            endian,
            align,
        }: &Access,
    ) {
        let endian = match endian {
            Endian::Little => ".little",
            Endian::Big => ".big",
        };
        self.write(format_args!(
            "{{ width := {}, endian := {endian}, align := {align} }}",
            width.bits()
        ));
    }

    fn trap_reason(&mut self, reason: TrapReason) {
        match reason {
            TrapReason::Unimplemented => self.text(".unimplemented"),
            TrapReason::FpSubnormal => self.text(".fpSubnormal"),
            TrapReason::FpControlState => self.text(".fpControlState"),
            TrapReason::FpRoundingMode => self.text(".fpRoundingMode"),
            TrapReason::Arch(code) => self.write(format_args!(".arch {code}")),
        }
    }

    fn fp(
        &mut self,
        &FpInst {
            kind,
            format,
            policy,
        }: &FpInst,
    ) {
        self.text("{ kind := ");
        match kind {
            FpKind::Add => self.text(".add"),
            FpKind::Sub => self.text(".sub"),
            FpKind::Mul => self.text(".mul"),
            FpKind::Div => self.text(".div"),
            FpKind::Sqrt => self.text(".sqrt"),
            FpKind::Fma => self.text(".fma"),
            FpKind::Eq => self.text(".eq"),
            FpKind::Lt => self.text(".lt"),
            FpKind::Le => self.text(".le"),
            FpKind::Unordered => self.text(".unordered"),
            FpKind::ToInt { width, signed } => {
                self.write(format_args!(".toInt {} {signed}", width.bits()));
            }
            FpKind::FromInt { width, signed } => {
                self.write(format_args!(".fromInt {} {signed}", width.bits()));
            }
            FpKind::Convert(dst) => self.write(format_args!(".convert {}", fp_format(dst))),
        }
        let FpPolicy {
            daz,
            ftz,
            nan,
            tininess,
            trap_subnormal,
        } = policy;
        let nan = match nan {
            NanPolicy::First => ".first",
            NanPolicy::FirstNegative => ".firstNegative",
            NanPolicy::Canonical => ".canonical",
        };
        let tininess = match tininess {
            Tininess::Before => ".before",
            Tininess::After => ".after",
        };
        self.write(format_args!(
            ", format := {}, policy := {{ daz := {daz}, ftz := {ftz}, nan := {nan}, \
             tininess := {tininess}, trapSubnormal := {trap_subnormal} }} }}",
            fp_format(format)
        ));
    }

    fn op(&mut self, op: &Op) {
        match op {
            Op::Const(bits) => {
                self.text(".const ");
                self.bits(bits);
            }
            Op::Unary(op) => self.write(format_args!(".unary {}", unary(*op))),
            Op::Binary(op) => self.write(format_args!(".binary {}", binary(*op))),
            Op::Adc => self.text(".adc"),
            Op::Sbb => self.text(".sbb"),
            Op::Select => self.text(".select"),
            Op::Extract { lo, width } => {
                self.write(format_args!(".extract {lo} {}", width.bits()));
            }
            Op::Concat => self.text(".concat"),
            Op::ZExt(width) => self.write(format_args!(".zext {}", width.bits())),
            Op::SExt(width) => self.write(format_args!(".sext {}", width.bits())),
            Op::Trunc(width) => self.write(format_args!(".trunc {}", width.bits())),
            Op::LaneMap { lane, op } => {
                self.write(format_args!(".laneMap {} {}", lane.bits(), binary(*op)));
            }
            Op::ByteSelect => self.text(".byteSelect"),
            Op::Fp(fp) => {
                self.text(".fp ");
                self.fp(fp);
            }
            Op::ReadReg(RegId(reg), width) => {
                self.write(format_args!(".event (.readReg {reg} {})", width.bits()));
            }
            Op::WriteReg(RegId(reg), width) => {
                self.write(format_args!(".event (.writeReg {reg} {})", width.bits()));
            }
            Op::ReadMem(access) => {
                self.text(".event (.readMem ");
                self.access(access);
                self.text(")");
            }
            Op::WriteMem(access) => {
                self.text(".event (.writeMem ");
                self.access(access);
                self.text(")");
            }
            Op::Observe(_) => unreachable!("observer rejected before emission"),
            Op::Havoc(_) => unreachable!("havoc rejected before emission"),
            Op::ReadInput(id, width) => {
                self.write(format_args!(".event (.readInput {id} {})", width.bits()));
            }
            Op::Trap(reason) => {
                self.text(".event (.trap (");
                self.trap_reason(*reason);
                self.text("))");
            }
            Op::Barrier(reason) => match reason {
                BarrierReason::Fence => self.text(".event (.barrier .fence)"),
                BarrierReason::Arch(code) => {
                    self.write(format_args!(".event (.barrier (.arch {code}))"));
                }
            },
            Op::DeviceRead(device, width) => {
                self.write(format_args!(
                    ".event (.deviceRead {device} {})",
                    width.bits()
                ));
            }
            Op::DeviceWrite(device, width) => {
                self.write(format_args!(
                    ".event (.deviceWrite {device} {})",
                    width.bits()
                ));
            }
        }
    }

    fn inst(&mut self, Inst { results, op, args }: &Inst) {
        self.text("{ results := ");
        self.list(results, Self::binding);
        self.text(", op := ");
        self.op(op);
        self.text(", args := ");
        self.list(args, Self::operand);
        self.text(" }");
    }

    fn edge(
        &mut self,
        Edge {
            block: BlockId(block),
            args,
        }: &Edge,
    ) {
        self.write(format_args!("{{ block := {block}, args := "));
        self.list(args, Self::operand);
        self.text(" }");
    }

    fn term(&mut self, term: &Term) {
        match term {
            Term::Jump(edge) => {
                self.text(".jump ");
                self.edge(edge);
            }
            Term::BranchIf { cond, yes, no } => {
                self.text(".branchIf (");
                self.operand(cond);
                self.text(") ");
                self.edge(yes);
                self.text(" ");
                self.edge(no);
            }
            Term::IndirectJump { context, target } => {
                self.text(".indirectJump (");
                self.operand(context);
                self.text(") (");
                self.operand(target);
                self.text(")");
            }
            Term::Call {
                context,
                target,
                continuation,
            } => {
                self.text(".call (");
                self.operand(context);
                self.text(") (");
                self.operand(target);
                self.text(") ");
                self.edge(continuation);
            }
            Term::Return(values) => {
                self.text(".ret ");
                self.list(values, Self::operand);
            }
            Term::TrapExit(reason) => {
                self.text(".trapExit (");
                self.trap_reason(*reason);
                self.text(")");
            }
        }
    }

    fn block(
        &mut self,
        Block {
            params,
            insts,
            term,
        }: &Block,
    ) {
        self.text("{ params := ");
        self.list(params, Self::binding);
        self.text("\n      insts := [");
        if !insts.is_empty() {
            self.text("\n        ");
            self.items(insts, ",\n        ", Self::inst);
            self.text("\n      ");
        }
        self.text("]\n      term := ");
        self.term(term);
        self.text("\n    }");
    }

    fn function(
        &mut self,
        Function {
            name,
            params,
            returns,
            blocks,
        }: &Function,
        ident: &str,
    ) {
        self.write(format_args!("\ndef {ident} : Function := {{\n  name := "));
        self.name(name);
        self.text("\n  params := ");
        self.list(params, Self::binding);
        self.text("\n  returns := ");
        self.list(returns, |emit, width: &Width| {
            emit.write(format_args!("{}", width.bits()))
        });
        self.text("\n  blocks := [\n    ");
        self.items(blocks, ",\n    ", Self::block);
        self.text("\n  ]\n}\n");
    }
}

fn unary(op: Unary) -> &'static str {
    match op {
        Unary::Not => ".not",
        Unary::Neg => ".neg",
        Unary::Clz => ".clz",
        Unary::Ctz => ".ctz",
        Unary::Popcnt => ".popcnt",
    }
}

fn binary(op: Binary) -> &'static str {
    match op {
        Binary::Add => ".add",
        Binary::Sub => ".sub",
        Binary::Mul => ".mul",
        Binary::UDiv => ".udiv",
        Binary::SDiv => ".sdiv",
        Binary::URem => ".urem",
        Binary::SRem => ".srem",
        Binary::And => ".and",
        Binary::Or => ".or",
        Binary::Xor => ".xor",
        Binary::Shl => ".shl",
        Binary::LShr => ".lshr",
        Binary::AShr => ".ashr",
        Binary::Rol => ".rol",
        Binary::Ror => ".ror",
        Binary::Eq => ".eq",
        Binary::Ne => ".ne",
        Binary::ULt => ".ult",
        Binary::ULe => ".ule",
        Binary::SLt => ".slt",
        Binary::SLe => ".sle",
    }
}

fn fp_format(format: FpFormat) -> &'static str {
    match format {
        FpFormat::F32 => ".f32",
        FpFormat::F64 => ".f64",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn definition_names_reject_lean_keywords_but_not_lookalikes() -> Result<(), String> {
        let f = parse("fn @f() -> () { entry: ret }")?;
        assert!(definition(&f, "if").is_err());
        // Command and term tokens of Lean 4.35, listed here independently of `RESERVED`.
        for keyword in ["builtin_initialize", "initialize", "if", "then", "else", "match", "with", "fun", "let",
            "in", "def", "theorem", "example", "structure", "inductive", "where", "do", "by", "import", "namespace",
            "end", "open", "set_option", "section", "variable", "universe", "axiom", "opaque", "abbrev", "class",
            "instance", "deriving", "macro", "syntax", "elab", "return", "for", "while", "mut", "true", "false",
            "Type", "Prop", "Sort"] {
            assert!(RESERVED.contains(&keyword), "{keyword} missing from RESERVED");
        }
        for keyword in RESERVED {
            let error = definition(&f, keyword).expect_err(keyword);
            assert!(error.contains("Lean keyword"), "{error}");
        }
        for name in ["if_", "_if", "If", "theorem2", "exportedFunction"] {
            assert!(definition(&f, name)?.starts_with(&format!("\ndef {name} : Function")), "{name}");
        }
        assert!(definition(&f, "1st").expect_err("leading digit").contains("invalid Lean identifier"));
        Ok(())
    }

    #[test]
    fn definition_names_reject_prelude_and_semantics_declarations() -> Result<(), String> {
        let f = parse("fn @f() -> () { entry: ret }")?;
        // Types, functions, abbreviations, private helpers and derived instances,
        // listed independently of the parser that collects them.
        for name in ["Binding", "Operand", "Op", "Inst", "Edge", "Term", "Block", "Function", "Event", "Word",
            "evalPure", "Memory", "Cells", "InputStream", "Exit", "Final", "State", "Segment", "runSegment",
            "entryState", "runFunction", "validWidth", "stepInst", "instReprBinding", "instDecidableEqWord",
            "instDecidableEqTrapReason"] {
            let error = definition(&f, name).expect_err(name);
            assert!(error.contains("already declared by the CustomIR prelude"), "{error}");
        }
        // Qualified helpers and constructors are not unqualified prelude names.
        for name in ["ofNat", "function", "Functions", "runFunction2", "add", "instReprWidth", "exportedFunction"] {
            assert!(definition(&f, name)?.starts_with(&format!("\ndef {name} : Function")), "{name}");
        }
        Ok(())
    }
}
