//! Proof statements for the executable equality-saturation registry.

use std::fmt::{self, Write as _};

use ir_passes::saturate::RULES;
use ir_passes::saturate::registry::{self, Constructor as C, Form, Rewrite, variable};

use Form::{Atom, List};

/// Emit one standalone Lean 4 `Prop` definition per named rewrite, in `IRRewrite`.
///
/// The propositions quantify over well-sorted matches and arbitrary values for
/// expression metavariables (including opaque boundary values). They retain egglog
/// guards and the host's width, literal, and conversion domains. Any additional
/// right-hand-side domain condition is an obligation, not a match assumption.
/// These statements are not proofs of the rewrites or of the saturation pass.
pub fn obligations() -> Result<String, String> {
    export(RULES, false)
}

/// Emit the obligations and their Lean proofs in one standalone source file.
/// `IRRewrite.all_valid` supplies one checked field per executable registry entry.
/// Checking the file requires Lean, but emitting it does not.
pub fn proved_registry() -> Result<String, String> {
    export(RULES, true)
}

#[derive(Clone, Copy)]
enum LeanConstructor {
    Leaf,
    Literal,
    LiteralOp(&'static str),
    Ones,
    OnesLshr,
    Pow2,
    Unary(&'static str),
    Infix(&'static str),
    Call2(&'static str),
    Rotate(&'static str),
    Equality(&'static str),
    Compare(&'static str),
    Extend(&'static str),
    Concat,
    Low,
    Slice,
    Sign,
    Select,
}

use LeanConstructor::*;

fn constructor(head: &str) -> Option<LeanConstructor> {
    Some(match C::parse(head)? {
        C::Leaf => Leaf,
        C::K => Literal,
        C::KAdd => LiteralOp("+"),
        C::KAnd => LiteralOp("&&&"),
        C::KOr => LiteralOp("|||"),
        C::KShl => LiteralOp("<<<"),
        C::Ones => Ones,
        C::OnesLshr => OnesLshr,
        C::Pow2 => Pow2,
        C::Not => Unary("~~~"),
        C::Neg => Unary("-"),
        C::Add => Infix("+"),
        C::Sub => Infix("-"),
        C::Mul => Infix("*"),
        C::Sdiv => Call2("BitVec.smtSDiv"),
        C::And => Infix("&&&"),
        C::Or => Infix("|||"),
        C::Xor => Infix("^^^"),
        C::Shl => Infix("<<<"),
        C::Lshr => Infix(">>>"),
        C::Ashr => Call2("BitVec.sshiftRight'"),
        C::Rotl => Rotate("BitVec.rotateLeft"),
        C::Rotr => Rotate("BitVec.rotateRight"),
        C::Eq => Equality("="),
        C::Ne => Equality("≠"),
        C::Ult => Compare("BitVec.ult"),
        C::Ule => Compare("BitVec.ule"),
        C::Slt => Compare("BitVec.slt"),
        C::Sle => Compare("BitVec.sle"),
        C::Zext => Extend("BitVec.zeroExtend"),
        C::Sext => Extend("BitVec.signExtend"),
        C::Concat => Concat,
        C::Low => Low,
        C::Slice => Slice,
        C::Sign => Sign,
        C::Select => Select,
    })
}

fn export(source: &str, with_proofs: bool) -> Result<String, String> {
    let rules = registry::parse(source)?;
    let mut out = String::from(concat!(
        "import Init.Data.BitVec.Basic\n\nnamespace IRRewrite\n\nset_option autoImplicit false\n\n",
        include_str!("guards.lean"),
    ));
    for Rewrite {
        name,
        lhs,
        rhs,
        guards,
    } in &rules
    {
        statement(&mut out, name, lhs, rhs, guards).map_err(|error| format!("{name}: {error}"))?;
    }
    out.push_str("\nend IRRewrite\n");
    if with_proofs {
        append_proofs(&mut out, rules.iter().map(|rule| rule.name));
    }
    Ok(out)
}

fn append_proofs<'a>(out: &mut String, rules: impl Iterator<Item = &'a str>) {
    out.push_str(concat!(
        "\nset_option warningAsError true\n\n",
        include_str!("proofs/algebra.lean"),
        include_str!("proofs/shifts.lean"),
        include_str!("proofs/widths.lean"),
        include_str!("proofs/flags.lean"),
        include_str!("proofs/conditional.lean"),
        include_str!("proofs/idioms.lean"),
        include_str!("proofs/arch_arm.lean"),
        include_str!("proofs/arch_mips.lean"),
        include_str!("proofs/arch_x86.lean"),
        "\nnamespace IRRewrite\n\nstructure RegistryValid : Prop where\n",
    ));
    // Generate the certificate from the parsed registry, not the proof files. A
    // new rule without a matching theorem then fails to elaborate in Lean.
    let mut witnesses = String::from("\ntheorem all_valid : RegistryValid where\n");
    for rule in rules {
        let id = rule.replace('-', "_");
        writeln!(out, "  «{id}» : IRRewrite.«{id}»").expect("String write");
        writeln!(witnesses, "  «{id}» := Proofs.«{id}»").expect("String write");
    }
    out.push_str(&witnesses);
    out.push_str("\nend IRRewrite\n");
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Index<'a> {
    Num(u16),
    Var(&'a str),
}

impl fmt::Display for Index<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Num(n) => n.fmt(f),
            Self::Var(name) => write!(f, "n_{name}"),
        }
    }
}

const ONE: Index<'static> = Index::Num(1);

#[derive(Default)]
struct Scope<'a> {
    indices: Vec<&'a str>,
    values: Vec<(&'a str, Index<'a>)>,
    premises: Vec<String>,
    conclusions: Vec<String>,
    rhs: bool,
}

impl<'a> Scope<'a> {
    fn require(&mut self, predicate: String) {
        if self.premises.contains(&predicate) {
            return;
        }
        if !self.rhs {
            self.premises.push(predicate);
        } else if !self.conclusions.contains(&predicate) {
            self.conclusions.push(predicate);
        }
    }

    fn index(&mut self, form: &Form<'a>, bind: bool) -> Result<Index<'a>, String> {
        if let Atom(atom) = form {
            if atom.bytes().all(|c| c.is_ascii_digit()) {
                return atom
                    .parse::<u16>()
                    .map(Index::Num)
                    .map_err(|_| format!("index outside the host u16 domain: {atom}"));
            }
            if variable(atom) && !self.values.iter().any(|&(name, _)| name == *atom) {
                if !self.indices.contains(atom) {
                    if !bind || self.rhs {
                        return Err(format!("unbound integer metavariable: {atom}"));
                    }
                    self.indices.push(atom);
                    self.require(format!("n_{atom} ≤ {}", u16::MAX));
                }
                return Ok(Index::Var(atom));
            }
        }
        Err(format!("unsupported integer index: {form:?}"))
    }

    fn width(&mut self, form: &Form<'a>) -> Result<Index<'a>, String> {
        let width = self.index(form, true)?;
        match width {
            Index::Num(0) => return Err("zero width is not supported by the host".into()),
            Index::Num(_) => {}
            Index::Var(_) => self.require(format!("0 < {width}")),
        }
        Ok(width)
    }

    fn le(&mut self, a: Index<'a>, b: Index<'a>) {
        if a != b && !matches!((a, b), (Index::Num(a), Index::Num(b)) if a <= b) {
            self.require(format!("{a} ≤ {b}"));
        }
    }

    fn guard_arg(&mut self, term: &Form<'a>) -> Result<String, String> {
        if let List(fields) = term
            && let [Atom("+"), a, b] = fields.as_slice()
        {
            // Both addends are nonnegative u16s, so this is also exact in egglog i64.
            return Ok(format!(
                "{} + {}",
                self.index(a, false)?,
                self.index(b, false)?
            ));
        }
        Ok(self.index(term, false)?.to_string())
    }

    fn guard(&mut self, term: &Form<'a>) -> Result<(), String> {
        if let List(fields) = term {
            match fields.as_slice() {
                [Atom(op @ ("<" | "<=" | "=")), a, b] => {
                    let a = self.guard_arg(a)?;
                    let b = self.guard_arg(b)?;
                    let op = if *op == "<=" { "≤" } else { op };
                    self.require(format!("{a} {op} {b}"));
                    return Ok(());
                }
                [Atom(op @ "FactZero"), w, _] => {
                    return self.fact_guard(op, w, None, &fields[2..]);
                }
                [Atom(op @ ("FactAndIdentity" | "FactOrIdentity" | "FactDisjoint")), w, _, _] => {
                    return self.fact_guard(op, w, None, &fields[2..]);
                }
                [Atom(op @ ("FactZeroExt" | "FactSignExt")), w, k, _] => {
                    return self.fact_guard(op, w, Some(k), &fields[3..]);
                }
                _ => {}
            }
        }
        Err(format!("unsupported guard: {term:?}"))
    }

    fn fact_guard(
        &mut self,
        op: &str,
        width: &Form<'a>,
        narrow: Option<&Form<'a>>,
        args: &[Form<'a>],
    ) -> Result<(), String> {
        let w = self.index(width, false)?;
        self.require(format!("{w} ≤ 64"));
        let mut predicate = op.to_owned();
        if let Some(narrow) = narrow {
            let k = self.index(narrow, false)?;
            self.require(format!("0 < {k}"));
            self.require(format!("{k} < {w}"));
            write!(predicate, " {k}").expect("String write");
        }
        for arg in args {
            let Atom(name) = arg else {
                return Err(format!(
                    "expected fact guard expression metavariable: {arg:?}"
                ));
            };
            if self.value(name, None)? != w {
                return Err(format!("inconsistent fact guard expression width: {name}"));
            }
            write!(predicate, " v_{name}").expect("String write");
        }
        self.require(predicate);
        Ok(())
    }

    fn value(&mut self, name: &'a str, expected: Option<Index<'a>>) -> Result<Index<'a>, String> {
        if let Some(&(_, width)) = self.values.iter().find(|&&(var, _)| var == name) {
            return Ok(width);
        }
        if let Some(width) = expected
            && !self.rhs
            && variable(name)
            && !self.indices.contains(&name)
        {
            self.values.push((name, width));
            return Ok(width);
        }
        Err(format!(
            "unbound or invalid expression metavariable: {name}"
        ))
    }

    fn term(
        &mut self,
        term: &Form<'a>,
        expected: Option<Index<'a>>,
        out: &mut String,
    ) -> Result<Index<'a>, String> {
        let actual = match term {
            Atom(name) => {
                let w = self.value(name, expected)?;
                write!(out, "v_{name}").expect("String write");
                w
            }
            List(fields) => self.application(fields, out)?,
        };
        if let Some(want) = expected
            && actual != want
        {
            return Err(format!(
                "inconsistent expression width: expected {want}, got {actual}"
            ));
        }
        Ok(actual)
    }

    fn arg(&mut self, term: &Form<'a>, width: Index<'a>, out: &mut String) -> Result<(), String> {
        self.term(term, Some(width), out)?;
        Ok(())
    }

    fn application(&mut self, fields: &[Form<'a>], out: &mut String) -> Result<Index<'a>, String> {
        let [Atom(head), width, args @ ..] = fields else {
            return Err(format!("unsupported expression: {fields:?}"));
        };
        let kind = constructor(head).ok_or_else(|| format!("unknown E constructor: {head}"))?;
        let w = self.width(width)?;
        out.push('(');
        let result = match (kind, args) {
            (Literal, [k]) => {
                let k = self.index(k, true)?;
                // Zero and one fit every positive width.
                if !matches!(k, Index::Num(0 | 1))
                    && !matches!((w, k), (Index::Num(w), Index::Num(k)) if w >= 16 || k >> w == 0)
                {
                    self.require(format!("{k} < 2 ^ {w}"));
                }
                write!(out, "BitVec.ofNat {w} {k}").expect("String write");
                w
            }
            (LiteralOp(op), [a, b]) => {
                let a = self.index(a, true)?;
                let b = self.index(b, true)?;
                // Both inputs are exact u16 indices, not E operands. Truncate
                // the result to w; the natural shift count is never truncated.
                if op == "<<<" {
                    write!(out, "BitVec.ofNat {w} {a} <<< ({b} : Nat)").expect("String write");
                } else {
                    write!(out, "BitVec.ofNat {w} ({a} {op} {b})").expect("String write");
                }
                w
            }
            (Ones, []) => {
                write!(out, "BitVec.allOnes {w}").expect("String write");
                w
            }
            (OnesLshr, [k]) => {
                let k = self.index(k, true)?;
                write!(out, "BitVec.allOnes {w} >>> ({k} : Nat)").expect("String write");
                w
            }
            (Pow2, [k]) => {
                write!(out, "BitVec.ofNat {w} (2 ^ ").expect("String write");
                if let List(fields) = k
                    && let [Atom("-"), base, Atom("1")] = fields.as_slice()
                {
                    let base = self.index(base, false)?;
                    // This makes natural subtraction agree with egglog's i64 subtraction.
                    if !matches!(base, Index::Num(1..)) {
                        self.require(format!("0 < {base}"));
                    }
                    self.require(format!("({base} - 1) < {w}"));
                    write!(out, "({base} - 1)").expect("String write");
                } else {
                    let k = self.index(k, true)?;
                    self.require(format!("{k} < {w}"));
                    write!(out, "{k}").expect("String write");
                }
                out.push(')');
                w
            }
            (Unary(op), [a]) => {
                out.push_str(op);
                self.arg(a, w, out)?;
                w
            }
            (Infix(op), [a, b]) => {
                self.arg(a, w, out)?;
                write!(out, " {op} ").expect("String write");
                self.arg(b, w, out)?;
                w
            }
            (Call2(op) | Rotate(op) | Compare(op), [a, b]) => {
                if matches!(kind, Compare(_)) {
                    out.push_str("BitVec.ofBool (");
                }
                write!(out, "{op} ").expect("String write");
                self.arg(a, w, out)?;
                if matches!(kind, Rotate(_)) {
                    out.push_str(" (BitVec.toNat ");
                    self.arg(b, w, out)?;
                    out.push(')');
                } else {
                    out.push(' ');
                    self.arg(b, w, out)?;
                }
                if matches!(kind, Compare(_)) {
                    out.push(')');
                    ONE
                } else {
                    w
                }
            }
            (Equality(op), [a, b]) => {
                out.push_str("BitVec.ofBool (decide (");
                self.arg(a, w, out)?;
                write!(out, " {op} ").expect("String write");
                self.arg(b, w, out)?;
                out.push_str("))");
                ONE
            }
            (Extend(op), [src, a]) => {
                let src = self.width(src)?;
                self.le(src, w);
                write!(out, "{op} {w} ").expect("String write");
                self.arg(a, src, out)?;
                w
            }
            (Concat, [high, low, a, b]) => {
                let high = self.width(high)?;
                let low = self.width(low)?;
                if !matches!((high, low, w), (Index::Num(h), Index::Num(l), Index::Num(w))
                    if u32::from(h) + u32::from(l) == u32::from(w))
                {
                    self.require(format!("{high} + {low} = {w}"));
                }
                write!(out, "BitVec.zeroExtend {w} (BitVec.append ").expect("String write");
                self.arg(a, high, out)?;
                out.push(' ');
                self.arg(b, low, out)?;
                out.push(')');
                w
            }
            (Low, [src, a]) => {
                let src = self.width(src)?;
                self.le(w, src);
                write!(out, "BitVec.truncate {w} ").expect("String write");
                self.arg(a, src, out)?;
                w
            }
            (Slice, [src, lo, a]) => {
                let src = self.width(src)?;
                let lo = self.index(lo, true)?;
                self.require(format!("{lo} + {w} ≤ {src}"));
                write!(out, "BitVec.extractLsb' {lo} {w} ").expect("String write");
                self.arg(a, src, out)?;
                w
            }
            (Sign, [a]) => {
                out.push_str("BitVec.ofBool (BitVec.msb ");
                self.arg(a, w, out)?;
                out.push(')');
                ONE
            }
            (Select, [c, a, b]) => {
                out.push_str("if BitVec.getLsbD ");
                self.arg(c, ONE, out)?;
                out.push_str(" 0 then ");
                self.arg(a, w, out)?;
                out.push_str(" else ");
                self.arg(b, w, out)?;
                w
            }
            _ => return Err(format!("unsupported expression: {fields:?}")),
        };
        out.push(')');
        Ok(result)
    }
}

fn statement<'a>(
    out: &mut String,
    name: &str,
    lhs: &Form<'a>,
    rhs: &Form<'a>,
    guards: &[Form<'a>],
) -> Result<(), String> {
    let mut scope = Scope::default();
    let mut left = String::new();
    let mut right = String::new();
    let width = scope.term(lhs, None, &mut left)?;
    for guard in guards {
        scope.guard(guard)?;
    }
    scope.rhs = true;
    scope.arg(rhs, width, &mut right)?;

    out.push_str("\ndef «");
    for c in name.chars() {
        out.push(if c == '-' { '_' } else { c });
    }
    out.push_str("» : Prop :=\n  ");
    if !scope.indices.is_empty() || !scope.values.is_empty() {
        out.push('∀');
        for n in scope.indices {
            write!(out, " (n_{n} : Nat)").expect("String write");
        }
        for (v, width) in scope.values {
            write!(out, " (v_{v} : BitVec {width})").expect("String write");
        }
        out.push_str(",\n    ");
    }
    for premise in scope.premises {
        writeln!(out, "{premise} →").expect("String write");
        out.push_str("    ");
    }
    for conclusion in scope.conclusions {
        write!(out, "{conclusion} ∧ ").expect("String write");
    }
    writeln!(out, "{left} = {right}").expect("String write");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unsupported_registry_forms_fail_closed() {
        for (from, to) in [
            ("(rewrite (Xor w a b)", "(birewrite (Xor w a b)"),
            ("; rule: xor-commute", "; not a label"),
            ("; rule: xor-zero", "; rule: xor-self"),
            ("(Leaf i64 i64 :cost 0)", "(Unexpected i64 i64 :cost 0)"),
            ("(Shl i64 E E)", "(Shl E E E)"),
            ("(Xor w b a)", "(Unknown w b a)"),
            ("(Xor w b a)", "(Xor w b unbound)"),
            ("(Xor w b a)", "(Xor fresh b a)"),
            ("(Xor w b a)", "(Eq w b a)"),
            ("(<= w k)", "(> w k)"),
            ("(<= w k)", "(<= w not_matched)"),
            ("(+ k j)", "(- k j)"),
            ("(Pow2 w (- n 1))", "(Pow2 w (- n 2))"),
            ("(Pow2 w (- n 1))", "(Pow2 w (- unbound 1))"),
            ("(FactZero w b)", "(FactUnknown w b)"),
            ("(FactZero w b)", "(FactZero w)"),
            ("(FactZero w b)", "(FactZero w fresh)"),
            ("(FactZero w b)", "(FactZero w (K w 0))"),
            ("(FactZero w b)", "(FactZero 1 b)"),
            ("(FactZeroExt w k a)", "(FactZeroExt w fresh a)"),
            ("(KAdd w c d)", "(KAdd w c x)"),
            ("(KAnd w c d)", "(KAnd w c 65536)"),
            ("(KOr w c d)", "(KOr w c -1)"),
            ("(KShl w c k)", "(KShl w c (+ k 1))"),
        ] {
            assert!(
                RULES.contains(from),
                "control no longer changes the registry: {from}"
            );
            assert!(
                export(&RULES.replacen(from, to, 1), false).is_err(),
                "accepted: {to}"
            );
        }
        assert!(export(&format!("{RULES}\n(let hidden (K 1 0))"), false).is_err());
    }
}
