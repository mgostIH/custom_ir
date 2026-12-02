//! Proof statements for the executable equality-saturation registry.

use std::fmt::{self, Write as _};

use ir_passes::saturate::RULES;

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

#[derive(Debug)]
enum Form<'a> {
    Atom(&'a str),
    List(Vec<Form<'a>>),
}

#[derive(Debug)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
    Label(&'a str),
}

struct Reader<'a>(&'a str);

impl<'a> Reader<'a> {
    fn token(&mut self) -> Option<Token<'a>> {
        loop {
            self.0 = self.0.trim_start();
            match self.0.as_bytes().first()? {
                b'(' => {
                    self.0 = &self.0[1..];
                    return Some(Token::Open);
                }
                b')' => {
                    self.0 = &self.0[1..];
                    return Some(Token::Close);
                }
                b';' => {
                    let end = self.0.find('\n').unwrap_or(self.0.len());
                    let (comment, rest) = self.0.split_at(end);
                    self.0 = rest;
                    if let Some(label) = comment[1..].trim_start().strip_prefix("rule:") {
                        return Some(Token::Label(label.trim()));
                    }
                }
                _ => {
                    let end = self
                        .0
                        .find(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ';'))
                        .unwrap_or(self.0.len());
                    let (atom, rest) = self.0.split_at(end);
                    self.0 = rest;
                    return Some(Token::Atom(atom));
                }
            }
        }
    }

    fn list(&mut self) -> Result<Vec<Form<'a>>, String> {
        let mut fields = Vec::new();
        loop {
            match self.token() {
                Some(Token::Open) => fields.push(Form::List(self.list()?)),
                Some(Token::Atom(atom)) => fields.push(Form::Atom(atom)),
                Some(Token::Close) => return Ok(fields),
                Some(Token::Label(name)) => return Err(format!("misplaced rule label: {name}")),
                None => return Err("unclosed egglog form".into()),
            }
        }
    }
}

use Form::{Atom, List};

#[derive(Clone, Copy)]
enum Constructor {
    Leaf,
    Literal,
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
    Low,
    Slice,
    Sign,
    Select,
}

use Constructor::*;

const CONSTRUCTORS: &[(&str, Constructor)] = &[
    ("Leaf", Leaf),
    ("K", Literal),
    ("Ones", Ones),
    ("OnesLshr", OnesLshr),
    ("Pow2", Pow2),
    ("Not", Unary("~~~")),
    ("Neg", Unary("-")),
    ("Add", Infix("+")),
    ("Sub", Infix("-")),
    ("Mul", Infix("*")),
    ("And", Infix("&&&")),
    ("Or", Infix("|||")),
    ("Xor", Infix("^^^")),
    ("Shl", Infix("<<<")),
    ("Lshr", Infix(">>>")),
    ("Ashr", Call2("BitVec.sshiftRight'")),
    ("Rotl", Rotate("BitVec.rotateLeft")),
    ("Rotr", Rotate("BitVec.rotateRight")),
    ("Eq", Equality("=")),
    ("Ne", Equality("≠")),
    ("Ult", Compare("BitVec.ult")),
    ("Ule", Compare("BitVec.ule")),
    ("Slt", Compare("BitVec.slt")),
    ("Sle", Compare("BitVec.sle")),
    ("Zext", Extend("BitVec.zeroExtend")),
    ("Sext", Extend("BitVec.signExtend")),
    ("Low", Low),
    ("Slice", Slice),
    ("Sign", Sign),
    ("Select", Select),
];

impl Constructor {
    fn signature(self) -> &'static [&'static str] {
        match self {
            Leaf | Literal | OnesLshr | Pow2 => &["i64", "i64", ":cost", "0"],
            Ones => &["i64", ":cost", "0"],
            Unary(_) | Sign => &["i64", "E"],
            Infix(_) | Call2(_) | Rotate(_) | Equality(_) | Compare(_) => &["i64", "E", "E"],
            Extend(_) | Low => &["i64", "i64", "E"],
            Slice => &["i64", "i64", "i64", "E"],
            Select => &["i64", "E", "E", "E"],
        }
    }
}

fn constructor(head: &str) -> Option<Constructor> {
    CONSTRUCTORS
        .iter()
        .find_map(|&(name, kind)| (name == head).then_some(kind))
}

fn validate_datatype(fields: &[Form<'_>]) -> Result<(), String> {
    let mut declared = Vec::with_capacity(CONSTRUCTORS.len());
    for field in fields {
        let List(signature) = field else {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        };
        let [Atom(name), args @ ..] = signature.as_slice() else {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        };
        let kind = constructor(name).ok_or_else(|| format!("unknown E constructor: {name}"))?;
        let signature = kind.signature();
        if declared.contains(name)
            || args.len() != signature.len()
            || !args
                .iter()
                .zip(signature)
                .all(|(arg, want)| matches!(arg, Atom(got) if got == want))
        {
            return Err(format!("unsupported E constructor declaration: {field:?}"));
        }
        declared.push(*name);
    }
    if declared.len() != CONSTRUCTORS.len() {
        return Err("missing declaration in egglog datatype E".into());
    }
    Ok(())
}

fn export(source: &str, with_proofs: bool) -> Result<String, String> {
    let mut reader = Reader(source);
    let mut datatype = false;
    let mut root = false;
    let mut pending = None;
    let mut names = Vec::new();
    let mut out = String::from(
        "import Init.Data.BitVec.Basic\n\nnamespace IRRewrite\n\nset_option autoImplicit false\n",
    );
    while let Some(token) = reader.token() {
        match token {
            Token::Label(name)
                if root && pending.is_none() && !names.contains(&name) && valid_label(name) =>
            {
                pending = Some(name);
            }
            Token::Open => {
                let form = reader.list()?;
                match form.as_slice() {
                    [Atom("datatype"), Atom("E"), fields @ ..]
                        if !datatype && pending.is_none() =>
                    {
                        validate_datatype(fields)?;
                        datatype = true;
                    }
                    [
                        Atom("function"),
                        Atom("Root"),
                        List(args),
                        Atom("E"),
                        Atom(":no-merge"),
                    ] if datatype
                        && !root
                        && pending.is_none()
                        && matches!(args.as_slice(), [Atom("i64")]) =>
                    {
                        root = true;
                    }
                    [Atom("rewrite"), rest @ ..] if let Some(name) = pending.take() => {
                        match rest {
                            [lhs @ List(_), rhs] => statement(&mut out, name, lhs, rhs, &[]),
                            [lhs @ List(_), rhs, Atom(":when"), List(guards)] => {
                                statement(&mut out, name, lhs, rhs, guards)
                            }
                            _ => Err("unsupported rewrite form".into()),
                        }
                        .map_err(|error| format!("{name}: {error}"))?;
                        names.push(name);
                    }
                    _ => return Err(format!("unsupported or unlabelled egglog form: {form:?}")),
                }
            }
            Token::Label(_) | Token::Close | Token::Atom(_) => {
                return Err(format!("unexpected egglog token: {token:?}"));
            }
        }
    }
    if pending.is_some() || names.is_empty() {
        return Err("empty registry or rule label without a rewrite".into());
    }
    out.push_str("\nend IRRewrite\n");
    if with_proofs {
        append_proofs(&mut out, &names);
    }
    Ok(out)
}

fn append_proofs(out: &mut String, rules: &[&str]) {
    out.push_str(concat!(
        "\nset_option warningAsError true\n\n",
        include_str!("proofs/algebra.lean"),
        include_str!("proofs/shifts.lean"),
        include_str!("proofs/widths.lean"),
        include_str!("proofs/flags.lean"),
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

fn valid_label(name: &str) -> bool {
    name.split('-').all(|segment| {
        !segment.is_empty()
            && segment
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit())
    })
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

fn variable(name: &str) -> bool {
    name.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
        && name
            .bytes()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
}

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
        if let List(fields) = term
            && let [Atom(op @ ("<" | "<=" | "=")), a, b] = fields.as_slice()
        {
            let a = self.guard_arg(a)?;
            let b = self.guard_arg(b)?;
            let op = if *op == "<=" { "≤" } else { op };
            self.require(format!("{a} {op} {b}"));
            return Ok(());
        }
        Err(format!("unsupported guard: {term:?}"))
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
