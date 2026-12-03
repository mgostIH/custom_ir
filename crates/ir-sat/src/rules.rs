//! SAT validation of concrete index assignments for the executable rewrite registry.
//!
//! A successful check quantifies over expression metavariables at the selected
//! widths, not over other index assignments or over saturation itself.

use std::borrow::Cow;
use std::collections::BTreeMap;
use std::mem;

use ir_core::ast::{Binary, Bits, Op, Unary, Width};
use ir_passes::saturate::RULES;
use ir_passes::saturate::registry::{self, Constructor as C, Form, Rewrite, variable};

use Form::{Atom, List};

use crate::{Aig, Cdcl, Lit, Word, blast};

pub struct RuleRegistry<'a> {
    rules: Vec<Rule<'a>>,
}

impl RuleRegistry<'static> {
    pub fn executable() -> Result<Self, String> {
        Self::parse(RULES)
    }
}

impl<'a> RuleRegistry<'a> {
    /// Parse the entire registry, including rules that will not be instantiated.
    pub fn parse(source: &'a str) -> Result<Self, String> {
        let rules = registry::parse(source)?
            .into_iter()
            .map(|rewrite| {
                Rule::parse(&rewrite).map_err(|error| format!("{}: {error}", rewrite.name))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self { rules })
    }

    pub fn rules(&self) -> &[Rule<'a>] {
        &self.rules
    }

    pub fn validate(&self, name: &str, indices: &[(&str, u16)]) -> Result<RuleValidation, String> {
        self.rules
            .iter()
            .find(|rule| rule.name == name)
            .ok_or_else(|| format!("unknown rewrite: {name}"))?
            .validate(indices)
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum RuleValidation {
    /// There is a satisfying match, and its bitvector disequality is UNSAT.
    Equivalent,
    /// No match satisfies the host domain and guards at these indices.
    NotApplicable,
    /// An input satisfying all guards makes the bitvector disequality SAT.
    Counterexample(RuleCounterexample),
}

#[derive(Debug, Eq, PartialEq)]
pub struct RuleCounterexample {
    pub inputs: BTreeMap<String, Bits>,
    pub lhs: Bits,
    pub rhs: Bits,
}

pub struct Rule<'a> {
    name: &'a str,
    indices: Vec<&'a str>,
    values: Vec<(&'a str, Index)>,
    lhs: Term,
    rhs: Term,
    match_domain: Vec<Domain>,
    rhs_domain: Vec<Domain>,
    facts: Vec<FactGuard>,
}

impl<'a> Rule<'a> {
    fn parse(rewrite: &Rewrite<'a>) -> Result<Self, String> {
        let mut scope = Scope::default();
        let (lhs, width) = scope.term(&rewrite.lhs, None)?;
        for guard in &rewrite.guards {
            scope.guard(guard)?;
        }
        let match_domain = mem::take(&mut scope.domain);
        scope.rhs = true;
        let rhs = scope.arg(&rewrite.rhs, width)?;
        Ok(Self {
            name: rewrite.name,
            indices: scope.indices,
            values: scope.values,
            lhs,
            rhs,
            match_domain,
            rhs_domain: scope.domain,
            facts: scope.facts,
        })
    }

    pub fn name(&self) -> &'a str {
        self.name
    }

    /// Integer metavariables bound by the left-hand side, in source order.
    pub fn indices(&self) -> &[&'a str] {
        &self.indices
    }

    /// Check one fully specified instance. Missing, duplicate, or unknown indices
    /// are errors. An ill-defined RHS of an applicable match is also an error;
    /// it cannot make a rule pass vacuously.
    pub fn validate(&self, bindings: &[(&str, u16)]) -> Result<RuleValidation, String> {
        self.validate_instance(bindings)
            .map_err(|error| format!("{}: {error}", self.name))
    }

    fn validate_instance(&self, bindings: &[(&str, u16)]) -> Result<RuleValidation, String> {
        let indices = self.bind(bindings)?;
        if !self
            .match_domain
            .iter()
            .all(|domain| domain.holds(&indices))
        {
            return Ok(RuleValidation::NotApplicable);
        }
        if let Some(domain) = self
            .rhs_domain
            .iter()
            .find(|domain| !domain.holds(&indices))
        {
            return Err(format!("right-hand-side host domain violation: {domain:?}"));
        }

        let mut aig = Aig::default();
        let inputs: Vec<_> = self
            .values
            .iter()
            .map(|&(_, width)| aig.fresh(width.width(&indices)))
            .collect();
        let lhs = self.lhs.word(&mut aig, &indices, &inputs)?;
        let rhs = self.rhs.word(&mut aig, &indices, &inputs)?;
        if lhs.len() != rhs.len() {
            return Err("bit-blasted result widths differ".into());
        }
        let mut differs = Lit::FALSE;
        for (&a, &b) in lhs.iter().zip(rhs.iter()) {
            let bit = aig.xor(a, b);
            differs = aig.or(differs, bit);
        }
        let model = if self.facts.is_empty() {
            if differs == Lit::FALSE {
                return Ok(RuleValidation::Equivalent);
            }
            aig.solve(&[differs])?
        } else {
            let mut assumptions = Vec::new();
            for fact in &self.facts {
                fact.append(&mut aig, &indices, &inputs, &mut assumptions);
            }
            let mut solver = aig.encode::<Cdcl>()?;
            if solver.solve(&assumptions)?.is_none() {
                return Ok(RuleValidation::NotApplicable);
            }
            assumptions.push(differs);
            solver.solve(&assumptions)?
        };
        let Some(model) = model else {
            return Ok(RuleValidation::Equivalent);
        };
        Ok(RuleValidation::Counterexample(RuleCounterexample {
            inputs: self
                .values
                .iter()
                .zip(&inputs)
                .map(|(&(name, _), word)| (name.into(), model.bits(word)))
                .collect(),
            lhs: model.bits(&lhs),
            rhs: model.bits(&rhs),
        }))
    }

    fn bind(&self, bindings: &[(&str, u16)]) -> Result<Vec<u16>, String> {
        if let Some((name, _)) = bindings
            .iter()
            .find(|(name, _)| !self.indices.contains(name))
        {
            return Err(format!("unknown integer metavariable: {name}"));
        }
        self.indices
            .iter()
            .map(|&name| {
                let mut values = bindings.iter().filter(|&&(key, _)| key == name);
                let &(_, value) = values.next().ok_or_else(|| {
                    format!("missing assignment for integer metavariable: {name}")
                })?;
                if values.next().is_some() {
                    return Err(format!(
                        "duplicate assignment for integer metavariable: {name}"
                    ));
                }
                Ok(value)
            })
            .collect()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Index {
    Number(u16),
    Variable(usize),
}

const ONE: Index = Index::Number(1);

impl Index {
    fn get(self, indices: &[u16]) -> u16 {
        match self {
            Self::Number(n) => n,
            Self::Variable(slot) => indices[slot],
        }
    }

    fn width(self, indices: &[u16]) -> Width {
        Width::new(self.get(indices)).expect("width checked before lowering")
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Exponent {
    Index(Index),
    MinusOne(Index),
}

impl Exponent {
    fn get(self, indices: &[u16]) -> Option<u16> {
        match self {
            Self::Index(n) => Some(n.get(indices)),
            Self::MinusOne(n) => n.get(indices).checked_sub(1),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GuardArg {
    Index(Index),
    Sum(Index, Index),
}

impl GuardArg {
    fn get(self, indices: &[u16]) -> u32 {
        match self {
            Self::Index(a) => u32::from(a.get(indices)),
            Self::Sum(a, b) => u32::from(a.get(indices)) + u32::from(b.get(indices)),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Comparison {
    Less,
    AtMost,
    Equal,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Domain {
    Positive(Index),
    AtMost(Index, Index),
    LiteralFits { value: Index, width: Index },
    PowerFits { exponent: Exponent, width: Index },
    SliceFits { lo: Index, out: Index, input: Index },
    Guard(GuardArg, Comparison, GuardArg),
}

impl Domain {
    fn holds(self, indices: &[u16]) -> bool {
        match self {
            Self::Positive(w) => w.get(indices) > 0,
            Self::AtMost(a, b) => a.get(indices) <= b.get(indices),
            Self::LiteralFits { value, width } => {
                let width = width.get(indices);
                width >= u16::BITS as u16 || value.get(indices) >> width == 0
            }
            Self::PowerFits { exponent, width } => exponent
                .get(indices)
                .is_some_and(|k| k < width.get(indices)),
            Self::SliceFits { lo, out, input } => {
                u32::from(lo.get(indices)) + u32::from(out.get(indices))
                    <= u32::from(input.get(indices))
            }
            Self::Guard(a, cmp, b) => {
                let (a, b) = (a.get(indices), b.get(indices));
                match cmp {
                    Comparison::Less => a < b,
                    Comparison::AtMost => a <= b,
                    Comparison::Equal => a == b,
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum FactGuard {
    Zero(usize),
    AndIdentity(usize, usize),
    OrIdentity(usize, usize),
    Disjoint(usize, usize),
    ZeroExt(Index, usize),
    SignExt(Index, usize),
}

impl FactGuard {
    /// A known-zero/one mask certifies the corresponding concrete bits. Check
    /// those bit conditions directly, not the equality of the rewrite terms.
    fn append(self, aig: &mut Aig, indices: &[u16], inputs: &[Word], out: &mut Vec<Lit>) {
        match self {
            Self::Zero(a) => out.extend(inputs[a].iter().map(|&bit| !bit)),
            Self::AndIdentity(a, b) => out.extend(
                inputs[a]
                    .iter()
                    .zip(&inputs[b])
                    .map(|(&a, &b)| aig.or(!a, b)),
            ),
            Self::OrIdentity(a, b) => out.extend(
                inputs[a]
                    .iter()
                    .zip(&inputs[b])
                    .map(|(&a, &b)| aig.or(a, !b)),
            ),
            Self::Disjoint(a, b) => out.extend(
                inputs[a]
                    .iter()
                    .zip(&inputs[b])
                    .map(|(&a, &b)| aig.or(!a, !b)),
            ),
            Self::ZeroExt(k, a) => {
                out.extend(
                    inputs[a][usize::from(k.get(indices))..]
                        .iter()
                        .map(|&bit| !bit),
                );
            }
            Self::SignExt(k, a) => {
                let k = usize::from(k.get(indices));
                let sign = inputs[a][k - 1];
                out.extend(inputs[a][k..].iter().map(|&bit| !aig.xor(bit, sign)));
            }
        }
    }
}

enum Literal {
    Small(Index),
    Ones,
    OnesLshr(Index),
    Power(Exponent),
}

impl Literal {
    fn bits(&self, width: Width, indices: &[u16]) -> Bits {
        match *self {
            Self::Small(k) => Bits::from_u64(width, k.get(indices).into()),
            Self::Ones => Bits::low_ones(width, width.bits()),
            Self::OnesLshr(k) => Bits::low_ones(width, width.bits().saturating_sub(k.get(indices))),
            Self::Power(k) => k
                .get(indices)
                .and_then(|bit| Bits::one_hot(width, bit))
                .expect("power checked before lowering"),
        }
    }
}

enum LiteralOp {
    Add,
    And,
    Or,
    Shl,
}

impl LiteralOp {
    fn word(&self, width: Width, c: u16, k: u16) -> Word {
        let (value, offset) = match self {
            Self::Add => (u32::from(c) + u32::from(k), 0),
            Self::And => (u32::from(c & k), 0),
            Self::Or => (u32::from(c | k), 0),
            Self::Shl => (u32::from(c), k),
        };
        let w = usize::from(width.bits());
        let offset = usize::from(offset).min(w);
        let count = (u32::BITS - value.leading_zeros()) as usize;
        let mut word = Vec::with_capacity(w);
        word.resize(offset, Lit::FALSE);
        word.extend((0..count.min(w - offset)).map(|i| Lit::constant(value >> i & 1 != 0)));
        word.resize(w, Lit::FALSE);
        word
    }
}

#[derive(Clone, Copy)]
enum Conversion {
    ZeroExtend,
    SignExtend,
    Low,
}

enum UnaryOp {
    Ir(Unary),
    Convert(Conversion, Index),
    Slice { out: Index, lo: Index },
    Sign(Index),
}

impl UnaryOp {
    fn op(&self, indices: &[u16]) -> Op {
        match *self {
            Self::Ir(op) => Op::Unary(op),
            Self::Convert(kind, out) => {
                let w = out.width(indices);
                match kind {
                    Conversion::ZeroExtend => Op::ZExt(w),
                    Conversion::SignExtend => Op::SExt(w),
                    Conversion::Low => Op::Trunc(w),
                }
            }
            Self::Slice { out, lo } => Op::Extract {
                lo: lo.get(indices),
                width: out.width(indices),
            },
            Self::Sign(w) => Op::Extract {
                lo: w.get(indices) - 1,
                width: Width::B1,
            },
        }
    }
}

enum Term {
    Value(usize),
    Literal(Index, Literal),
    DerivedLiteral(Index, LiteralOp, [Index; 2]),
    Unary(UnaryOp, Box<Term>),
    Binary(Binary, Box<[Term; 2]>),
    Concat(Box<[Term; 2]>),
    Select(Box<[Term; 3]>),
}

impl Term {
    fn word<'w>(
        &self,
        aig: &mut Aig,
        indices: &[u16],
        inputs: &'w [Word],
    ) -> Result<Cow<'w, [Lit]>, String> {
        let results = match self {
            Self::Value(slot) => return Ok(Cow::Borrowed(&inputs[*slot])),
            Self::Literal(w, lit) => {
                return Ok(Cow::Owned(Aig::constant(
                    &lit.bits(w.width(indices), indices),
                )));
            }
            Self::DerivedLiteral(w, op, [c, k]) => {
                return Ok(Cow::Owned(op.word(
                    w.width(indices),
                    c.get(indices),
                    k.get(indices),
                )));
            }
            Self::Unary(op, a) => {
                let a = a.word(aig, indices, inputs)?;
                blast(aig, &op.op(indices), &[&a])?
            }
            Self::Binary(op, pair) => {
                let a = pair[0].word(aig, indices, inputs)?;
                let b = pair[1].word(aig, indices, inputs)?;
                blast(aig, &Op::Binary(*op), &[&a, &b])?
            }
            Self::Concat(parts) => {
                let hi = parts[0].word(aig, indices, inputs)?;
                let lo = parts[1].word(aig, indices, inputs)?;
                return Ok(Cow::Owned(lo.iter().chain(hi.iter()).copied().collect()));
            }
            Self::Select(terms) => {
                let c = terms[0].word(aig, indices, inputs)?;
                let a = terms[1].word(aig, indices, inputs)?;
                let b = terms[2].word(aig, indices, inputs)?;
                blast(aig, &Op::Select, &[&c, &a, &b])?
            }
        };
        let [word]: [Word; 1] = results
            .try_into()
            .map_err(|_| "rewrite constructor must have one bit-blasted result")?;
        Ok(Cow::Owned(word))
    }
}

#[derive(Default)]
struct Scope<'a> {
    indices: Vec<&'a str>,
    values: Vec<(&'a str, Index)>,
    domain: Vec<Domain>,
    facts: Vec<FactGuard>,
    rhs: bool,
}

impl<'a> Scope<'a> {
    fn require(&mut self, domain: Domain) {
        if !self.domain.contains(&domain) {
            self.domain.push(domain);
        }
    }

    fn index(&mut self, form: &Form<'a>, bind: bool) -> Result<Index, String> {
        let Atom(name) = *form else {
            return Err(format!("unsupported integer index: {form:?}"));
        };
        if name.bytes().all(|b| b.is_ascii_digit()) {
            return name
                .parse()
                .map(Index::Number)
                .map_err(|_| format!("integer outside the host u16 domain: {name}"));
        }
        if !variable(name) || self.values.iter().any(|&(v, _)| v == name) {
            return Err(format!("invalid integer metavariable: {name}"));
        }
        if let Some(slot) = self.indices.iter().position(|&n| n == name) {
            return Ok(Index::Variable(slot));
        }
        if self.rhs || !bind {
            return Err(format!("unbound integer metavariable: {name}"));
        }
        let slot = self.indices.len();
        self.indices.push(name);
        Ok(Index::Variable(slot))
    }

    fn width(&mut self, form: &Form<'a>) -> Result<Index, String> {
        let width = self.index(form, true)?;
        match width {
            Index::Number(0) => return Err("zero width is not supported by the host".into()),
            Index::Number(_) => {}
            Index::Variable(_) => self.require(Domain::Positive(width)),
        }
        Ok(width)
    }

    fn guard_arg(&mut self, form: &Form<'a>) -> Result<GuardArg, String> {
        if let List(fields) = form
            && let [Atom("+"), a, b] = fields.as_slice()
        {
            return Ok(GuardArg::Sum(self.index(a, false)?, self.index(b, false)?));
        }
        Ok(GuardArg::Index(self.index(form, false)?))
    }

    fn guard(&mut self, form: &Form<'a>) -> Result<(), String> {
        let List(fields) = form else {
            return Err(format!("unsupported guard: {form:?}"));
        };
        if self.fact_guard(fields)? {
            return Ok(());
        }
        let [Atom(op), a, b] = fields.as_slice() else {
            return Err(format!("unsupported guard: {form:?}"));
        };
        let op = match *op {
            "<" => Comparison::Less,
            "<=" => Comparison::AtMost,
            "=" => Comparison::Equal,
            _ => return Err(format!("unsupported guard: {form:?}")),
        };
        let a = self.guard_arg(a)?;
        let b = self.guard_arg(b)?;
        self.require(Domain::Guard(a, op, b));
        Ok(())
    }

    fn fact_guard(&mut self, fields: &[Form<'a>]) -> Result<bool, String> {
        let fact = match fields {
            [Atom("FactZero"), w, a] => {
                let w = self.fact_width(w)?;
                FactGuard::Zero(self.fact_value(a, w)?)
            }
            [
                Atom(kind @ ("FactAndIdentity" | "FactOrIdentity" | "FactDisjoint")),
                w,
                a,
                b,
            ] => {
                let w = self.fact_width(w)?;
                let a = self.fact_value(a, w)?;
                let b = self.fact_value(b, w)?;
                match *kind {
                    "FactAndIdentity" => FactGuard::AndIdentity(a, b),
                    "FactOrIdentity" => FactGuard::OrIdentity(a, b),
                    "FactDisjoint" => FactGuard::Disjoint(a, b),
                    _ => unreachable!("matched a binary fact guard"),
                }
            }
            [Atom(kind @ ("FactZeroExt" | "FactSignExt")), w, k, a] => {
                let w = self.fact_width(w)?;
                let k = self.index(k, false)?;
                self.require(Domain::Positive(k));
                self.require(Domain::Guard(
                    GuardArg::Index(k),
                    Comparison::Less,
                    GuardArg::Index(w),
                ));
                let a = self.fact_value(a, w)?;
                if *kind == "FactZeroExt" {
                    FactGuard::ZeroExt(k, a)
                } else {
                    FactGuard::SignExt(k, a)
                }
            }
            _ => return Ok(false),
        };
        self.facts.push(fact);
        Ok(true)
    }

    fn fact_width(&mut self, form: &Form<'a>) -> Result<Index, String> {
        let w = self.index(form, false)?;
        self.require(Domain::Positive(w));
        self.require(Domain::AtMost(w, Index::Number(64)));
        Ok(w)
    }

    fn fact_value(&self, form: &Form<'a>, expected: Index) -> Result<usize, String> {
        let Atom(name) = form else {
            return Err(format!(
                "expected expression metavariable in guard: {form:?}"
            ));
        };
        let (slot, &(_, width)) = self
            .values
            .iter()
            .enumerate()
            .find(|&(_, &(value, _))| name == &value)
            .ok_or_else(|| format!("unbound expression metavariable in guard: {name}"))?;
        if width != expected {
            return Err(format!("inconsistent expression width in guard: {name}"));
        }
        Ok(slot)
    }

    fn value(&mut self, name: &'a str, expected: Option<Index>) -> Result<(Term, Index), String> {
        if let Some(slot) = self.values.iter().position(|&(v, _)| v == name) {
            return Ok((Term::Value(slot), self.values[slot].1));
        }
        if let Some(width) = expected
            && !self.rhs
            && variable(name)
            && !self.indices.contains(&name)
        {
            let slot = self.values.len();
            self.values.push((name, width));
            return Ok((Term::Value(slot), width));
        }
        Err(format!(
            "unbound or invalid expression metavariable: {name}"
        ))
    }

    fn term(&mut self, form: &Form<'a>, expected: Option<Index>) -> Result<(Term, Index), String> {
        let (term, actual) = match form {
            Atom(name) => self.value(name, expected)?,
            List(fields) => self.application(fields)?,
        };
        if expected.is_some_and(|width| width != actual) {
            return Err(format!("inconsistent expression width: {form:?}"));
        }
        Ok((term, actual))
    }

    fn arg(&mut self, form: &Form<'a>, width: Index) -> Result<Term, String> {
        self.term(form, Some(width)).map(|(term, _)| term)
    }

    fn derived_literal(&mut self, w: Index, args: &[Form<'a>], op: LiteralOp) -> Result<Term, String> {
        let [c, k] = args else { return Err("derived literal requires two indices".into()); };
        Ok(Term::DerivedLiteral(w, op, [self.index(c, true)?, self.index(k, true)?]))
    }

    fn application(&mut self, fields: &[Form<'a>]) -> Result<(Term, Index), String> {
        let [Atom(head), width, args @ ..] = fields else {
            return Err(format!("unsupported expression: {fields:?}"));
        };
        let kind = C::parse(head).ok_or_else(|| format!("unknown E constructor: {head}"))?;
        let w = self.width(width)?;
        let malformed = || format!("incorrect argument count for {head}");
        let term = match kind {
            C::Leaf => return Err("explicit Leaf tokens are unsupported in rewrites".into()),
            C::K => {
                let [k] = args else {
                    return Err(malformed());
                };
                let value = self.index(k, true)?;
                self.require(Domain::LiteralFits { value, width: w });
                Term::Literal(w, Literal::Small(value))
            }
            C::KAdd => self.derived_literal(w, args, LiteralOp::Add)?,
            C::KAnd => self.derived_literal(w, args, LiteralOp::And)?,
            C::KOr => self.derived_literal(w, args, LiteralOp::Or)?,
            C::KShl => self.derived_literal(w, args, LiteralOp::Shl)?,
            C::Ones => {
                if !args.is_empty() {
                    return Err(malformed());
                }
                Term::Literal(w, Literal::Ones)
            }
            C::OnesLshr => {
                let [k] = args else {
                    return Err(malformed());
                };
                Term::Literal(w, Literal::OnesLshr(self.index(k, true)?))
            }
            C::Pow2 => {
                let [k] = args else {
                    return Err(malformed());
                };
                let exponent = if let List(fields) = k
                    && let [Atom("-"), base, Atom("1")] = fields.as_slice()
                {
                    Exponent::MinusOne(self.index(base, false)?)
                } else {
                    Exponent::Index(self.index(k, true)?)
                };
                self.require(Domain::PowerFits { exponent, width: w });
                Term::Literal(w, Literal::Power(exponent))
            }
            C::Not => self.unary(args, w, UnaryOp::Ir(Unary::Not))?,
            C::Neg => self.unary(args, w, UnaryOp::Ir(Unary::Neg))?,
            C::Sign => return Ok((self.unary(args, w, UnaryOp::Sign(w))?, ONE)),
            C::Add => return self.binary(args, w, Binary::Add),
            C::Sub => return self.binary(args, w, Binary::Sub),
            C::Mul => return self.binary(args, w, Binary::Mul),
            C::Sdiv => return self.binary(args, w, Binary::SDiv),
            C::And => return self.binary(args, w, Binary::And),
            C::Or => return self.binary(args, w, Binary::Or),
            C::Xor => return self.binary(args, w, Binary::Xor),
            C::Shl => return self.binary(args, w, Binary::Shl),
            C::Lshr => return self.binary(args, w, Binary::LShr),
            C::Ashr => return self.binary(args, w, Binary::AShr),
            C::Rotl => return self.binary(args, w, Binary::Rol),
            C::Rotr => return self.binary(args, w, Binary::Ror),
            C::Eq => return self.binary(args, w, Binary::Eq),
            C::Ne => return self.binary(args, w, Binary::Ne),
            C::Ult => return self.binary(args, w, Binary::ULt),
            C::Ule => return self.binary(args, w, Binary::ULe),
            C::Slt => return self.binary(args, w, Binary::SLt),
            C::Sle => return self.binary(args, w, Binary::SLe),
            C::Zext => self.convert(args, w, Conversion::ZeroExtend)?,
            C::Sext => self.convert(args, w, Conversion::SignExtend)?,
            C::Low => self.convert(args, w, Conversion::Low)?,
            C::Slice => {
                let [src, lo, a] = args else {
                    return Err(malformed());
                };
                let input = self.width(src)?;
                let lo = self.index(lo, true)?;
                self.require(Domain::SliceFits { lo, out: w, input });
                Term::Unary(UnaryOp::Slice { out: w, lo }, Box::new(self.arg(a, input)?))
            }
            C::Concat => {
                let [hi, lo, a, b] = args else {
                    return Err(malformed());
                };
                let (hi, lo) = (self.width(hi)?, self.width(lo)?);
                self.require(Domain::Guard(
                    GuardArg::Sum(hi, lo),
                    Comparison::Equal,
                    GuardArg::Index(w),
                ));
                Term::Concat(Box::new([self.arg(a, hi)?, self.arg(b, lo)?]))
            }
            C::Select => {
                let [c, a, b] = args else {
                    return Err(malformed());
                };
                Term::Select(Box::new([
                    self.arg(c, ONE)?,
                    self.arg(a, w)?,
                    self.arg(b, w)?,
                ]))
            }
        };
        Ok((term, w))
    }

    fn unary(&mut self, args: &[Form<'a>], w: Index, op: UnaryOp) -> Result<Term, String> {
        let [a] = args else {
            return Err("incorrect argument count for unary constructor".into());
        };
        Ok(Term::Unary(op, Box::new(self.arg(a, w)?)))
    }

    fn binary(&mut self, args: &[Form<'a>], w: Index, op: Binary) -> Result<(Term, Index), String> {
        let [a, b] = args else {
            return Err(format!("incorrect argument count for {op:?}"));
        };
        let term = Term::Binary(op, Box::new([self.arg(a, w)?, self.arg(b, w)?]));
        let output = match op {
            Binary::Eq | Binary::Ne | Binary::ULt | Binary::ULe | Binary::SLt | Binary::SLe => ONE,
            Binary::Add | Binary::Sub | Binary::Mul | Binary::UDiv | Binary::SDiv
            | Binary::URem | Binary::SRem | Binary::And | Binary::Or | Binary::Xor
            | Binary::Shl | Binary::LShr | Binary::AShr | Binary::Rol | Binary::Ror => w,
        };
        Ok((term, output))
    }

    fn convert(&mut self, args: &[Form<'a>], out: Index, kind: Conversion) -> Result<Term, String> {
        let [src, a] = args else {
            return Err("incorrect argument count for width conversion".into());
        };
        let src = self.width(src)?;
        let order = match kind {
            Conversion::ZeroExtend | Conversion::SignExtend => Domain::AtMost(src, out),
            Conversion::Low => Domain::AtMost(out, src),
        };
        self.require(order);
        Ok(Term::Unary(
            UnaryOp::Convert(kind, out),
            Box::new(self.arg(a, src)?),
        ))
    }
}
