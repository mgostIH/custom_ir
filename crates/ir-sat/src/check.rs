//! Reachability and assertion checks at a block terminator, over the bounded path
//! projection (see [`crate::path`]). UNSAT over the projection is a proof for every
//! normal execution from entry within the block bound; a SAT model is reported as a
//! witness only where the projection is exact. Limits never imply either answer.
use std::collections::BTreeMap;

use ir_analysis::{frame::Frame, value::ValueAnalysis};
use ir_core::ast::{BlockId, Bits, Function, Operand, RegId, Width};
use ir_passes::ReadOnlyImage;
pub use num_bigint::BigInt;
use sat_smt::{Model, Term};

pub use crate::path::{Budget, Unknown};
use crate::path::{
    self, Encode, Limits, Projection,
    query::{Answer, Queries},
};

/// A comparison of two words of one width: equality, unsigned, or signed (two's
/// complement at that width).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cmp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl Cmp {
    /// The operator as `custom-ir check --assert` writes it.
    pub fn symbol(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Ult => "<",
            Self::Ule => "<=",
            Self::Ugt => ">",
            Self::Uge => ">=",
            Self::Slt => "s<",
            Self::Sle => "s<=",
            Self::Sgt => "s>",
            Self::Sge => "s>=",
        }
    }

    /// The least and greatest integer a constant compared at `width` bits may be:
    /// `0..2^width` for an unsigned comparison, `-2^(width-1)..2^(width-1)` for a signed
    /// one, and their union for equality (a negative constant is its two's complement).
    fn constants(self, width: u16) -> (BigInt, BigInt) {
        let one = BigInt::from(1u8);
        let unsigned = (&one << width) - &one;
        let half = &one << (width - 1);
        match self {
            Self::Ult | Self::Ule | Self::Ugt | Self::Uge => (BigInt::from(0u8), unsigned),
            Self::Slt | Self::Sle | Self::Sgt | Self::Sge => (-&half, half - one),
            Self::Eq | Self::Ne => (-half, unsigned),
        }
    }

    /// `a cmp b` over terms of one width.
    fn holds(self, t: &mut sat_smt::Terms, a: Term, b: Term) -> Term {
        match self {
            Self::Eq => t.eq(a, b),
            Self::Ne => {
                let eq = t.eq(a, b);
                t.not(eq)
            }
            Self::Ult => t.bvult(a, b),
            Self::Ule => t.bvule(a, b),
            Self::Ugt => t.bvugt(a, b),
            Self::Uge => t.bvuge(a, b),
            Self::Slt => t.bvslt(a, b),
            Self::Sle => t.bvsle(a, b),
            Self::Sgt => t.bvsgt(a, b),
            Self::Sge => t.bvsge(a, b),
        }
    }
}

/// The right-hand side of an assertion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rhs<'a> {
    /// An integer, which must be a value of the comparison at the operand's width.
    Constant(BigInt),
    /// Another value in scope at the block's terminator, of the operand's width.
    Value(&'a Operand),
}

impl Rhs<'_> {
    pub fn constant(value: impl Into<BigInt>) -> Self {
        Self::Constant(value.into())
    }
}

/// Concrete entry values of a witness execution prefix.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Witness {
    pub params: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    /// The checked operands' values, for assertions (the operand, then a compared value).
    pub values: Vec<Bits>,
}

/// The function, its analysis, and the memory contracts a check runs under. `facts`
/// and `frame` must describe `function`; `readonly` must be genuinely immutable.
#[derive(Clone, Copy)]
pub struct Scope<'a, 'i> {
    pub function: &'a Function,
    pub facts: &'a ValueAnalysis,
    pub readonly: &'a ReadOnlyImage<'i>,
    pub frame: Option<&'a Frame>,
    pub limits: Limits,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Some normal execution from entry reaches the terminator (or violates the assertion).
    Witnessed(Witness),
    /// No execution within the projection bound reaches the terminator (or violates it).
    Proved,
    /// The slice, the solver or a budget prevented an answer.
    Unknown(Unknown),
}

/// Whether the terminator of `at` is reachable from entry.
pub fn reach(scope: &Scope<'_, '_>, at: BlockId) -> Result<Verdict, String> {
    if scope.function.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    if !scope.facts.reachable(at) {
        return Ok(Verdict::Proved);
    }
    let params: Vec<Operand> = scope.function.params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<&Operand> = params.iter().collect();
    search(scope, at, &outputs, 0, |_, _| None)
}

/// Whether `operand cmp rhs` holds at the terminator of `at` on every execution
/// reaching it. `Witnessed` is a counterexample with both compared values. The
/// comparison is checked against the declared widths even where `at` is unreachable.
pub fn assert(scope: &Scope<'_, '_>, at: BlockId, operand: &Operand, cmp: Cmp, rhs: Rhs<'_>) -> Result<Verdict, String> {
    let f = scope.function;
    if f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    let width = width_at(f, operand, at)?;
    match &rhs {
        Rhs::Constant(value) => {
            let (lo, hi) = cmp.constants(width.bits());
            if *value < lo || *value > hi {
                return Err(format!("constant {value} does not fit the {}-bit operand of {}: {lo}..={hi}", width.bits(), cmp.symbol()));
            }
        }
        Rhs::Value(other) => {
            let other_width = width_at(f, other, at)?;
            if other_width != width {
                return Err(format!("compared values have different widths: {} and {} bits", width.bits(), other_width.bits()));
            }
        }
    }
    if !scope.facts.reachable(at) {
        return Ok(Verdict::Proved);
    }
    let params: Vec<Operand> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let mut outputs: Vec<&Operand> = params.iter().collect();
    outputs.push(operand);
    match rhs {
        Rhs::Constant(value) => search(scope, at, &outputs, 1, |q, words| {
            let t = q.terms();
            let c = constant(t, &value, width);
            let holds = cmp.holds(t, words[0], c);
            Some(t.not(holds))
        }),
        Rhs::Value(other) => {
            outputs.push(other);
            search(scope, at, &outputs, 2, |q, words| {
                let t = q.terms();
                let holds = cmp.holds(t, words[0], words[1]);
                Some(t.not(holds))
            })
        }
    }
}

/// The width of `operand` at the terminator of `at`, where it must be in scope (whether
/// or not `at` is reachable).
fn width_at(f: &Function, operand: &Operand, at: BlockId) -> Result<Width, String> {
    ir_core::verify::width_at_terminator(f, operand, at)?.ok_or_else(|| match operand {
        Operand::Value(id) => format!("%{} is not in scope at the terminator of bb{}", id.0, at.0),
        Operand::Imm(_) => "an immediate has no scope".into(),
    })
}

/// `value` as a `width`-bit two's-complement word.
fn constant(t: &mut sat_smt::Terms, value: &BigInt, width: Width) -> Term {
    let modulus = BigInt::from(1u8) << width.bits();
    let bits = ((value % &modulus) + &modulus) % &modulus;
    let bits = bits.to_biguint().expect("a residue modulo 2^width is non-negative");
    t.bv(crate::word::bv_of(&Bits::from_biguint(width, bits)))
}

/// Searches for an execution reaching `at` that satisfies `bad` (applied to the last
/// `checked` outputs), or for any execution if `bad` is `None`.
fn search(
    scope: &Scope<'_, '_>,
    at: BlockId,
    outputs: &[&Operand],
    checked: usize,
    bad: impl FnOnce(&mut Queries, &[Term]) -> Option<Term>,
) -> Result<Verdict, String> {
    let &Scope { function: f, facts, readonly, frame, limits } = scope;
    let encoded = path::encode(f, facts, at, outputs, readonly, frame, limits)?;
    if let Some(why) = encoded.unknown() {
        return Ok(Verdict::Unknown(why));
    }
    let Encode::Projected(projection) = encoded else { unreachable!("an encoding without a reason is a projection") };
    let Projection { solver, guard, outputs: words, exact, imprecise, uncapped, entry } = *projection;
    let mut q = Queries::new(solver, limits.max_calls, limits.max_ticks);
    let mut goal = vec![guard];
    if let Some(bad) = bad(&mut q, &words[words.len() - checked..]) {
        goal.push(bad);
    }
    // Outside the imprecise part, models describe real executions.
    let precise = if exact { None } else { Some(q.terms().not(imprecise)) };
    let witness = |q: &Queries, model: &Model| -> Result<Witness, String> {
        Ok(Witness {
            params: words.iter().take(f.params.len()).map(|&w| q.bits(model, w)).collect::<Result<_, _>>()?,
            registers: entry.iter().map(|&(reg, w)| Ok((reg, q.bits(model, w)?))).collect::<Result<_, String>>()?,
            values: words[words.len() - checked..].iter().map(|&w| q.bits(model, w)).collect::<Result<_, _>>()?,
        })
    };
    let mut tried = goal.clone();
    tried.extend(precise);
    match q.solve(&tried)? {
        Answer::Sat(model) => return Ok(Verdict::Witnessed(witness(&q, &model)?)),
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
        Answer::Unsat if precise.is_none() => return Ok(Verdict::Proved),
        Answer::Unsat => {}
    }
    // Every remaining model uses an unmodeled operation, address or byte.
    match q.solve(&goal)? {
        Answer::Unsat => return Ok(Verdict::Proved),
        Answer::Sat(_) => {}
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
    }
    if uncapped == imprecise {
        return Ok(Verdict::Unknown(Unknown::Imprecise));
    }
    // When every remaining model leaves only tables over the byte budget unmodeled, a
    // larger budget may decide the query; a model with another loss stays imprecise.
    if q.terms().bool_value(uncapped) == Some(false) {
        return Ok(Verdict::Unknown(Unknown::Budget(Budget::TableBytes)));
    }
    goal.push(uncapped);
    Ok(match q.solve(&goal)? {
        Answer::Sat(_) => Verdict::Unknown(Unknown::Imprecise),
        Answer::Unsat => Verdict::Unknown(Unknown::Budget(Budget::TableBytes)),
        Answer::Unknown(why) => Verdict::Unknown(why),
    })
}
