//! Reachability and assertion checks at a block terminator, over the bounded path
//! projection (see [`crate::path`]). UNSAT over the projection is a proof for every
//! normal execution from entry within the block bound; a SAT model is reported as a
//! witness only where the projection is exact. Limits never imply either answer.
use std::collections::BTreeMap;

use ir_analysis::{frame::Frame, value::ValueAnalysis};
use ir_core::ast::{BlockId, Bits, Function, Operand, RegId};
use ir_passes::ReadOnlyImage;
use sat_smt::{Model, Term};

use crate::path::{
    self, Encode, Limits, Projection,
    query::{Answer, Queries},
};

/// An unsigned comparison of an operand with a constant.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cmp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
}

/// Concrete entry values of a witness execution prefix.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Witness {
    pub params: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    /// The checked operand's value, for assertions.
    pub value: Option<Bits>,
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
    /// The slice or a budget prevented an answer.
    Unknown(String),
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
    search(scope, at, &outputs, |_, _| None)
}

/// Whether `operand cmp value` holds at the terminator of `at` on every execution
/// reaching it. `Witnessed` is a counterexample.
pub fn assert(scope: &Scope<'_, '_>, at: BlockId, operand: &Operand, cmp: Cmp, value: u64) -> Result<Verdict, String> {
    if scope.function.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    if !scope.facts.reachable(at) {
        return Ok(Verdict::Proved);
    }
    let width = scope.facts.operand(at, operand).ok_or("asserted operand is out of scope")?.width().bits();
    if width < 64 && value >> width != 0 {
        return Err(format!("constant {value:#x} does not fit the operand's {width} bits"));
    }
    let params: Vec<Operand> = scope.function.params.iter().map(|p| Operand::Value(p.id)).collect();
    let mut outputs: Vec<&Operand> = params.iter().collect();
    outputs.push(operand);
    search(scope, at, &outputs, |q, word| {
        let t = q.terms();
        let c = t.bv_u64(value, t.width(word));
        let holds = match cmp {
            Cmp::Eq => t.eq(word, c),
            Cmp::Ne => {
                let eq = t.eq(word, c);
                t.not(eq)
            }
            Cmp::Ult => t.bvult(word, c),
            Cmp::Ule => t.bvule(word, c),
            Cmp::Ugt => t.bvugt(word, c),
            Cmp::Uge => t.bvuge(word, c),
        };
        Some(t.not(holds))
    })
}

/// Searches for an execution reaching `at` that satisfies `bad` (applied to the last
/// output), or for any execution if `bad` is `None`.
fn search(
    scope: &Scope<'_, '_>,
    at: BlockId,
    outputs: &[&Operand],
    bad: impl FnOnce(&mut Queries, Term) -> Option<Term>,
) -> Result<Verdict, String> {
    let &Scope { function: f, facts, readonly, frame, limits } = scope;
    let Projection { solver, guard, outputs: words, exact, imprecise, entry } =
        match path::encode_detailed(f, facts, at, outputs, readonly, frame, limits)? {
            Encode::Projected(projection) => *projection,
            Encode::Unsupported => return Ok(Verdict::Unknown("the slice needs unsupported semantics".into())),
            Encode::Limit => return Ok(Verdict::Unknown("projection budget exhausted".into())),
        };
    let mut q = Queries::new(solver, limits.max_calls, limits.max_ticks);
    let mut goal = vec![guard];
    if let Some(&last) = words.last()
        && let Some(bad) = bad(&mut q, last)
    {
        goal.push(bad);
    }
    // Outside the imprecise part, models describe real executions.
    let precise = if exact { None } else { Some(q.terms().not(imprecise)) };
    let witness = |q: &Queries, model: &Model| -> Result<Witness, String> {
        Ok(Witness {
            params: words.iter().take(f.params.len()).map(|&w| q.bits(model, w)).collect::<Result<_, _>>()?,
            registers: entry.iter().map(|&(reg, w)| Ok((reg, q.bits(model, w)?))).collect::<Result<_, String>>()?,
            value: match words.last() {
                Some(&w) if outputs.len() > f.params.len() => Some(q.bits(model, w)?),
                Some(_) | None => None,
            },
        })
    };
    let mut tried = goal.clone();
    tried.extend(precise);
    match q.solve(&tried)? {
        Answer::Sat(model) => return Ok(Verdict::Witnessed(witness(&q, &model)?)),
        Answer::Limit => return Ok(Verdict::Unknown("query budget exhausted".into())),
        Answer::Unsat if precise.is_none() => return Ok(Verdict::Proved),
        Answer::Unsat => {}
    }
    // Every remaining model uses an unmodeled operation, address or byte.
    Ok(match q.solve(&goal)? {
        Answer::Unsat => Verdict::Proved,
        Answer::Sat(_) => Verdict::Unknown("only an inexact part of the projection satisfies the query".into()),
        Answer::Limit => Verdict::Unknown("query budget exhausted".into()),
    })
}
