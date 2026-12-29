//! Exchange IDs are dense positions. A row can only use a previously checked
//! fact, in the opposite theory, strictly after the source round. No inference
//! relies on the scheduler or on a candidate satisfying assignment.
use std::num::NonZeroU16;

use crate::error::{ErrorLocation, Result};
use crate::gf2::{self, Gf2System};
use crate::modular::{self, ModSystem};
use crate::{CheckedBitVector, CheckerBudget, Expr, ExprId, Op, Sort, TypedDag};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowOrigin {
    Input { expr: ExprId, bit: u16 },
    Exchange { id: u32, bit: u16 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WordFact {
    Constant {
        term: ExprId,
        value: CheckedBitVector,
    },
    Equal {
        left: ExprId,
        right: ExprId,
        bits: NonZeroU16,
    },
}

impl WordFact {
    pub(crate) fn bits(&self) -> u16 {
        match self {
            Self::Constant { value, .. } => value.width().get(),
            Self::Equal { bits, .. } => bits.get(),
        }
    }

    fn validate(&self, dag: &TypedDag<'_>, width: NonZeroU16, at: ErrorLocation) -> Result<()> {
        let first = match *self {
            Self::Constant { term, .. } => term,
            Self::Equal { left, right, .. } => {
                if left == right || dag.expr(right, at)?.sort != Sort::Bv(width) {
                    return Err(at.invalid("reflexive or mismatched prefix equality"));
                }
                left
            }
        };
        if self.bits() > width.get() || dag.expr(first, at)?.sort != Sort::Bv(width) {
            return Err(at.invalid("prefix exceeds source word or wrong word width"));
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Derivation {
    Gf2 {
        system: Gf2System,
        width: NonZeroU16,
        lambdas: Vec<Vec<u64>>,
    },
    Modular {
        system: ModSystem,
        lambda: Vec<CheckedBitVector>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProvenExchange {
    pub fact: WordFact,
    pub derivation: Derivation,
    /// Sorted unique earlier exchanges with a nonzero multiplier.
    pub dependencies: Vec<u32>,
}

impl ProvenExchange {
    pub(crate) fn round(&self) -> u32 {
        match &self.derivation {
            Derivation::Gf2 { system, .. } => system.round,
            Derivation::Modular { system, .. } => system.round,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Contradiction {
    Gf2 {
        system: Gf2System,
        lambda: Vec<u64>,
    },
    Modular {
        system: ModSystem,
        lambda: Vec<CheckedBitVector>,
        valuation: u16,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Algebraic {
    pub exchanges: Vec<ProvenExchange>,
    pub contradiction: Contradiction,
}

pub(crate) enum Destination {
    Gf2,
    Modular(NonZeroU16),
}

pub(crate) fn import(
    prior: &[ProvenExchange],
    id: u32,
    bit: u16,
    round: u32,
    destination: Destination,
    at: ErrorLocation,
) -> Result<&WordFact> {
    let source = prior
        .get(id as usize)
        .ok_or_else(|| at.invalid("future exchange ID"))?;
    if source.round() >= round {
        return Err(at.invalid("import requires a strictly earlier round"));
    }
    match (&source.derivation, destination) {
        (Derivation::Modular { .. }, Destination::Gf2) if bit < source.fact.bits() => {
            Ok(&source.fact)
        }
        (Derivation::Gf2 { width, .. }, Destination::Modular(w)) if *width == w && bit == 0 => {
            Ok(&source.fact)
        }
        _ => Err(at.invalid("wrong exchange direction, width or prefix bit")),
    }
}

/// Membership is positive conjunction reachability, not arbitrary occurrence
/// in the expression table. In particular NOT(Eq(x,y)) never asserts Eq(x,y).
pub(crate) fn assertions(
    dag: &TypedDag<'_>,
    formula: ExprId,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<Vec<bool>> {
    let mut live = budget.filled(dag.nodes.len(), false, at)?;
    live[formula.0 as usize] = true;
    for (i, expr) in dag.nodes.iter().enumerate().rev() {
        if live[i] && expr.op == Op::And {
            budget.charge(expr.args.len(), at)?;
            for id in &expr.args {
                live[id.0 as usize] = true;
            }
        }
    }
    Ok(live)
}

pub(crate) struct Sources<'a> {
    pub dag: &'a TypedDag<'a>,
    pub prior: &'a [ProvenExchange],
    pub at: ErrorLocation,
    asserted: &'a [bool],
}

impl<'a> Sources<'a> {
    pub(crate) fn input(&self, expr: ExprId) -> Result<&'a Expr> {
        let node = self.dag.expr(expr, self.at)?;
        if !self.asserted[expr.0 as usize] {
            return Err(self.at.invalid("row not from an asserted conjunct"));
        }
        Ok(node)
    }
}

pub(crate) fn check(
    dag: &TypedDag<'_>,
    formula: ExprId,
    proof: &Algebraic,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<()> {
    if proof.exchanges.len() > budget.limits.max_proofs {
        return Err(at.exceeded("exchange limit"));
    }
    let asserted = assertions(dag, formula, budget, at)?;
    let mut used = budget.filled(proof.exchanges.len(), false, at)?;
    let mut previous = 0;
    for (i, e) in proof.exchanges.iter().enumerate() {
        if e.round() == 0 || e.round() < previous {
            return Err(at.invalid("unordered exchange rounds"));
        }
        previous = e.round();
        budget.charge(i, at)?;
        used[..i].fill(false);
        let sources = Sources {
            dag,
            prior: &proof.exchanges[..i],
            asserted: &asserted,
            at,
        };
        match &e.derivation {
            Derivation::Gf2 {
                system,
                width,
                lambdas,
            } => {
                e.fact.validate(dag, *width, at)?;
                gf2::check(
                    &sources,
                    system,
                    gf2::Target::Prefix(&e.fact, lambdas),
                    &mut used,
                    budget,
                )?;
            }
            Derivation::Modular { system, lambda } => {
                e.fact.validate(dag, system.width, at)?;
                modular::check(
                    &sources,
                    system,
                    lambda,
                    modular::Target::Prefix(&e.fact),
                    &mut used,
                    budget,
                )?;
            }
        }
        let actual = used[..i]
            .iter()
            .enumerate()
            .filter(|(_, b)| **b)
            .map(|(i, _)| i as u32);
        if !actual.eq(e.dependencies.iter().copied()) {
            return Err(at.invalid("exchange dependencies differ from selected rows"));
        }
    }
    let sources = Sources {
        dag,
        prior: &proof.exchanges,
        asserted: &asserted,
        at,
    };
    match &proof.contradiction {
        Contradiction::Gf2 { system, lambda } if system.round > previous => gf2::check(
            &sources,
            system,
            gf2::Target::Contradiction(lambda),
            &mut used,
            budget,
        ),
        Contradiction::Modular {
            system,
            lambda,
            valuation,
        } if system.round > previous => modular::check(
            &sources,
            system,
            lambda,
            modular::Target::Contradiction(*valuation),
            &mut used,
            budget,
        ),
        Contradiction::Gf2 { .. } | Contradiction::Modular { .. } => {
            Err(at.invalid("terminal round must follow all exchanges"))
        }
    }
}
