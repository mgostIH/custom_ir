//! The reference is closed over (state, byte); the two images need not have
//! the same addresses, program bodies, or scheduling of byte consumptions.
use crate::error::Result;
use crate::induction::{
    ArmProof, Conclusion, Derivation, Environment, Fact, PhaseProof, Procedure, Progress,
};
use crate::machine::{Builder, Operand};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Sort};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamMonitor {
    pub entry_snapshot: ExprId,
    pub base: ExprId,
    pub length: ExprId,
    pub initial: ExprId,
    pub state: DeclId,
    pub byte: DeclId,
    pub step: ExprId,
    pub observe: ExprId,
    pub result: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StreamPoint {
    pub cursor: ExprId,
    pub state: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Consume {
    pub actual: Operand,
    pub snapshot_byte: ExprId,
    pub equal: Evidence,
    pub next: ExprId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Absorbing {
    pub byte: ExprId,
    pub next: ExprId,
    pub fixed: Evidence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Finish {
    /// None requires equality with length. Otherwise the state must be a
    /// fixed point for every possible next byte, not just this snapshot.
    pub absorbing: Option<Absorbing>,
    pub consumed: Option<Evidence>,
    pub observe: ExprId,
    pub result: Evidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamAdvance {
    pub consume: Vec<Consume>,
    pub cursor: ExprId,
    pub bounds: Fact,
    pub finish: Option<Finish>,
}

impl StreamMonitor {
    pub(crate) fn check(
        &self,
        k: &mut Kernel<'_>,
        p: &Procedure,
        first: &PhaseProof,
    ) -> Result<()> {
        let ram = k
            .ram()
            .ok_or_else(|| k.at.invalid("stream requires entry RAM"))?;
        let point = first
            .stream
            .ok_or_else(|| k.at.invalid("missing stream initialization"))?;
        for x in [self.initial, self.base, self.length, self.entry_snapshot] {
            k.input(x)?;
        }
        let sort = k.expr(self.initial)?.sort;
        k.parameter(self.state, sort)?;
        k.parameter(
            self.byte,
            Sort::Bv(std::num::NonZeroU16::new(8).expect("byte")),
        )?;
        if p.reference.is_some()
            || p.entry.memory != [self.entry_snapshot]
            || self.state == self.byte
            || k.expr(self.step)?.sort != sort
            || k.width(self.observe)? != k.width(p.entry.regs[k.reg(p, self.result)?])?
            || point.state != self.initial
            || k.width(point.cursor)? != k.width(self.length)?
            || k.literal(point.cursor)?
                .little_endian()
                .iter()
                .any(|&b| b != 0)
            || !ram
                .slices
                .iter()
                .any(|s| s.read && s.base == self.base && s.length == self.length)
        {
            return Err(k
                .at
                .invalid("stream initialization, input slice or reference sort"));
        }
        k.scoped([self.step], &[self.state, self.byte], false)?;
        k.scoped([self.observe], &[self.state], false)
    }

    fn advance(&self, k: &mut Kernel<'_>, state: ExprId, byte: ExprId, next: ExprId) -> Result<()> {
        let mut map = [(self.state, state), (self.byte, byte)];
        map.sort_unstable_by_key(|x| x.0);
        k.instance(self.step, next, &map)
    }
}

fn equal(
    k: &mut Kernel<'_>,
    actual: ExprId,
    expected: ExprId,
    proof: Evidence,
    facts: &[ExprId],
) -> Result<()> {
    if proof == Evidence::Direct && !k.same(actual, expected)? {
        let a = k.evaluate(actual, &[])?;
        let b = k.evaluate(expected, &[])?;
        k.budget.charge(a.little_endian().len(), k.at)?;
        if a == b && k.expr(actual)?.sort == k.expr(expected)?.sort {
            return Ok(());
        }
        return Err(k.at.invalid("different closed stream values"));
    }
    k.equal(actual, expected, proof, facts)
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn stream(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &Environment,
    trace: &Derivation,
    phase: &PhaseProof,
    arm: &ArmProof,
    conclusion: &Conclusion,
    facts: &[ExprId],
) -> Result<()> {
    let (spec, point, proof) = match (
        k.spec().and_then(|s| s.stream.as_ref()),
        phase.stream,
        &arm.stream,
    ) {
        (None, None, None) => return Ok(()),
        (Some(s), Some(x), Some(t)) => (s, x, t),
        _ => return Err(k.at.invalid("missing stream transition")),
    };
    if k.expr(point.state)?.sort != k.expr(spec.initial)?.sort {
        return Err(k.at.invalid("wrong monitor state sort"));
    }
    let expansion = Builder::new(&k.core.expressions, k.budget, k.at).stream(
        spec.entry_snapshot,
        spec.base,
        spec.length,
        point.cursor,
        proof.consume.len(),
    )?;
    let mut results = k.budget.reserve(proof.consume.len() + 1, k.at)?;
    results.push(proof.cursor);
    results.extend(proof.consume.iter().map(|x| x.snapshot_byte));
    expansion.check(k, &results, Some(proof.bounds.term))?;
    // The widened logical bound precedes any use of a truncated offset.
    // Entry layout proved the complete slice canonical and non-wrapping.
    k.fact(proof.bounds, facts)?;
    let mut state = point.state;
    for step in &proof.consume {
        // A monitor can also run directly over the independently reconstructed
        // entry snapshot. This is a reference-only step, not a machine read.
        // No other nonliteral immediate is allowed, even at this proof site.
        let actual = if step.actual == Operand::Immediate(step.snapshot_byte) {
            step.snapshot_byte
        } else {
            k.operand(env, step.actual)?
        };
        if k.width(actual)? != 8 {
            return Err(k.at.invalid("non-byte consumption"));
        }
        equal(k, actual, step.snapshot_byte, step.equal, facts)?;
        spec.advance(k, state, actual, step.next)?;
        state = step.next;
    }
    match (conclusion, proof.finish) {
        (
            Conclusion::Next {
                phase, bindings, ..
            },
            None,
        ) => {
            let target = trace.phases[*phase as usize]
                .stream
                .ok_or_else(|| k.at.invalid("missing successor monitor"))?;
            // Exact forwarding needs no substitution, including when a
            // continuation still mentions a preceding cut's parameters.
            if bindings.is_empty() && target.cursor == proof.cursor && target.state == state {
                Ok(())
            } else {
                k.instance(target.cursor, proof.cursor, bindings)?;
                k.instance(target.state, state, bindings)
            }
        }
        (Conclusion::Exit(_), Some(finish)) => {
            match (finish.absorbing, finish.consumed) {
                (None, Some(e)) => equal(k, proof.cursor, spec.length, e, facts)?,
                (Some(a), None) => {
                    k.fresh_symbol(a.byte, k.core.declarations[spec.byte.0 as usize].sort)?;
                    spec.advance(k, state, a.byte, a.next)?;
                    k.equal(a.next, state, a.fixed, facts)?;
                }
                _ => return Err(k.at.invalid("missing or ambiguous stream completion")),
            }
            if k.spec().is_none_or(|s| s.relation.is_none()) && env.memory != p.entry.memory {
                return Err(k.at.invalid("stream write without proved frame"));
            }
            k.instance(spec.observe, finish.observe, &[(spec.state, state)])?;
            equal(
                k,
                env.regs[k.reg(p, spec.result)?],
                finish.observe,
                finish.result,
                facts,
            )
        }
        _ => Err(k.at.invalid("stream finish on wrong edge")),
    }
}

pub(crate) fn composition(
    k: &mut Kernel<'_>,
    subjects: &[Procedure],
    left: usize,
    right: usize,
) -> Result<Progress> {
    let (a, b) = (&subjects[left], &subjects[right]);
    let Some(profile) = k.profile.filter(|p| !p.contracts.is_empty()) else {
        return super::compose(k, a, b);
    };
    let (x, y) = (&profile.contracts[left], &profile.contracts[right]);
    if x.plan != y.plan
        || x.stream != y.stream
        || profile.machines[left] != profile.machines[right]
        || !profile.machines[left].responses.is_empty()
    {
        return Err(k
            .at
            .invalid("different stream semantics, permissions or input coupling"));
    }
    if x.stream.is_none() {
        return super::compose(k, a, b);
    }
    if a.progress != b.progress
        || a.original.abi != b.original.abi
        || a.original.context != b.original.context
        || a.original.image.is_some() != b.original.image.is_some()
        || a.registers != b.registers
        || a.original.parameters != b.original.parameters
        || a.entry != b.entry
        || a.imports != b.imports
        || a.domain != b.domain
    {
        return Err(k.at.invalid("uncoupled stream inputs, ABI or termination"));
    }
    Ok(a.progress)
}
