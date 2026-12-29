//! Transitivity through one total deterministic reference, not through two
//! existential summaries. Only the original-IR checker can issue a refinement.

use super::{
    AttemptBudget, CheckedSummary, Consume, DeclId, Error, MachineSlot, ObservationPolicy,
    Procedure, RawExprArena, Solver, StreamDomain, StreamMonitor, StreamPoint, StreamSpec,
    SubjectKey, TerminationRequirement, TerminationStatus, Work,
    lemma::{clean, reserve, unlimited},
};
use crate::receipt::{Origin, Program};
use ir_core::{
    ast::BlockId,
    provenance::{Address, Site},
};
use std::{
    collections::{BTreeMap, BTreeSet, btree_map::Entry},
    fmt,
};

/// Proof of the local consume rule on every path reaching this phase. Keep
/// the issuing induction attached: this is not evidence of reachability.
#[derive(Debug)]
pub struct ConsumeProof<'a> {
    refinement: &'a CheckedRefinement,
    point: &'a StreamPoint,
    action: &'a Consume,
}

impl<'a> ConsumeProof<'a> {
    pub fn refinement(&self) -> &'a CheckedRefinement {
        self.refinement
    }
    pub fn point(&self) -> &'a StreamPoint {
        self.point
    }
    pub fn action(&self) -> &'a Consume {
        self.action
    }
}

/// The private monitor installation, not the shape or labels of a summary's
/// postconditions, establishes the deterministic history of the ghost state.
/// ```compile_fail
/// use ir_sat::proof::{CheckedRefinement, CheckedSummary};
/// fn forge(summary: CheckedSummary) -> CheckedRefinement { summary.into() }
/// ```
#[derive(Debug)]
pub struct CheckedRefinement {
    subject: SubjectKey,
    callees: BTreeMap<Address, SubjectKey>,
    summary: CheckedSummary,
    monitor: StreamMonitor,
}

// Procedure checks that each address has one checked summary throughout
// the dependency DAG. Count shared children only once, including grandchildren
// that do not occur at any call site in the root.
fn call_environment<'a>(plan: &'a Procedure<'_>) -> BTreeMap<Address, &'a Program> {
    let mut originals = BTreeMap::new();
    let mut pending: Vec<_> = plan
        .calls
        .values()
        .map(super::CheckedInvocation::callee)
        .collect();
    while let Some(child) = pending.pop() {
        if let Entry::Vacant(slot) = originals.entry(child.address()) {
            slot.insert(child.program());
            pending.extend(child.children());
        }
    }
    originals
}

// Heap payload cloned by SubjectKey::new, excluding allocator metadata.
// Call entries retain the site, source, resume and optional direct targets.
fn subject_payload(program: &Program) -> usize {
    type Call = (
        BlockId,
        Address,
        Address,
        Option<(Address, Option<Address>)>,
    );
    let Origin::Machine(origin) = program.origin() else {
        return 0;
    };
    size_of_val(&*origin.extents)
        + program.machine_body().map_or(0, |body| {
            // Instruction provenance shares the RET site, but SubjectKey
            // retains only the block IDs of return terminators.
            let returns = body
                .ordinary_rets()
                .iter()
                .filter(|site| matches!(site, Site::Term(_)))
                .count();
            body.calls.len() * size_of::<Call>() + returns * size_of::<BlockId>()
        })
}

impl StreamMonitor {
    pub fn check(
        self,
        raw: &RawExprArena,
        s: &mut Solver,
        plan: Procedure<'_>,
        edge_budget: usize,
    ) -> Result<CheckedRefinement, Error> {
        self.check_with_budget(raw, s, plan, edge_budget, &mut unlimited())
    }

    /// One allowance for constructing the monitor and proving the resulting
    /// native induction. Even the entry block must take at least one arm.
    pub fn check_with_budget(
        self,
        raw: &RawExprArena,
        s: &mut Solver,
        mut plan: Procedure<'_>,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedRefinement, Error> {
        clean(s)?;
        if edge_budget == 0 {
            return Err(Error::PathBudget { phase: 0 });
        }
        attempt.preflight(Work {
            cfg_edges: 1,
            ..Work::default()
        })?;
        let start = s.len();
        let prior = attempt.spent();
        let result = self.install(raw, s, &mut plan, attempt);
        // Include fresh point/ghost templates, layout and exit formulas not
        // already charged by the up-front DAG and per-lane reservations.
        let reserved = attempt.spent().delta_since(prior).expression_nodes;
        reserve(
            s,
            attempt,
            (s.len() - start).saturating_sub(reserved as usize),
        )?;
        let requested = result?;
        let originals = call_environment(&plan);
        // Keep the entire refinement alive alongside the summary and its
        // proof plan. The native checker charges the summary handle itself.
        let bytes = size_of::<CheckedRefinement>() - size_of::<CheckedSummary>()
            + subject_payload(plan.program())
            + originals.len() * size_of::<(Address, SubjectKey)>()
            + originals
                .values()
                .map(|p| subject_payload(p))
                .sum::<usize>()
            + self.domain.bindings.len() * size_of::<(MachineSlot, DeclId)>()
            + self.points.capacity() * size_of::<StreamPoint>()
            + self
                .points
                .iter()
                .map(|point| {
                    point.bindings.len() * size_of::<(MachineSlot, DeclId)>()
                        + point.consume.as_ref().map_or(0, |c| size_of_val(c.bytes()))
                })
                .sum::<usize>();
        attempt.with_retained(bytes, |attempt| {
            let summary = plan.check_requested_with_budget(s, requested, edge_budget, attempt)?;
            Ok(CheckedRefinement {
                subject: SubjectKey::new(summary.program()),
                callees: originals
                    .into_iter()
                    .map(|(at, p)| (at, SubjectKey::new(p)))
                    .collect(),
                summary,
                monitor: self,
            })
        })
    }
}

impl CheckedRefinement {
    pub fn subject(&self) -> &SubjectKey {
        &self.subject
    }
    pub fn callees(&self) -> &BTreeMap<Address, SubjectKey> {
        &self.callees
    }
    pub fn summary(&self) -> &CheckedSummary {
        &self.summary
    }
    pub fn monitor(&self) -> &StreamMonitor {
        &self.monitor
    }
    pub fn consumes(&self) -> impl Iterator<Item = ConsumeProof<'_>> {
        self.monitor.points.iter().filter_map(|point| {
            point.consume.as_ref().map(|action| ConsumeProof {
                refinement: self,
                point,
                action,
            })
        })
    }
}

/// A request, never evidence. Under `Partial`, agreement is conditional on
/// both machines returning; it makes no claim that either machine returns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EquivalenceProblem {
    pub left: SubjectKey,
    pub right: SubjectKey,
    pub reference: StreamSpec,
    pub domain: StreamDomain,
    pub observation: ObservationPolicy,
    pub assumptions: BTreeSet<String>,
    /// Exact transitive resolver, excluding the two separately pinned roots.
    pub callees: BTreeMap<Address, SubjectKey>,
    pub termination: TerminationRequirement,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompositionError {
    Subject,
    Reference,
    InputMapping,
    Domain,
    Observation,
    Environment,
    Termination,
}

impl fmt::Display for CompositionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "incompatible stream refinement: {self:?}")
    }
}
impl std::error::Error for CompositionError {}

#[derive(Debug)]
pub struct CheckedEquivalence<'a> {
    left: &'a CheckedRefinement,
    right: &'a CheckedRefinement,
    request: &'a EquivalenceProblem,
}

impl<'a> CheckedEquivalence<'a> {
    pub fn request(&self) -> &'a EquivalenceProblem {
        self.request
    }
    pub fn refinements(&self) -> (&'a CheckedRefinement, &'a CheckedRefinement) {
        (self.left, self.right)
    }
}

/// The output policy and all its preservation obligations were proved at
/// each exit. No caller-provided `effects_match` flag exists.
/// Composition compares raw identities only, never terms from two solvers.
pub fn compose_refinements<'a>(
    left: &'a CheckedRefinement,
    right: &'a CheckedRefinement,
    request: &'a EquivalenceProblem,
) -> Result<CheckedEquivalence<'a>, CompositionError> {
    if left.subject != request.left || right.subject != request.right {
        return Err(CompositionError::Subject);
    }
    if left.summary.target() != right.summary.target()
        || (matches!(request.observation, ObservationPolicy::AbiRegister(_))
            && left.summary.program().abi() != right.summary.program().abi())
    {
        return Err(CompositionError::Environment);
    }
    if left.summary.exit().transfer().is_some() != right.summary.exit().transfer().is_some() {
        return Err(CompositionError::Observation);
    }
    for side in [left, right] {
        let monitor = &side.monitor;
        if monitor.reference != request.reference {
            return Err(CompositionError::Reference);
        }
        if monitor.domain.bindings != request.domain.bindings {
            return Err(CompositionError::InputMapping);
        }
        if monitor.domain.requested != request.domain.requested {
            return Err(CompositionError::Domain);
        }
        if monitor.observation != request.observation {
            return Err(CompositionError::Observation);
        }
        if side.summary.assumptions() != &request.assumptions || side.callees != request.callees {
            return Err(CompositionError::Environment);
        }
        if request.termination == TerminationRequirement::Total
            && side.summary.termination() != TerminationStatus::Total
        {
            return Err(CompositionError::Termination);
        }
    }
    Ok(CheckedEquivalence {
        left,
        right,
        request,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        proof::{BvVal, MachineBindings, RawSort, Slice, StreamInput},
        receipt::MachineKind,
    };
    use ir_core::ast::{ContextId, RegId};
    use std::num::NonZeroU16;

    #[test]
    fn abi_register_preserves_nonvolatile_registers_and_ram()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut raw = RawExprArena::new();
        let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
        let snapshot = raw.declare(
            "RAM",
            RawSort::Array {
                index: width(64)?.try_into()?,
                value: width(8)?,
            },
        );
        let zero = raw.bv(BvVal::zero(64));
        let input = StreamInput {
            snapshot,
            base: zero,
            length: zero,
            element_width: 8,
        };
        let state = raw.declare("state", RawSort::bv(64)?);
        let byte = raw.declare("byte", RawSort::bv(8)?);
        let reference =
            StreamSpec::new(&raw, input, zero, state, byte, state.expr(), state.expr())?;
        let domain = StreamDomain {
            bindings: MachineBindings::from([(MachineSlot::Ram, snapshot)]),
            requested: raw.boolean(true),
        };
        let prove = |observation, change: &str| -> Result<_, Error> {
            let source = format!(
                "fn @leaf() -> () {{
                    entry:
                     write_reg[0, bv64] 0:bv64
                     {change}
                     ret
                }}"
            );
            let kind = MachineKind::X86SysVElf64;
            let body = Program::supplied(
                Address {
                    context: ContextId(0),
                    pc: 16,
                },
                kind,
                kind.target().abi(),
                ir_core::text::parse(&source).map_err(Error::Unsupported)?,
            )
            .map_err(Error::Unsupported)?;
            let mut s = Solver::new();
            let mut plan = Procedure::new(&mut s, &body)?;
            // Permit the store, so only the exit observation can reject it.
            let at = s.bv_u64(4096, 64);
            let one = s.bv_u64(1, 64);
            let cell = Slice::new(&mut s, plan.target(), plan.entry().ram(), at, one)?;
            plan.layout.modifies.push(cell);
            StreamMonitor {
                domain: domain.clone(),
                reference: reference.clone(),
                observation,
                points: Vec::new(),
            }
            .check(&raw, &mut s, plan, 1)
        };
        let abi = ObservationPolicy::AbiRegister(RegId(0));
        let strict = ObservationPolicy::Register(RegId(0));
        let scratch = "write_reg[1, bv64] 7:bv64";
        let left = prove(abi, scratch)?;
        for (policy, change, label) in [
            (strict, scratch, "stream residual effects"),
            (abi, "write_reg[3, bv64] 7:bv64", "stream residual effects"),
            (
                abi,
                "write_mem[bv8, le, align=1] 4096:bv64, 3:bv8",
                "stream RAM",
            ),
        ] {
            assert!(
                matches!(prove(policy, change), Err(Error::Diagnostic(d)) if d.clause == label)
            );
        }
        assert!(matches!(
            prove(ObservationPolicy::AbiRegister(RegId(u16::MAX)), ""),
            Err(Error::AbiMismatch)
        ));
        let right = prove(strict, "")?;
        let request = EquivalenceProblem {
            left: left.subject().clone(),
            right: right.subject().clone(),
            reference,
            domain,
            observation: abi,
            assumptions: left.summary().assumptions().clone(),
            callees: BTreeMap::new(),
            termination: TerminationRequirement::Total,
        };
        assert_eq!(
            compose_refinements(&left, &right, &request).expect_err("different observations"),
            CompositionError::Observation
        );
        Ok(())
    }
}
