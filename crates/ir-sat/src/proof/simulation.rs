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
        proof::{BvVal, Exhaustion, MachineBindings, Peaks, RawOp, RawSort, Slice, StreamInput},
        receipt::MachineKind,
    };
    use arch_common::registers::{gba, x86};
    use ir_core::ast::RegId;
    use std::num::NonZeroU16;

    type Test = Result<(), Box<dyn std::error::Error>>;

    fn constant_monitor(
        raw: &mut RawExprArena,
        bits: u16,
        base: u64,
        length: u64,
    ) -> Result<StreamMonitor, Error> {
        let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
        let snapshot = raw.declare(
            "RAM",
            RawSort::Array {
                index: width(64)?.try_into()?,
                value: width(8)?,
            },
        );
        let zero = raw.bv(BvVal::zero(bits.into()));
        let input = StreamInput {
            snapshot,
            base: raw.bv(BvVal::from_u64(base, bits.into())),
            length: raw.bv(BvVal::from_u64(length, bits.into())),
            element_width: 8,
        };
        let state = raw.declare("state", RawSort::bv(bits)?);
        let byte = raw.declare("byte", RawSort::bv(8)?);
        Ok(StreamMonitor {
            reference: StreamSpec::new(raw, input, zero, state, byte, state.expr(), state.expr())?,
            domain: StreamDomain {
                bindings: MachineBindings::from([(MachineSlot::Ram, snapshot)]),
                requested: raw.boolean(true),
            },
            observation: ObservationPolicy::AbiRegister(RegId(0)),
            points: Vec::new(),
        })
    }

    fn x86_monitor(raw: &mut RawExprArena) -> Result<StreamMonitor, Error> {
        let mut monitor = constant_monitor(raw, 64, 0, 0)?;
        let df = raw.declare("DF", RawSort::bv(1)?);
        let zero = raw.bv(BvVal::zero(1));
        monitor
            .domain
            .bindings
            .insert(MachineSlot::Register(x86::DF), df);
        monitor.domain.requested = raw.apply(RawOp::Eq, &[df.expr(), zero])?;
        Ok(monitor)
    }

    fn leaf(
        raw: &RawExprArena,
        monitor: StreamMonitor,
        change: &str,
    ) -> Result<CheckedRefinement, Error> {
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
                context: x86::LONG,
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
        monitor.check(raw, &mut s, plan, 1)
    }

    fn request(left: &CheckedRefinement, right: &CheckedRefinement) -> EquivalenceProblem {
        EquivalenceProblem {
            left: left.subject().clone(),
            right: right.subject().clone(),
            reference: left.monitor.reference.clone(),
            domain: left.monitor.domain.clone(),
            observation: left.monitor.observation,
            assumptions: left.summary().assumptions().clone(),
            callees: BTreeMap::new(),
            termination: TerminationRequirement::Total,
        }
    }

    #[test]
    fn abi_register_preserves_nonvolatile_registers_and_ram() -> Test {
        let mut raw = RawExprArena::new();
        let monitor = x86_monitor(&mut raw)?;
        let abi = monitor.observation;
        let strict = ObservationPolicy::Register(RegId(0));
        let prove = |observation, change: &str| {
            leaf(
                &raw,
                StreamMonitor {
                    observation,
                    ..monitor.clone()
                },
                change,
            )
        };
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
        assert_eq!(
            compose_refinements(&left, &right, &request(&left, &right))
                .expect_err("different observations"),
            CompositionError::Observation
        );
        Ok(())
    }

    #[test]
    fn abi_register_requires_clear_df_at_both_boundaries() -> Test {
        let mut raw = RawExprArena::new();
        let mut monitor = x86_monitor(&mut raw)?;
        let std = format!("write_reg[{}, bv1] 1:bv1", x86::DF.0);
        assert!(matches!(
            leaf(&raw, monitor.clone(), &std),
            Err(Error::Diagnostic(d)) if d.clause == "stream residual effects"
        ));
        monitor.domain.requested = raw.boolean(true);
        assert!(matches!(
            leaf(&raw, monitor, ""),
            Err(Error::NarrowedDomain)
        ));
        Ok(())
    }

    #[test]
    fn abi_register_preserves_mxcsr_controls_not_status() -> Test {
        let mut raw = RawExprArena::new();
        let monitor = x86_monitor(&mut raw)?;
        let toggle = |mask: u32| {
            let reg = x86::MXCSR.0;
            let change = format!(
                "%0:bv32 = read_reg[{reg}, bv32]
                 %1:bv32 = xor %0, {mask}:bv32
                 write_reg[{reg}, bv32] %1"
            );
            leaf(&raw, monitor.clone(), &change)
        };
        toggle(0x3f)?;
        for bit in 6..16 {
            assert!(
                matches!(
                    toggle(1 << bit),
                    Err(Error::Diagnostic(d)) if d.clause == "stream residual effects"
                ),
                "MXCSR bit {bit}"
            );
        }
        Ok(())
    }

    #[test]
    fn abi_register_plain_return_preserves_pc_and_sp() -> Test {
        let mut raw = RawExprArena::new();
        let monitor = x86_monitor(&mut raw)?;
        for reg in [x86::RIP, x86::RSP] {
            let change = format!("write_reg[{}, bv64] 0:bv64", reg.0);
            assert!(
                matches!(
                    leaf(&raw, monitor.clone(), &change),
                    Err(Error::Diagnostic(d)) if d.clause == "stream residual effects"
                ),
                "clobbered {reg:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn abi_register_composition_checks_bank_digest_even_on_same_target() -> Test {
        // A linked `b .` and its identical supplied IR both admit partial
        // refinements. Only the machine ABI digest includes the physical bank.
        let kind = MachineKind::GbaAapcs;
        let at = Address {
            context: gba::ARM,
            pc: 0x0800_0000,
        };
        let abi = kind.target().abi();
        let lifted = Program::lift(
            kind,
            abi,
            &arch_gba::Gba,
            at.pc,
            &0xeaff_fffe_u32.to_le_bytes(),
            at,
        )?;
        let supplied = Program::supplied(at, kind, abi, lifted.original().function().clone())?;
        let mut raw = RawExprArena::new();
        let monitor = constant_monitor(&mut raw, 32, 0, 0)?;
        let prove = |body: &Program| {
            let mut s = Solver::new();
            let mut plan = Procedure::new(&mut s, body)?;
            plan.assume_environment("fixed decoded instruction fetch");
            plan.termination = TerminationStatus::Partial;
            plan.cut(&mut s, BlockId(0))?;
            monitor.clone().check(&raw, &mut s, plan, 4)
        };
        let left = prove(&lifted)?;
        let right = prove(&supplied)?;
        assert_eq!(left.summary.target(), right.summary.target());
        assert_eq!(left.summary.assumptions(), right.summary.assumptions());
        assert_ne!(left.summary.program().abi(), right.summary.program().abi());
        let mut pair = request(&left, &right);
        pair.termination = TerminationRequirement::Partial;
        assert_eq!(
            compose_refinements(&left, &right, &pair).expect_err("different ABI digests"),
            CompositionError::Environment
        );
        Ok(())
    }

    #[test]
    fn regrouped_32_bit_stream_addresses_respect_every_live_cap() -> Test {
        let kind = MachineKind::GbaAapcs;
        let body = Program::supplied(
            Address {
                context: gba::ARM,
                pc: 0,
            },
            kind,
            kind.target().abi(),
            ir_core::text::parse("fn @read() -> bv32 { entry: ret 0:bv32 }")?,
        )?;
        let mut raw = RawExprArena::new();
        let mut monitor = constant_monitor(&mut raw, 32, 4096, 3)?;
        let snapshot = monitor.reference.input().snapshot;
        let mut read = |address| {
            let addr = raw.bv(BvVal::from_u64(address, 64));
            raw.apply(RawOp::Select, &[snapshot.expr(), addr])
        };
        let bytes = [read(4096)?, read(4097)?];
        let zero = monitor.reference.initial();
        monitor.points.push(StreamPoint {
            block: BlockId(0),
            bindings: MachineBindings::new(),
            cursor: zero,
            state: zero,
            consume: Some(Consume::new(bytes)?),
        });
        // A plain result cannot match a register observation. Stop just
        // after both lanes, before any exit terms or queries can be built.
        let run = |extra: u64| -> Result<_, Error> {
            let mut s = Solver::new();
            let plan = Procedure::new(&mut s, &body)?;
            let before = s.len() as u64;
            let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
                live_nodes: before.saturating_add(extra),
                retained_bytes: u64::MAX,
            });
            let result = monitor
                .clone()
                .check_with_budget(&raw, &mut s, plan, 1, &mut budget);
            let growth = s.len() as u64 - before;
            assert!(growth <= extra, "grew by {growth} with {extra} slots");
            Ok((result, growth))
        };
        let (baseline, growth) = run(u64::MAX)?;
        assert!(matches!(baseline, Err(Error::AbiMismatch)));
        // Include the first add and every intermediate allocation during
        // ((4096 + cursor) + 1) -> (cursor + 4097), then zero-extension.
        for extra in 0..growth {
            assert!(matches!(
                run(extra)?.0,
                Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
            ));
        }
        Ok(())
    }

    #[test]
    fn x86_stream_control_state_respects_every_live_cap() -> Test {
        let source = format!(
            "fn @leaf() -> () {{
                entry:
                 write_reg[0, bv64] 0:bv64
                 write_reg[{}, bv1] 1:bv1
                 write_reg[{}, bv32] 8256:bv32
                 ret
            }}",
            x86::DF.0,
            x86::MXCSR.0,
        );
        let kind = MachineKind::X86SysVElf64;
        let body = Program::supplied(
            Address {
                context: x86::LONG,
                pc: 16,
            },
            kind,
            kind.target().abi(),
            ir_core::text::parse(&source)?,
        )?;
        let mut raw = RawExprArena::new();
        let mut monitor = constant_monitor(&mut raw, 64, 4096, 3)?;
        let df = raw.declare("DF", RawSort::bv(1)?);
        let zero = raw.bv(BvVal::zero(1));
        monitor
            .domain
            .bindings
            .insert(MachineSlot::Register(x86::DF), df);
        monitor.domain.requested = raw.apply(RawOp::Eq, &[df.expr(), zero])?;
        let snapshot = monitor.reference.input().snapshot;
        let mut read = |address| {
            let addr = raw.bv(BvVal::from_u64(address, 64));
            raw.apply(RawOp::Select, &[snapshot.expr(), addr])
        };
        let bytes = [read(4096)?, read(4097)?];
        let start = monitor.reference.initial();
        monitor.points.push(StreamPoint {
            block: BlockId(0),
            bindings: MachineBindings::new(),
            cursor: start,
            state: start,
            consume: Some(Consume::new(bytes)?),
        });
        let run = |extra: u64| -> Result<_, Error> {
            let mut s = Solver::new();
            let mut plan = Procedure::new(&mut s, &body)?;
            let before = s.len() as u64;
            let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
                live_nodes: before.saturating_add(extra),
                retained_bytes: u64::MAX,
            });
            // Stop at install so pre-existing procedure.rs::run queries do not
            // mask the DF/MXCSR reservation sweep inside StreamMonitor::finish.
            let result = monitor
                .clone()
                .install(&raw, &mut s, &mut plan, &mut budget);
            let growth = s.len() as u64 - before;
            assert!(growth <= extra, "grew by {growth} with {extra} slots");
            Ok((result, growth))
        };
        let (baseline, growth) = run(u64::MAX)?;
        assert!(baseline.is_ok(), "{baseline:?}");
        assert!(growth > 0);
        // Also assert the sweep crosses past install's annotate stage into
        // finish's DF/MXCSR reservations (not just Slice::new's +18 preflight).
        let mut reached_finish = false;
        for extra in 0..growth {
            let (result, stopped) = run(extra)?;
            assert!(
                matches!(
                    result,
                    Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
                ),
                "extra={extra}, growth={growth}, got {result:?}"
            );
            if stopped >= growth.saturating_sub(11) {
                reached_finish = true;
            }
        }
        assert!(reached_finish, "sweep never reached finish (growth={growth})");
        Ok(())
    }
}
