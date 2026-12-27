//! Solver-neutral, bounded, transient frame-crossing trial descriptors.
//!
//! Nothing here imports `ir-sat`, persists an index row, emits a reusable fact,
//! or accepts a callback returning `bool` that could upgrade persisted index
//! facts. Only `ir_index::whole::run_frame_trial` constructs a scratch `Joined`
//! whose edges, producers, slots, and cache products are discarded after
//! producing `Vec<FrameTrialOutcome>`.
use super::*;
use crate::whole::{self, BuildOptions};
use ir_analysis::{
    discover::{Discovery, Limits},
    frame::FrameContract,
};
use std::num::NonZeroU64;

/// Solver-neutral object generation identity for a protected cell.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CrossingObject {
    pub owner: Address,
    pub definition: BlockId,
    pub register: RegId,
    pub factory: Address,
    pub generation: BlockId,
    pub source: crate::Pc,
}

/// Solver-neutral protected memory cell descriptor.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProtectedCellDescriptor {
    pub root: CrossingObject,
    pub displacement: i64,
    pub bytes: NonZeroU64,
}

/// Canonical key uniquely binding one crossing approval to a single original
/// caller site, call block, call source, target, and exact protected cells.
/// An approval for one site, depth, or displacement never applies to another.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CrossingKey {
    pub owner: Address,
    pub site_block: BlockId,
    pub call_block: BlockId,
    pub call_source: crate::Pc,
    pub target: Address,
    pub cells: Vec<ProtectedCellDescriptor>,
}

/// Complete solver-neutral descriptor emitted when a transient frame trial
/// needs an external preservation proof from `ir-workbench`.
#[derive(Clone, Debug)]
pub struct CrossingDescriptor {
    pub key: CrossingKey,
    pub arguments: Vec<(RegId, Path)>,
}

/// Solver-neutral local precheck refusal emitted before consulting `ir-sat`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CrossingPrecheck {
    Retirement,
    Control,
    Budget,
    UnknownGeneration,
    Extent,
    Subject,
}

/// Solver-neutral provisional outcome for one indirect site in a transient
/// frame trial.
///
/// `targets`, `provider`, and `trial_eligible_after` are scratch outputs only;
/// they carry proof authority only when every `approved` key was issued by
/// `ir_sat::receipt::frame::CheckedFrames::preserves` via
/// `ir_workbench::frames::resolve_frames`.
#[derive(Debug)]
pub struct FrameTrialOutcome {
    pub owner: Address,
    pub site: Option<crate::Pc>,
    pub block: BlockId,
    pub initial: FlowLoss,
    pub remaining: Option<FlowLoss>,
    pub targets: Vec<crate::Pc>,
    pub reason: Option<IndirectReason>,
    pub provider: Option<crate::IndirectEvidence>,
    pub eligible_before: bool,
    pub trial_eligible_after: bool,
    pub precheck_rejected: BTreeMap<CrossingPrecheck, usize>,
    pub pending: Vec<CrossingDescriptor>,
}

/// Read-only view of pre-approved/refused crossing keys for a single scratch trial.
pub(in crate::whole) struct TrialState<'a> {
    pub approved: &'a BTreeSet<CrossingKey>,
    pub refused: &'a BTreeSet<CrossingKey>,
}

#[derive(Default)]
pub(in crate::whole) struct Attempts {
    precheck_rejected: BTreeMap<CrossingPrecheck, usize>,
    approved: Vec<CrossingKey>,
    pending: Vec<CrossingDescriptor>,
    examined: usize,
}

pub(in crate::whole) type Ledger = BTreeMap<(Address, BlockId), Attempts>;

pub(in crate::whole) struct Pass<'a> {
    pub state: TrialState<'a>,
    pub retiring: &'a BTreeSet<Address>,
    pub attempts: Ledger,
    pub outcomes: Vec<FrameTrialOutcome>,
}

/// Run one isolated, transient frame-crossing trial over original mapped L1.
///
/// The returned outcomes never modify any index archive, reuse cache, or
/// persisted row. Callers needing proof-backed resolution should use
/// `ir_workbench::frames::resolve_frames`.
#[allow(clippy::too_many_arguments)]
pub fn run_frame_trial(
    entries: &BTreeMap<Address, String>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    initial_data: &[(u64, &[u8])],
    loader: Option<whole::LeafVtables<'_>>,
    retiring: &BTreeSet<Address>,
    approved: &BTreeSet<CrossingKey>,
    refused: &BTreeSet<CrossingKey>,
    load: impl FnMut(Address) -> Result<Discovery, String>,
) -> Result<Vec<FrameTrialOutcome>, String> {
    let options = BuildOptions {
        frame_contract: FrameContract::AbiPrivateLocals,
        initial_data,
        layout_loader: loader,
        ..Default::default()
    };
    let mut pass = Pass {
        state: TrialState { approved, refused },
        retiring,
        attempts: Ledger::new(),
        outcomes: Vec::new(),
    };
    whole::build_once(
        entries,
        abi,
        readonly,
        Limits::default(),
        options,
        whole::cache::Cache::new(options.cache),
        None,
        false,
        None,
        None,
        Some(&mut pass),
        load,
    )??;
    Ok(pass.outcomes)
}

impl Pass<'_> {
    pub(in crate::whole) fn finish(&mut self, baseline: &Joined, trial: Joined) {
        for (&owner, sites) in &baseline.records {
            for before in sites {
                let Some(block) = before.block.map(BlockId) else {
                    continue;
                };
                let Some(initial) = baseline
                    .losses
                    .get(&owner)
                    .and_then(|ls| FlowLoss::for_site(before, ls))
                else {
                    continue;
                };
                let Some(after) = trial.records.get(&owner).and_then(|rows| {
                    rows.iter().find(|r| {
                        (r.block, r.source, r.kind) == (before.block, before.source, before.kind)
                    })
                }) else {
                    continue;
                };
                let attempts = self.attempts.remove(&(owner, block)).unwrap_or_default();
                let remaining = trial
                    .losses
                    .get(&owner)
                    .and_then(|ls| FlowLoss::for_site(after, ls));
                let eligible_before = initial.blocker == Blocker::InterveningCallClobber
                    && initial.budget.is_none()
                    && before.evidence.full_writer_inventory()
                    && before.targets.is_empty();
                let trial_eligible_after = remaining.is_none()
                    && after.completeness == Completeness::Corroborated
                    && !after.targets.is_empty()
                    && after.evidence.full_writer_inventory()
                    && after.evidence.installed.is_some()
                    && !after.evidence.conditions.observed_vptr_stability;
                self.outcomes.push(FrameTrialOutcome {
                    owner,
                    site: before.source,
                    block,
                    initial: initial.clone(),
                    remaining: remaining.cloned(),
                    targets: after.targets.clone(),
                    reason: after.reason,
                    provider: Some(after.evidence.clone()),
                    eligible_before,
                    trial_eligible_after,
                    precheck_rejected: attempts.precheck_rejected,
                    pending: attempts.pending,
                });
            }
        }
    }
}

impl World<'_, '_, '_> {
    // Per-demand cache, keyed by original block identity *and* exact cell.
    // The ordinary read recheck cannot reuse this at another call, depth or
    // displacement, including another invocation of the very same helper.
    pub(super) fn certified(&self, call: &Block, base: Base, offset: i64, work: &Work) -> bool {
        let Some(attempts) = &work.crossings else {
            return false;
        };
        attempts.approved.iter().any(|key| {
            key.cells.iter().any(|cell| {
                let root = cell.root;
                base == Base::Result(root.definition, root.register)
                    && offset == cell.displacement
                    && u64::from(self.width.bits() / 8) == cell.bytes.get()
                    && std::ptr::eq(
                        call,
                        &self.bodies[&root.owner].0.blocks[key.call_block.0 as usize],
                    )
            })
        })
    }

    pub(super) fn checked_crossing(
        &self,
        d: &Demand,
        at: BlockId,
        p: &crate::InstalledProducer,
        work: &mut Work,
    ) -> Option<bool> {
        let trial = self.links.frame_trial?;
        let call = &self.bodies[&d.owner].0.blocks[at.0 as usize];
        let target = call.callee?;
        let Base::Result(definition, register) = d.value.base else {
            return Some(false);
        };
        if work
            .crossings
            .as_ref()
            .is_some_and(|a| a.examined >= 32)
        {
            return work.limit(BudgetKind::CallDepth, d, At::end(at));
        }
        work.charge(1 + p.stamps.len(), d, At::end(at))?;
        let site_block = work.site_block?;
        let build = || -> Result<CrossingDescriptor, CrossingPrecheck> {
            if self.links.retiring.contains(&target) {
                return Err(CrossingPrecheck::Retirement);
            }
            if call.indirect_call
                || call.clobber.is_some()
                || !self.writes.contains_key(&target)
                || !self
                    .bodies
                    .get(&target)
                    .is_some_and(|(_, row)| row.immutable_barrier())
            {
                return Err(CrossingPrecheck::Control);
            }
            if self.bodies[&target]
                .0
                .blocks
                .iter()
                .flat_map(|b| &b.stores)
                .any(|s| matches!(s.address_loss, Some((SliceFailure::Budget(_), _))))
            {
                return Err(CrossingPrecheck::Budget);
            }
            let [arm] = p.origin.chain.as_slice() else {
                return Err(CrossingPrecheck::UnknownGeneration);
            };
            if d.possible_alias_write
                || p.origin.generation.publication.is_some()
                || p.origin.constructor.is_some()
                || !arm.cleanup_slots.is_empty()
                || !arm.null.is_empty()
                || !arm.alternatives.is_empty()
                || p.stamps.iter().any(|s| {
                    s.register != register.0
                        || s.open_call_preservation
                        || self.linked_replacement(target, d.value.base, s.offset, |r| {
                            call.argument(r)
                        })
                })
            {
                return Err(CrossingPrecheck::UnknownGeneration);
            }
            let root = CrossingObject {
                owner: d.owner,
                definition,
                register,
                factory: arm.owner.into(),
                generation: BlockId(p.origin.generation.block),
                source: p.origin.generation.source,
            };
            let bytes =
                NonZeroU64::new(u64::from(self.width.bits() / 8)).ok_or(CrossingPrecheck::Extent)?;
            let cells: Vec<_> = p
                .stamps
                .iter()
                .map(|s| ProtectedCellDescriptor {
                    root,
                    displacement: s.offset,
                    bytes,
                })
                .collect();
            let call_source = call.call_source.ok_or(CrossingPrecheck::Subject)?;
            Ok(CrossingDescriptor {
                key: CrossingKey {
                    owner: d.owner,
                    site_block,
                    call_block: at,
                    call_source: call_source.into(),
                    target,
                    cells,
                },
                arguments: call.arguments.clone(),
            })
        };
        let attempts = work.crossings.get_or_insert_with(Default::default);
        attempts.examined += 1;
        match build() {
            Ok(descriptor) => {
                if trial.approved.contains(&descriptor.key) {
                    attempts.approved.push(descriptor.key);
                    Some(true)
                } else if trial.refused.contains(&descriptor.key) {
                    Some(false)
                } else {
                    attempts.pending.push(descriptor);
                    Some(false)
                }
            }
            Err(r) => {
                *attempts.precheck_rejected.entry(r).or_default() += 1;
                Some(false)
            }
        }
    }
}
