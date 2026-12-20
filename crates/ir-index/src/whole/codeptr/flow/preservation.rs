//! A transient second join. Nothing here is an index row, a reusable fact or
//! a new source of targets: only an installed-return epoch may ask the kernel.
use super::*;
use crate::whole::{self, BuildOptions};
use ir_analysis::{
    discover::{Discovery, Limits},
    frame::FrameContract,
};
use ir_sat::receipt::frame::{
    ActualBindings, CheckedFrames, ObjectIdentity, Preservation, PreservationRefusal as Reject,
    PreservationRequest, PreservationResult, ProtectedCell, SeparationBasis,
};
use std::num::NonZeroU64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameDestination {
    Transient,
    PersistV29,
}
#[derive(Debug, Default)]
pub struct FrameMetrics {
    pub examined: usize,
    pub discharged: usize,
    pub rejected: BTreeMap<Reject, usize>,
    pub unlocked: usize,
}
#[derive(Debug)]
pub struct FrameResolution {
    pub owner: Address,
    pub site: Option<crate::Pc>,
    pub block: BlockId,
    pub initial: FlowLoss,
    pub metrics: FrameMetrics,
    pub proofs: Vec<Preservation>,
    pub remaining: Option<FlowLoss>,
    pub targets: Vec<crate::Pc>,
    pub reason: Option<IndirectReason>,
    pub provider: Option<crate::IndirectEvidence>,
    pub completeness: Completeness,
}
#[derive(Default)]
pub(in crate::whole) struct Attempts {
    metrics: FrameMetrics,
    proofs: Vec<Preservation>,
}
pub(in crate::whole) type Ledger = BTreeMap<(Address, BlockId), Attempts>;
pub(in crate::whole) struct Pass<'a> {
    pub frames: &'a CheckedFrames,
    pub retiring: &'a BTreeSet<Address>,
    pub attempts: Ledger,
    resolutions: Vec<FrameResolution>,
}

/// Resolve original mapped L1 only. `writable` is the loader's mutable data
/// inventory (excluding stacks and devices); `retiring` can only veto edges.
/// No observed-stability, library, replay, declaration or substitution inputs.
pub fn resolve_frames(
    frames: &CheckedFrames,
    readonly: &[(u64, &[u8])],
    writable: &[(u64, &[u8])],
    loader: Option<whole::LeafVtables<'_>>,
    retiring: &BTreeSet<Address>,
    destination: FrameDestination,
) -> Result<Vec<FrameResolution>, String> {
    if destination == FrameDestination::PersistV29 {
        return Err(
            "V29 cannot represent checked crossing evidence; request transient resolutions".into(),
        );
    }
    let programs = frames.programs();
    let abi = programs
        .values()
        .next()
        .and_then(|p| p.stack_abi())
        .ok_or("missing machine ABI")?;
    let entries = programs.keys().map(|&a| (a, String::new())).collect();
    let options = BuildOptions {
        frame_contract: FrameContract::AbiPrivateLocals,
        initial_data: writable,
        layout_loader: loader,
        ..Default::default()
    };
    let mut pass = Pass {
        frames,
        retiring,
        attempts: Ledger::new(),
        resolutions: Vec::new(),
    };
    whole::build_once(
        &entries,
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
        |entry| {
            let p = programs.get(&entry).ok_or("not a checked original")?;
            let mut d = Discovery::default();
            d.functions.insert(entry, p.original().function().clone());
            d.provenance.insert(
                entry,
                p.machine_body()
                    .ok_or("missing machine source")?
                    .provenance
                    .clone(),
            );
            Ok(d)
        },
    )?;
    Ok(pass.resolutions)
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
                let Attempts {
                    mut metrics,
                    proofs,
                } = self.attempts.remove(&(owner, block)).unwrap_or_default();
                let remaining = trial
                    .losses
                    .get(&owner)
                    .and_then(|ls| FlowLoss::for_site(after, ls));
                let success = initial.blocker == Blocker::InterveningCallClobber
                    && initial.budget.is_none()
                    && before.evidence.full_writer_inventory()
                    && before.targets.is_empty()
                    && !proofs.is_empty()
                    && metrics.rejected.is_empty()
                    && remaining.is_none()
                    && after.completeness == Completeness::Corroborated
                    && !after.targets.is_empty()
                    && after.evidence.full_writer_inventory()
                    && after.evidence.installed.is_some()
                    && !after.evidence.conditions.observed_vptr_stability;
                metrics.unlocked = usize::from(success);
                self.resolutions.push(FrameResolution {
                    owner,
                    site: before.source,
                    block,
                    initial: initial.clone(),
                    metrics,
                    proofs,
                    remaining: (!success).then(|| remaining.unwrap_or(initial).clone()),
                    targets: if success {
                        after.targets.clone()
                    } else {
                        Vec::new()
                    },
                    reason: after.reason.filter(|_| success),
                    provider: success.then(|| after.evidence.clone()),
                    completeness: if success {
                        Completeness::Corroborated
                    } else {
                        Completeness::Open
                    },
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
        attempts
            .proofs
            .iter()
            .filter_map(Preservation::crossing)
            .any(|proof| {
                proof.cells.iter().any(|cell| {
                    let root = cell.root;
                    base == Base::Result(root.definition, root.register)
                        && offset == cell.displacement
                        && u64::from(self.width.bits() / 8) == cell.bytes.get()
                        && std::ptr::eq(
                            call,
                            &self.bodies[&root.owner].0.blocks[proof.block.0 as usize],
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
        let frames = self.links.frames?;
        let call = &self.bodies[&d.owner].0.blocks[at.0 as usize];
        let target = call.callee?;
        let Base::Result(definition, register) = d.value.base else {
            return Some(false);
        };
        if work
            .crossings
            .as_ref()
            .is_some_and(|a| a.metrics.examined >= 32)
        {
            return work.limit(BudgetKind::CallDepth, d, At::end(at));
        }
        work.charge(1 + p.stamps.len(), d, At::end(at))?;
        let check = || -> Result<Preservation, Reject> {
            if self.links.retiring.contains(&target) {
                return Err(Reject::Retirement);
            }
            if call.indirect_call
                || call.clobber.is_some()
                || !self.writes.contains_key(&target)
                || !self
                    .bodies
                    .get(&target)
                    .is_some_and(|(_, row)| row.immutable_barrier())
            {
                return Err(Reject::Control);
            }
            if self.bodies[&target]
                .0
                .blocks
                .iter()
                .flat_map(|b| &b.stores)
                .any(|s| matches!(s.address_loss, Some((SliceFailure::Budget(_), _))))
            {
                return Err(Reject::Budget);
            }
            let [arm] = p.origin.chain.as_slice() else {
                return Err(Reject::UnknownGeneration);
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
                return Err(Reject::UnknownGeneration);
            }
            let root = ObjectIdentity {
                owner: d.owner,
                definition,
                register,
                factory: arm.owner.into(),
                generation: BlockId(p.origin.generation.block),
                source: p.origin.generation.source.into(),
            };
            let bytes = NonZeroU64::new(u64::from(self.width.bits() / 8)).ok_or(Reject::Extent)?;
            let cells: Vec<_> = p
                .stamps
                .iter()
                .map(|s| ProtectedCell {
                    root,
                    displacement: s.offset,
                    bytes,
                })
                .collect();
            let bindings = ActualBindings {
                site: at,
                source: call.call_source.ok_or(Reject::Subject)?,
                target,
                arguments: &call.arguments,
            };
            let basis = SeparationBasis {
                writable: self.initial.ok_or(Reject::Extent)?.ranges(),
                frame: FrameContract::AbiPrivateLocals,
            };
            match frames.preserves(PreservationRequest {
                protected: &cells,
                bindings,
                basis,
            }) {
                PreservationResult::Preserved(proof) => Ok(proof),
                PreservationResult::Refused(r) => Err(r),
            }
        };
        let attempts = work.crossings.get_or_insert_with(Default::default);
        attempts.metrics.examined += 1;
        match check() {
            Ok(proof) => {
                attempts.metrics.discharged += 1;
                attempts.proofs.push(proof);
                Some(true)
            }
            Err(r) => {
                *attempts.metrics.rejected.entry(r).or_default() += 1;
                Some(false)
            }
        }
    }
}
