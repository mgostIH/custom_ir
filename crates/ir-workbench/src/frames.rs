//! SAT-backed transient frame-preservation crossing orchestration.
//!
//! Lives in `ir-workbench` so `ir-index` remains 100% free of `ir-sat` and
//! solver crates under all feature sets.
use ir_analysis::discover::Discovery;
use ir_core::{ast::BlockId, provenance::Address};
use ir_index::{
    Completeness, FlowLoss, IndirectEvidence, IndirectReason, Pc,
    whole::{
        CrossingKey, CrossingPrecheck, LeafVtables, run_frame_trial,
    },
};
use ir_sat::receipt::frame::{
    ActualBindings, CheckedFrames, ObjectIdentity, Preservation,
    PreservationRefusal as Reject, PreservationRequest, PreservationResult, ProtectedCell,
    SeparationBasis,
};
use std::collections::{BTreeMap, BTreeSet};

const MAX_TRIAL_ROUNDS: usize = 33;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameDestination {
    Transient,
    Persist,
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
    pub site: Option<Pc>,
    pub block: BlockId,
    pub initial: FlowLoss,
    pub metrics: FrameMetrics,
    pub proofs: Vec<Preservation>,
    pub remaining: Option<FlowLoss>,
    pub targets: Vec<Pc>,
    pub reason: Option<IndirectReason>,
    pub provider: Option<IndirectEvidence>,
    pub completeness: Completeness,
}

fn map_precheck(reason: CrossingPrecheck) -> Reject {
    match reason {
        CrossingPrecheck::Retirement => Reject::Retirement,
        CrossingPrecheck::Control => Reject::Control,
        CrossingPrecheck::Budget => Reject::Budget,
        CrossingPrecheck::UnknownGeneration => Reject::UnknownGeneration,
        CrossingPrecheck::Extent => Reject::Extent,
        CrossingPrecheck::Subject => Reject::Subject,
    }
}

/// Resolve original mapped L1 only. Storage is authenticated by the kernel;
/// the retirement inventory can only veto edges.
/// No observed-stability, library, replay, declaration or substitution inputs.
pub fn resolve_frames(
    basis: &SeparationBasis<'_>,
    readonly: &[(u64, &[u8])],
    loader: Option<LeafVtables<'_>>,
    retiring: &BTreeSet<Address>,
    destination: FrameDestination,
) -> Result<Vec<FrameResolution>, String> {
    if destination == FrameDestination::Persist {
        return Err(format!(
            "V{} cannot represent checked crossing evidence; request transient resolutions",
            ir_index::CURRENT_SCHEMA_VERSION
        ));
    }
    let programs = basis.frames().programs();
    let abi = programs
        .values()
        .next()
        .and_then(|p| p.stack_abi())
        .ok_or("missing machine ABI")?;
    let entries: BTreeMap<Address, String> = programs.keys().map(|&a| (a, String::new())).collect();

    let mut approved = BTreeSet::<CrossingKey>::new();
    let mut refused = BTreeSet::<CrossingKey>::new();
    let mut checked = BTreeMap::<CrossingKey, Vec<(ir_core::ast::RegId, ir_analysis::codeptr::flow::Path)>>::new();
    let mut sat_examined = BTreeMap::<(Address, BlockId), usize>::new();
    let mut sat_discharged = BTreeMap::<(Address, BlockId), usize>::new();
    let mut sat_rejected = BTreeMap::<(Address, BlockId), BTreeMap<Reject, usize>>::new();
    let mut proofs_by_site = BTreeMap::<(Address, BlockId), Vec<Preservation>>::new();

    let outcomes = {
        let mut round = 0usize;
        loop {
            let outcomes = run_frame_trial(
                &entries,
                abi,
                readonly,
                basis.writable(),
                loader,
                retiring,
                &approved,
                &refused,
                |entry| {
                    let p = programs.get(&entry).ok_or("not a checked original")?;
                    Ok(Discovery::single(
                        p.machine_original().ok_or("missing machine source")?,
                    ))
                },
            )?;
            let mut any_new_approved = false;
            for outcome in &outcomes {
                let site_id = (outcome.owner, outcome.block);
                for descriptor in &outcome.pending {
                    if let Some(prev_args) = checked.get(&descriptor.key) {
                        if prev_args != &descriptor.arguments {
                            return Err("frame trial descriptor arguments changed for the same CrossingKey".into());
                        }
                        continue;
                    }
                    checked.insert(descriptor.key.clone(), descriptor.arguments.clone());
                    *sat_examined.entry(site_id).or_default() += 1;
                    let cells: Vec<ProtectedCell> = descriptor
                        .key
                        .cells
                        .iter()
                        .map(|c| ProtectedCell {
                            root: ObjectIdentity {
                                owner: c.root.owner,
                                definition: c.root.definition,
                                register: c.root.register,
                                factory: c.root.factory,
                                generation: c.root.generation,
                                source: c.root.source.into(),
                            },
                            displacement: c.displacement,
                            bytes: c.bytes,
                        })
                        .collect();
                    let bindings = ActualBindings {
                        site: descriptor.key.call_block,
                        source: descriptor.key.call_source.into(),
                        target: descriptor.key.target,
                        arguments: &descriptor.arguments,
                    };
                    match basis.frames().preserves(PreservationRequest {
                        protected: &cells,
                        bindings,
                        basis,
                    }) {
                        PreservationResult::Preserved(proof) => {
                            *sat_discharged.entry(site_id).or_default() += 1;
                            proofs_by_site.entry(site_id).or_default().push(proof);
                            approved.insert(descriptor.key.clone());
                            any_new_approved = true;
                        }
                        PreservationResult::Refused(r) => {
                            *sat_rejected
                                .entry(site_id)
                                .or_default()
                                .entry(r)
                                .or_default() += 1;
                            refused.insert(descriptor.key.clone());
                        }
                    }
                }
            }
            round += 1;
            if !any_new_approved || round >= MAX_TRIAL_ROUNDS {
                break outcomes;
            }
        }
    };

    let mut resolutions = Vec::with_capacity(outcomes.len());
    for outcome in outcomes {
        let site_id = (outcome.owner, outcome.block);
        let mut rejected = sat_rejected.remove(&site_id).unwrap_or_default();
        let mut precheck_count = 0usize;
        for (reason, count) in outcome.precheck_rejected {
            precheck_count += count;
            *rejected.entry(map_precheck(reason)).or_default() += count;
        }
        let proofs = proofs_by_site.remove(&site_id).unwrap_or_default();
        let examined = sat_examined.remove(&site_id).unwrap_or(0) + precheck_count;
        let discharged = sat_discharged.remove(&site_id).unwrap_or(0);
        let success = outcome.eligible_before
            && !proofs.is_empty()
            && rejected.is_empty()
            && outcome.trial_eligible_after;
        let metrics = FrameMetrics {
            examined,
            discharged,
            rejected,
            unlocked: usize::from(success),
        };
        let remaining = (!success).then(|| outcome.remaining.unwrap_or(outcome.initial.clone()));
        resolutions.push(FrameResolution {
            owner: outcome.owner,
            site: outcome.site,
            block: outcome.block,
            initial: outcome.initial,
            metrics,
            proofs,
            remaining,
            targets: if success { outcome.targets } else { Vec::new() },
            reason: outcome.reason.filter(|_| success),
            provider: outcome.provider.filter(|_| success),
            completeness: if success {
                Completeness::Corroborated
            } else {
                Completeness::Open
            },
        });
    }
    Ok(resolutions)
}

/// Transient, single-image static resolution for x86-64 SysV ELF64 frames.
/// Rebinds every program against the immutable ELF64 bytes via `elf_basis`
/// and never mutates any persisted index.
pub fn resolve_elf_frames(
    file: &[u8],
    base: Option<u64>,
    frames: &CheckedFrames,
) -> Result<Vec<FrameResolution>, String> {
    let image = ir_image::elf::Executable::load(file, base)?;
    let basis = frames.elf_basis(file).map_err(|e| e.to_string())?;
    resolve_frames(
        &basis,
        ir_image::LoadedExecutable::Elf(&image)
            .static_dispatch()
            .spans(),
        None,
        &BTreeSet::new(),
        FrameDestination::Transient,
    )
}

/// Transient, single-image static resolution. Rebind every instruction
/// to the loaded executable mapping before supplying loader data and
/// DIR64-backed table words. Never import edges into the PE index.
pub fn resolve_pe_frames(
    file: &[u8],
    frames: &CheckedFrames,
) -> Result<Vec<FrameResolution>, String> {
    let image = ir_image::pe::Executable::load(file, None)?;
    let basis = frames.pe_basis(file).map_err(|e| e.to_string())?;
    if basis.writable() != image.initial_data_spans() {
        return Err("frame storage differs from the loaded section inventory".into());
    }
    let loader = LeafVtables {
        word: &|pc| image.table_word(pc),
        leaf_end: &|_| None,
    };
    resolve_frames(
        &basis,
        ir_image::LoadedExecutable::Pe(&image)
            .static_dispatch()
            .spans(),
        Some(loader),
        &BTreeSet::new(),
        FrameDestination::Transient,
    )
}
