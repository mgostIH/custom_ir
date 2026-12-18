//! Conditional L2 evidence for external calls. Executable L1 and discovery are unchanged.
use super::{guards::GuardAnalysis, register_width};
use crate::{
    Analysis,
    effects::{Effects, MemoryRegion, RegionBase, Stride},
    extract::{Interface, destination},
    frame::FrameContract,
    module,
    project::{BoundSummaries, SummaryContract, SummaryStack, Verification, VerifiedSummary},
    stride::AddressArithmetic,
};
use arch_common::Abi;
use ir_core::{
    ast::{BlockId, Function, RegId, Width},
    provenance::{Address, Provenance, Site},
};
use ir_passes::ReadOnlyImage;
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StatefulDisposition {
    /// Register guards were entailed. Effects remain conditional on the receipt's
    /// coverage, including its bus and stack projection assumptions.
    Applied,
    /// No evidence from the summary was applied. The call keeps baseline treatment.
    Retained { reason: String },
}

#[derive(Clone, Debug)]
pub struct StatefulCall {
    pub callee: Address,
    pub disposition: StatefulDisposition,
    summary: Arc<Summary>,
}

#[derive(Debug)]
struct Summary {
    contract: SummaryContract,
    verification: Verification,
    interface: Interface,
    effects: Effects,
}

impl StatefulCall {
    pub fn contract(&self) -> &SummaryContract {
        &self.summary.contract
    }

    pub fn verification(&self) -> &Verification {
        &self.summary.verification
    }

    pub(crate) fn interface(&self) -> Option<&Interface> {
        matches!(self.disposition, StatefulDisposition::Applied).then_some(&self.summary.interface)
    }

    pub(crate) fn effects(&self) -> Option<&Effects> {
        matches!(self.disposition, StatefulDisposition::Applied).then_some(&self.summary.effects)
    }
}

impl Analysis {
    /// Direct calls for which an external stateful receipt was considered. Resident
    /// callees are analyzed from their bodies rather than these receipts.
    pub fn stateful_calls(&self) -> impl Iterator<Item = (&(Address, BlockId), &StatefulCall)> {
        self.calls.iter().filter_map(|(site, call)| Some((site, call.stateful.as_ref()?)))
    }
}

/// Analyze the supplied L1 without rewriting its calls. The caller must select
/// receipts for this image, ABI and memory bus. Machine effects and inferred
/// types from an admitted receipt are conditional evidence; passing a register
/// guard does not independently prove the receipt's machine-code claims.
pub fn analyze(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
    provenance: &BTreeMap<Address, Provenance>,
    frame: FrameContract,
    readonly: Option<&ReadOnlyImage<'_>>,
    bound: &BoundSummaries,
) -> Result<Analysis, String> {
    module::analyze_stateful(functions, abi, limit, provenance, frame, readonly, bound)
        .map_err(|error| error.to_string())
}

pub(crate) type Sites = BTreeMap<Address, BTreeMap<BlockId, StatefulCall>>;

fn is_stateful(record: &VerifiedSummary) -> bool {
    if record.guarded_return.is_some() { return false; }
    let e = &record.footprint;
    e.unknown_memory_read || e.unknown_memory_write
        || !e.memory_reads.is_empty() || !e.memory_writes.is_empty()
        || !e.relative_reads.is_empty() || !e.relative_writes.is_empty()
}

fn byte_span(base: RegionBase, offset: i64, size: u64, address_width: Width) -> MemoryRegion {
    MemoryRegion {
        base,
        offset,
        arithmetic: AddressArithmetic::Native,
        address_width,
        width: Width::B8,
        // A byte envelope is a may-touch span, not a claim about access width or count.
        stride: (size > 1).then_some(Stride { step: 1, index_bounds: Some((0, size - 1)) }),
    }
}

fn summary(target: Address, record: &VerifiedSummary, abi: &Abi<'_>) -> Summary {
    let c = &record.contract;
    let footprint = &record.footprint;
    let register_inputs = footprint.register_reads.iter().copied().map(RegId).collect();
    let register_outputs = footprint.register_writes.iter().chain(&c.clobbers).copied().map(RegId).collect();
    let effects = Effects {
        register_inputs,
        register_outputs,
        memory_reads: footprint.memory_reads.iter().map(|r| {
            byte_span(RegionBase::Global(r.start), 0, r.end - r.start, abi.pointer_width)
        }).chain(footprint.relative_reads.iter().map(|r| {
            byte_span(RegionBase::Register(RegId(r.register)), r.start, r.end.abs_diff(r.start), abi.pointer_width)
        })).collect(),
        memory_writes: footprint.memory_writes.iter().map(|r| {
            byte_span(RegionBase::Global(r.start), 0, r.end - r.start, abi.pointer_width)
        }).chain(footprint.relative_writes.iter().map(|r| {
            byte_span(RegionBase::Register(RegId(r.register)), r.start, r.end.abs_diff(r.start), abi.pointer_width)
        })).collect(),
        stateful_callees: [target].into(),
        trap: footprint.may_trap,
        unknown_memory_read: footprint.unknown_memory_read,
        unknown_memory_write: footprint.unknown_memory_write,
        ..Effects::default()
    };
    let interface = Interface {
        inputs: effects.register_inputs.iter().copied().filter(|&r| abi.is_arg_register(r)).collect(),
        outputs: effects.register_outputs.iter().copied().filter(|&r| abi.is_result_register(r)).collect(),
        // Footprint writes and clobbers are may-effects. Only spec results
        // bind a new value on every normal return.
        definite: c.results.iter().map(|b| RegId(b.register)).filter(|&r| abi.is_result_register(r)).collect(),
        clobbers: Default::default(), // opaque: not a closed body
        returning_preserved: Default::default(),
        fixed_writes: None,
        opaque: true,
        unmodeled: false,
        declared_noreturn: false,
        sp_exit: None,
    };
    Summary { contract: c.clone(), verification: record.verification.clone(), interface, effects }
}

fn compatible(record: &VerifiedSummary, abi: &Abi<'_>, frame: FrameContract) -> Result<(), String> {
    let c = &record.contract;
    if matches!(c.stack, SummaryStack::AbiPrivate { .. }) && frame != FrameContract::AbiPrivateLocals {
        return Err("summary requires an ABI-private stack projection".into());
    }
    let footprint = &record.footprint;
    let bits = abi.pointer_width.bits();
    if c.parameters.iter().any(|b| !abi.args.contains(&RegId(b.register)))
        || c.results.iter().any(|b| !abi.results.contains(&RegId(b.register)))
        || c.parameters.iter().chain(&c.results).any(|b| b.width > bits)
        || c.clobbers.iter().chain(&footprint.register_writes).any(|&r| {
            let reg = RegId(r);
            reg == abi.stack_pointer || abi.callee_saved.contains(&reg)
        })
        || (matches!(c.stack, SummaryStack::AbiPrivate { .. }) && !c.preserved.contains(&abi.stack_pointer.0))
    {
        return Err("summary register interface is incompatible with the selected ABI".into());
    }
    if footprint.relative_reads.iter().chain(&footprint.relative_writes).any(|range| {
        !c.parameters.iter().any(|b| b.register == range.register && b.width == bits)
    }) || (bits < 64 && footprint.memory_reads.iter().chain(&footprint.memory_writes).any(|r| {
        r.end > 1u64 << bits
    })) {
        return Err("summary memory envelope is incompatible with the selected pointer width".into());
    }
    Ok(())
}

pub(crate) fn prepare(
    functions: module::Bodies<'_>,
    abi: &Abi<'_>,
    frame: FrameContract,
    bound: &BoundSummaries,
) -> Sites {
    let mut sites = BTreeMap::new();
    let mut summaries = BTreeMap::new();
    for (&caller, f) in functions.iter() {
        let mut guards = None;
        let mut widths = None;
        for (block, body) in f.blocks.iter().enumerate() {
            let Some(target) = destination(&body.term).filter(|a| functions.get(a).is_none()) else {
                continue;
            };
            let Some(bound) = bound.get(&target).filter(|b| is_stateful(&b.record)) else {
                continue;
            };
            let block = BlockId(block as u32);
            let record = &bound.record;
            let widths = widths.get_or_insert_with(|| {
                f.blocks.iter().flat_map(|b| &b.insts)
                    .filter_map(|inst| register_width(&inst.op).map(|(r, w)| (r, w.bits())))
                    .collect::<BTreeMap<_, _>>()
            });
            let compatible = compatible(record, abi, frame).and_then(|()| bound.bus_admits()).and_then(|()| {
                let c = &record.contract;
                if c.parameters.iter().chain(&c.results).any(|b| {
                    widths.get(&RegId(b.register)).is_some_and(|&w| b.width != w)
                }) {
                    return Err("summary register width differs from the caller IR".into());
                }
                Ok(())
            });
            let admitted = if compatible.is_ok() && !record.contract.preconditions.is_empty() {
                guards.get_or_insert_with(|| GuardAnalysis::new(f, abi)).as_ref().map_err(Clone::clone).and_then(|analysis| {
                    analysis.check(Site::Term(block), &record.contract.preconditions)
                })
            } else {
                compatible
            };
            let disposition = match admitted {
                Ok(()) => StatefulDisposition::Applied,
                Err(reason) => StatefulDisposition::Retained { reason },
            };
            let summary = summaries.entry(target).or_insert_with(|| Arc::new(summary(target, record, abi)));
            sites.entry(caller).or_insert_with(BTreeMap::new).insert(block, StatefulCall {
                callee: target, disposition, summary: Arc::clone(summary),
            });
        }
    }
    sites
}
