//! Row-local checks run on full and targeted reads. The latter must fetch the
//! source and footprint rows, not trust a serialized disjointness verdict.
use crate::{FunctionSummary, GlobalRegion, GlobalSpan, Header, LinkedStamp, Pc};
use ir_analysis::memory::{Freshness, Preservation};
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum FieldBase {
    /// Structural view at the observing function, never an allocation identity.
    Object(Pc),
    Vtable(u64),
    GlobalBase(u64),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FieldKey { pub base: FieldBase, pub byte_offset: i64 }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WriterCoverage { ClosedImageObserved, OpaqueOrExternal }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WriterAccounting { pub field: FieldKey, pub coverage: WriterCoverage }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VptrPreservation {
    pub installation: ir_analysis::codeptr::flow::Stamp,
    pub across: Pc,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum PairSource {
    Registers { data: u16, table: u16 },
    Fields { data: i64, table: i64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FatPointer {
    pub source: PairSource,
    pub data_argument: u16,
    pub slot: i64,
    pub conditions: ir_analysis::codeptr::Conditions,
}

impl crate::IndirectRecord {
    pub(super) fn ownership_dependencies(&self, mut add: impl FnMut(Pc)) {
        let e = &self.evidence;
        if let Some(escape) = e.fresh.as_ref().and_then(|o| o.fresh_except_escaped_to.as_ref()) {
            for p in &escape.publications { add(p.writer); }
            for s in &escape.calls { add(s.caller); add(s.callee); }
        }
        if let Some(p) = e.vptr_immutable_post_ctor {
            add(p.installation.writer);
            add(p.across);
            for &target in &self.targets { add(target); }
        }
        if e.writer_accounting.is_some() { for w in &e.writers { add(w.function); } }
    }

    pub(super) fn validate_ownership_refs<'a>(&self, header: &Header, owner: &FunctionSummary,
        lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> Result<(), String> {
        let e = &self.evidence;
        if let Some(p) = e.vptr_immutable_post_ctor {
            let Some((_, abi)) = crate::query::register_model(header) else { return Err("missing receiver ABI".into()) };
            let index = e.slot.and_then(|s| crate::dispatch::slot_index(s.offset, abi.pointer_width.bits()));
            let calls = |pc| owner.calls.iter().any(|edge| edge.kind == crate::EdgeKind::Direct && edge.target == pc);
            if !calls(p.installation.writer) || !calls(p.across)
                || lookup(p.installation.writer).is_none_or(|r| !r.receiver_stamps.contains(&p.installation))
                || lookup(p.across).is_none_or(|r| !r.immutable_barrier())
                || self.targets.first().and_then(|&target| lookup(target)).is_none_or(|r|
                    index.is_none_or(|slot| !r.method_slots.contains(&(p.installation.table, slot as u16)))) {
                return Err("unbound immutable vptr installation or call".into());
            }
        }
        if let Some(WriterAccounting { field: FieldKey { base: FieldBase::Object(pc), .. }, .. }) = e.writer_accounting
            && owner.entry != pc { return Err("unbound callback shape".into()); }
        if e.writer_accounting.is_some() && e.writers.iter().any(|w| lookup(w.function).is_none_or(|r|
            r.failure.is_some() || w.block >= r.blocks || w.instruction >= r.ops as usize)) {
            return Err("unbound callback field writer".into());
        }
        Ok(())
    }

    pub(super) fn validate_ownership(&self, header: &Header) -> Result<(), String> {
        let e = &self.evidence;
        if matches!(self.reason.as_deref(), Some("observed_mutable_callback_writers" | "singleton_global_assuming_no_external_runtime_registration_override"))
                && e.writer_accounting.is_none()
            || self.reason.as_deref() == Some("vptr_immutable_post_ctor") && e.vptr_immutable_post_ctor.is_none()
            || self.reason.as_deref() == Some("separated_fat_pointer") && e.fat_pointer.is_none() {
            return Err("missing ownership evidence".into());
        }
        if e.writer_accounting.is_none() && e.vptr_immutable_post_ctor.is_none() && e.fat_pointer.is_none() {
            return Ok(());
        }
        if self.completeness != crate::Completeness::Corroborated || self.targets.is_empty() {
            return Err("ownership evidence requires a corroborated transfer".into());
        }
        if let Some(a) = e.writer_accounting {
            let closed = self.reason.as_deref() == Some("singleton_global_assuming_no_external_runtime_registration_override");
            let coordinate = match a.field.base {
                FieldBase::GlobalBase(base) => base.checked_add_signed(a.field.byte_offset).filter(|&p| self.location == Some(p)),
                FieldBase::Object(_) | FieldBase::Vtable(_) => Some(a.field.byte_offset as u64),
            };
            if closed != (a.coverage == WriterCoverage::ClosedImageObserved) || self.targets.len() > 16 || e.writers.len() > 32
                || e.writers_truncated || !closed && e.writers.is_empty() || coordinate.is_none()
                || e.writers.iter().any(|w| Some(w.base) != coordinate || !self.targets.contains(&w.target) || w.stride != 0 || w.count != Some(1))
                || self.reason.as_deref() == Some("observed_mutable_callback_writers")
                    && self.targets.iter().any(|&t| !e.writers.iter().any(|w| w.target == t)) {
                return Err("invalid mutable callback writer accounting".into());
            }
        }
        if let Some(p) = e.vptr_immutable_post_ctor {
            let s = p.installation;
            if !header.semantic_contract.assumptions.vptr_immutable_post_ctor || s.returned
                || header.semantic_contract.immutable_vtables.binary_search(&s.table).is_err()
                || self.reason.as_deref() != Some("vptr_immutable_post_ctor") || self.targets.len() != 1
                || !matches!(e.writers.as_slice(), [w] if w.function == s.writer && w.source == Some(s.store)
                    && self.targets == [w.target] && e.slot.is_some_and(|slot| slot.vptr == Some(s.offset) && slot.table(w.base) == s.table)) {
                return Err("invalid immutable vptr premise".into());
            }
        }
        if let Some(pair) = e.fat_pointer {
            let Some((_, abi)) = crate::query::register_model(header) else { return Err("missing pair ABI".into()) };
            let width = i64::from(abi.pointer_width.bits() / 8);
            let valid = match pair.source {
                PairSource::Registers { data, table } => abi.args.windows(2).any(|a| a[0].0 == data && a[1].0 == table),
                PairSource::Fields { data, table } => data.checked_add(width) == Some(table),
            };
            if !valid || pair.slot < 0 || pair.slot % width != 0 || !abi.args.iter().any(|r| r.0 == pair.data_argument)
                || e.slot.map(|s| s.offset).or_else(|| e.parameter_table.as_ref().map(|s| s.offset)) != Some(pair.slot) {
                return Err("invalid separated pointer pair".into());
            }
        }
        Ok(())
    }
}

impl FunctionSummary {
    pub(crate) fn immutable_barrier(&self) -> bool {
        self.eligible_fresh_writer() && !self.declared && !self.linked_library && !self.effects.unknown_call
            && !self.effects.unresolved_indirect && !self.effects.host_observer && self.method_slots.is_empty()
            && !self.method_slots_truncated && self.receiver_stamps.is_empty() && self.calls.is_empty()
    }

    /// P1 deliberately includes unlisted frame loads in global top. Only
    /// discharge that *read* uncertainty when L1 independently accounts for
    /// every access, with no possible incoming effect from another body.
    pub(crate) fn only_frame_reads_unplaced(&self) -> bool {
        let flags = &self.effects;
        self.unlisted.frame[0] != 0 && self.unlisted.entry[0] == 0 && self.unlisted.other[0] == 0
            && self.unknown_sites.read.is_empty() && !self.unknown_sites.read_truncated
            && self.accesses.is_empty() && self.delegated_accesses.is_empty()
            && self.calls.is_empty() && self.indirect_sites.iter().flatten().next().is_none()
            && !self.local_unresolved && !self.unmodeled_here && !self.linked_library
            && !flags.unknown_call && !flags.unresolved_indirect && !flags.device_read && !flags.trap_resumes
            && self.direct_globals.reads == [GlobalSpan::UnknownGlobal] && self.transitive_globals == self.direct_globals
    }
}

pub(super) fn validate_escape<'a>(origin: &Freshness, link: Option<&LinkedStamp>, header: &Header,
    lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
    let Some(e) = &origin.fresh_except_escaped_to else { return true };
    if !origin.valid_escape() { return false; }
    let bytes = u64::from(origin.bits / 8);
    let contract = &header.semantic_contract;
    let skip = if let Some(link) = link {
        let Ok(i) = contract.linked_factories.binary_search_by_key(&(link.binding, link.stamp.offset),
            |(item, _)| (item.binding, item.stamp.offset)) else { return false };
        let Some(old) = &contract.linked_factories[i].1.fresh_except_escaped_to else { return false };
        if !e.extends(old) || e.publications != old.publications { return false; }
        old.calls.len()
    } else {
        for p in &e.publications {
            let end = p.cell + bytes;
            if GlobalRegion::containing(&contract.memory_regions, p.cell).is_none_or(|r| end > r.end)
                || lookup(p.writer).is_none_or(|r| r.failure.is_some() || !r.direct_globals.may_write(p.cell..end)) {
                return false;
            }
        }
        0
    };
    for step in &e.calls[skip..] {
        let Some(callee) = lookup(step.callee) else { return false };
        if callee.failure.is_some() || callee.unmodeled || callee.effects.host_observer || callee.direct_inputs_incomplete
            || lookup(step.caller).is_none_or(|r| step.block >= r.blocks
                || !r.calls.iter().any(|edge| edge.kind.is_direct() && edge.target == step.callee)) { return false; }
        let fp = &callee.transitive_globals;
        let frame_only = step.basis == Preservation::CheckedFrameUses;
        if frame_only && (!callee.only_frame_reads_unplaced()
            || contract.assumptions.frame != ir_analysis::frame::FrameContract::AbiPrivateLocals) { return false; }
        for p in &e.publications[..usize::from(step.regions)] {
            let range = p.cell..p.cell + bytes;
            if fp.may_write(range.clone()) || fp.reads.iter().any(|span|
                (matches!(span, GlobalSpan::UnboundedRegion { .. }) || !frame_only && *span == GlobalSpan::UnknownGlobal)
                    && span.may_overlap(range.clone()))
                || step.basis == Preservation::DisjointGlobals && fp.may_read(range) { return false; }
        }
    }
    true
}
