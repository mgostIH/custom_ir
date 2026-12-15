//! Row-local checks run on full and targeted reads. The latter must fetch the
//! source and footprint rows, not trust a serialized disjointness verdict.
use crate::{FunctionSummary, GlobalRegion, GlobalSpan, Header, LinkedStamp, Pc};
use ir_analysis::{codeptr::flow::Stamp, frame::FrameContract, memory::{ConfinedEscape, Freshness, Preservation, PreservationStep, Publication}};
use serde::{Deserialize, Serialize};

mod proof;
pub use proof::*;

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
pub enum WriterCoverage {
    ClosedImageObserved { initializer: Option<Pc> },
    OpaqueOrExternal,
}

/// Output of the two-pass registry closure, keyed by the exact reader.
/// A site cannot promote a shape observation by changing its reason.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RegistryCheck {
    pub block: u32,
    pub source: Pc,
    pub cell: u64,
    pub initializer: Option<Pc>,
    pub writers: Vec<crate::FieldWriter>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WriterAccounting {
    pub field: FieldKey,
    pub coverage: WriterCoverage,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub installation: Option<(Pc, crate::FreshStore)>,
}

/// Sparse facts on the originating store row. A wide store may contribute
/// several fields and each select arm may contribute a different target.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum CallbackStore {
    Installation(crate::FreshStore),
    Write { block: u32, instruction: usize, source: Option<Pc>, field: FieldKey, target: Pc,
        #[serde(default, skip_serializing_if="Option::is_none")] parameter: Option<u16>,
        #[serde(default, skip_serializing_if="crate::CodePtrConditions::is_empty")] conditions: crate::CodePtrConditions },
}

impl CallbackStore {
    pub(crate) fn write(field: FieldKey, w: &crate::FieldWriter) -> Self {
        Self::Write { block: w.block, instruction: w.instruction, source: w.source, field, target: w.target,
            parameter: w.parameter, conditions: w.conditions }
    }
}

/// Bind closed readers to the complete, finalized inventory, including
/// stores and global facts on bodies that did not contribute a target.
pub(crate) fn catalog_digest<'a>(rows: impl Iterator<Item = &'a FunctionSummary>) -> Option<[u8; 32]> {
    let mut sha = crate::session::sha256::Sha256::new();
    for row in rows {
        if row.failure.is_some() || row.unmodeled_here || row.effects_mode.is_some()
            || row.declared || row.proved_receipt || row.effects.arch_host_observer { return None; }
        serde_json::to_writer(&mut sha, &(row.entry, row.blocks, row.ops, &row.call_facts.direct,
            &row.callback_stores, &row.direct_globals, &row.transitive_globals, &row.accesses,
            &row.unlisted, &row.unknown_sites)).ok()?;
    }
    Some(sha.finish())
}

pub(super) fn validate_catalog<'a>(rows: impl Iterator<Item = &'a FunctionSummary> + Clone) -> Result<(), String> {
    let digest = catalog_digest(rows.clone()).ok_or("incomplete closed registry catalog")?;
    if rows.filter(|r| !r.registry_checks.is_empty()).any(|r| r.registry_catalog.as_deref() != Some(&digest)) {
        return Err("closed registry catalog mismatch".into());
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VptrPreservation {
    /// Call in the consumer, either to the writer or to its factory.
    pub origin_call: (u32, Pc),
    pub factory: Option<Pc>,
    pub installation: ir_analysis::codeptr::flow::Stamp,
    /// An intervening direct call when one exists. An open virtual call
    /// does not manufacture a direct edge.
    pub barrier: Option<((u32, Pc), Pc)>,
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
    /// Seal the whole ordered L1 trace, not just independently valid steps.
    /// Include the consuming transfer and its local or linked installation.
    pub(crate) fn confined_load(&self, owner: Pc) -> Option<[u8; 32]> {
        let origin = self.evidence.fresh.as_ref()?;
        origin.fresh_except_escaped_to.as_ref()?;
        let mut sha = crate::session::sha256::Sha256::new();
        serde_json::to_writer(&mut sha, &(owner, self.block, self.source, self.fresh_writer(),
            &self.evidence.linked_exports, self.evidence.slot, origin)).expect("serializable confinement facts");
        Some(sha.finish())
    }

    pub(super) fn ownership_dependencies(&self, mut add: impl FnMut(Pc)) {
        let e = &self.evidence;
        if let Some(escape) = e.fresh.as_ref().and_then(|o| o.fresh_except_escaped_to.as_ref()) {
            for p in &escape.publications { add(p.writer); }
            for s in &escape.calls { add(s.caller); add(s.callee); }
        }
        if let Some(p) = e.vptr_immutable_post_ctor {
            add(p.installation.writer);
            if let Some(factory) = p.factory { add(factory); }
            if let Some((_, across)) = p.barrier { add(across); }
            for &target in &self.targets { add(target); }
        }
        if e.receiver_scan.is_some() || e.writer_accounting.is_some() {
            for w in &e.writers { add(w.function); }
        }
        if let Some((pc,_)) = e.writer_accounting.and_then(|a| a.installation) { add(pc); }
        if matches!(e.writer_accounting.map(|a| a.coverage), Some(WriterCoverage::ClosedImageObserved { .. })) {
            for &target in &self.targets { add(target); }
        }
    }

    pub(crate) fn receiver_stores_bound<'a>(&self, lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        let Some(slot) = self.evidence.slot else { return false };
        let Some(receiver_offset) = slot.vptr else { return false };
        self.evidence.writers.iter().all(|w| {
            let (Some(row),Some(source),Some(table)) = (lookup(w.function),w.source,w.base.checked_sub(slot.offset as u64))
                else { return false };
            row.receiver_stores.binary_search(&crate::FreshStore {
                block:w.block, instruction:w.instruction, source, table, receiver_offset,
            }).is_ok()
        })
    }

    pub(super) fn validate_ownership_refs<'a>(&self, header: &Header, owner: &FunctionSummary,
        lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> Result<(), String> {
        let e = &self.evidence;
        if e.receiver_scan.is_some() && !self.receiver_stores_bound(&lookup) {
            return Err(format!("unbound receiver installation in {}",owner.entry));
        }
        if let Some(p) = e.vptr_immutable_post_ctor {
            let Some((_, abi)) = crate::query::register_model(header) else { return Err("missing receiver ABI".into()) };
            let index = e.slot.and_then(|s| crate::dispatch::slot_index(s.offset, abi.pointer_width.bits()));
            let [w] = e.writers.as_slice() else { return Err("missing immutable installation".into()) };
            let calls = |(block, source), target| owner.has_call(block, target, Some(source))
                && owner.calls.iter().any(|edge| edge.kind == crate::EdgeKind::Direct && edge.target == target && edge.source == source);
            if !calls(p.origin_call, p.factory.unwrap_or(p.installation.writer)) || Some(p.origin_call.0) == self.block
                || p.factory.is_some_and(|factory| p.installation.offset != 0 || !e.conditions.open_call_preservation
                    || lookup(factory).is_none_or(|r| r.failure.is_some()))
                || p.barrier.is_some_and(|(call, across)| !calls(call, across)
                    || call.0 == p.origin_call.0 || Some(call.0) == self.block
                    || lookup(across).is_none_or(|r| !r.method_eligible(None)))
                || lookup(p.installation.writer).is_none_or(|r| !r.immutable_constructor()
                    || w.block >= r.blocks || w.instruction >= r.ops as usize || !r.receiver_stamps.contains(&p.installation)
                    || !r.receiver_stores.contains(&crate::FreshStore { block: w.block, instruction: w.instruction,
                        source: p.installation.store, table: p.installation.table, receiver_offset: p.installation.offset }))
                || self.targets.first().and_then(|&target| lookup(target)).is_none_or(|r|
                    index.is_none_or(|slot| !r.method_slots.contains(&(p.installation.table, slot as u16)))) {
                return Err("unbound immutable vptr installation or call".into());
            }
        }
        if let Some(WriterAccounting { field: FieldKey { base: FieldBase::Object(pc), .. }, .. }) = e.writer_accounting
            && owner.entry != pc { return Err("unbound callback shape".into()); }
        if matches!(e.writer_accounting.map(|a| a.coverage), Some(WriterCoverage::ClosedImageObserved { .. }))
            && self.targets.iter().any(|&t| lookup(t).is_none_or(|r| r.failure.is_some() || r.unmodeled_here || r.declared)) {
            return Err("unbound closed registry target".into());
        }
        if let Some(a) = e.writer_accounting {
            if let Some((pc, store)) = a.installation && lookup(pc).is_none_or(|r|
                r.callback_stores.binary_search(&CallbackStore::Installation(store)).is_err()) {
                return Err("unbound callback vtable installation".into());
            }
            if e.writers.iter().any(|w| lookup(w.function).is_none_or(|r|
                r.callback_stores.binary_search(&CallbackStore::write(a.field, w)).is_err())) {
                return Err("unbound callback field writer".into());
            }
        }
        Ok(())
    }

    pub(super) fn validate_ownership(&self, header: &Header) -> Result<(), String> {
        let e = &self.evidence;
        let linked = e.linked_exports.iter().any(|s| s.vptr_immutable_post_ctor);
        if linked != (self.reason.as_deref() == Some("linked_factory_vptr_immutable_post_ctor"))
            || e.linked_exports.iter().any(|s| {
                let imports = &header.semantic_contract.conditional_imports;
                match imports.binary_search_by_key(&s.binding, |l| l.binding) {
                    Ok(i) => *s != imports[i],
                    Err(_) => s.vptr_immutable_post_ctor,
                }
            }) || linked && (self.completeness != crate::Completeness::Corroborated || self.targets.len() != 1
                || e.linked_exports.len() != 1 || !e.writers.is_empty() || e.fresh.is_some() || e.writer_accounting.is_some()
                || e.linked_table.is_some() || e.slot.is_none_or(|slot| slot.vptr != Some(0))
                || !e.conditions.linked_library || !e.conditions.open_call_preservation || e.conditions.fresh_unaliased) {
            return Err("invalid linked factory premise".into());
        }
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
            let initializer = match a.coverage {
                WriterCoverage::ClosedImageObserved { initializer } => {
                    let FieldBase::GlobalBase(cell) = a.field.base else { return Err("closed registry requires a global cell".into()) };
                    if !closed || a.field.byte_offset != 0 || self.location != Some(cell)
                        || self.origin != crate::SiteOrigin::Field || self.kind != crate::SiteKind::ComputedCall
                        || self.block.is_none() || self.source.is_none()
                        || crate::query::register_model(header).is_none_or(|(_, abi)| !cell.is_multiple_of(u64::from(abi.pointer_width.bits()/8)))
                        || initializer.is_some_and(|t| !e.conditions.initial_data_section || !self.targets.contains(&t))
                        || e.writers.iter().any(|w| w.source.is_none() || w.parameter.is_some()) {
                        return Err("invalid closed registry provenance".into());
                    }
                    initializer
                }
                WriterCoverage::OpaqueOrExternal => {
                    if closed || e.writers.is_empty() { return Err("invalid observed registry coverage".into()); }
                    None
                }
            };
            let coordinate = match a.field.base {
                FieldBase::GlobalBase(base) => Some(base).filter(|&p| a.installation.is_none() && a.field.byte_offset == 0
                    && self.location == Some(p) && self.origin == crate::SiteOrigin::Field
                    && crate::query::register_model(header).is_some_and(|(_, abi)| {
                        let bits = abi.pointer_width.bits();
                        p.is_multiple_of(u64::from(bits / 8)) && (bits == 64 || bits == 32 && p <= u64::from(u32::MAX))
                    })),
                FieldBase::Object(_) => a.installation.is_none().then_some(a.field.byte_offset as u64),
                FieldBase::Vtable(table) => a.installation.filter(|(_, store)| store.table == table
                    && store.receiver_offset == 0).map(|_| a.field.byte_offset as u64),
            };
            if self.targets.len() > 16 || e.writers.len() > 32 || e.writers_truncated || coordinate.is_none()
                || e.writers.iter().any(|w| Some(w.base) != coordinate || !self.targets.contains(&w.target) || w.stride != 0 || w.count != Some(1))
                || self.targets.iter().any(|&t| Some(t) != initializer && !e.writers.iter().any(|w| w.target == t)) {
                return Err("invalid mutable callback writer accounting".into());
            }
        }
        if let Some(p) = e.vptr_immutable_post_ctor {
            let s = p.installation;
            if !header.semantic_contract.assumptions.vptr_immutable_post_ctor || s.returned || e.fresh.is_some()
                || e.conditions.fresh_unaliased || e.writer_accounting.is_some() || !e.linked_exports.is_empty()
                || crate::query::register_model(header).is_none_or(|(_,abi)| abi.args.first().is_none_or(|r| r.0 != s.register))
                || s.open_call_preservation && !e.conditions.open_call_preservation
                || s.stack_frame && !e.conditions.stack_frame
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
                PairSource::Registers { data, table } => abi.args.windows(2).any(|a| a[0].0 == data && a[1].0 == table)
                    && e.parameter_table.is_none_or(|param| param.register == table && param.offset == pair.slot),
                PairSource::Fields { data, table } => data.checked_add(width) == Some(table),
            };
            if !valid || pair.slot < 0 || pair.slot % width != 0 || pair.slot / width >= crate::whole::MAX_DISPATCH_WORDS as i64
                || pair.conditions.open_call_preservation && !e.conditions.open_call_preservation
                || pair.conditions.stack_frame && !e.conditions.stack_frame
                || abi.args.first().is_none_or(|r| r.0 != pair.data_argument)
                || e.slot.map(|s| s.offset).or_else(|| e.parameter_table.as_ref().map(|s| s.offset)) != Some(pair.slot) {
                return Err("invalid separated pointer pair".into());
            }
        }
        Ok(())
    }
}

/// Before export table filtering, every preserved slot has exactly one
/// installation. Admission may drop stamps but may not substitute others.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConfinedReturn {
    pub origin: Freshness,
    pub stamps: Vec<Stamp>,
}

impl ConfinedReturn {
    fn valid(&self, abi: &arch_common::Abi<'_>) -> bool {
        let o = &self.origin;
        let Some(escape) = &o.fresh_except_escaped_to else { return false };
        o.depth != 0 && o.valid_for(abi)
            && self.stamps.iter().map(|s| s.offset).eq(escape.slots_preserved.iter().copied())
            && self.stamps.iter().all(|s| s.returned && s.register == o.register && s.writer.0 == s.store.0
                && s.table != 0 && s.table.is_multiple_of(u64::from(o.bits / 8))
                && (o.bits == 64 || s.table <= u64::from(u32::MAX)))
    }
}

/// Sparse L1 proof directory on the calling row, independent of the
/// consumer's reason/step. The same call can have several input scopes.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CheckedUses {
    pub step: PreservationStep,
    pub publications: Vec<Publication>,
    pub slots: Vec<i64>,
}

impl FunctionSummary {
    pub(super) fn validate_registries(&self) -> Result<(), String> {
        if !self.callback_stores.is_sorted_by(|a, b| a < b) || self.callback_stores.iter().any(|s| {
            let (block, instruction, source) = match *s {
                CallbackStore::Installation(s) => {
                    if s.table == 0 || s.receiver_offset != 0 { return true; }
                    (s.block, s.instruction, Some(s.source))
                }
                CallbackStore::Write { block, instruction, source, .. } => (block, instruction, source),
            };
            self.failure.is_some() || block >= self.blocks || instruction >= self.ops as usize
                || source.is_some_and(|pc| pc.0 != self.entry.0)
        }) { return Err("invalid callback store directory".into()); }
        if self.registry_checks.is_empty() != self.registry_catalog.is_none() {
            return Err("unbound closed registry catalog".into());
        }
        let mut verified = self.registry_checks.iter();
        for site in self.indirect_sites.iter().flatten() {
            let Some(WriterCoverage::ClosedImageObserved { initializer }) = site.evidence.writer_accounting.map(|a| a.coverage)
                else { continue };
            if verified.next().is_none_or(|check| site.block != Some(check.block) || site.source != Some(check.source)
                || site.location != Some(check.cell) || initializer != check.initializer || site.evidence.writers != check.writers) {
                return Err("missing checked registry closure".into());
            }
        }
        if verified.next().is_some() { return Err("unbound registry closure".into()); }
        Ok(())
    }

    /// The backwards exit proof stops at the last installation, so an
    /// opaque base constructor *before* that store is not a barrier.
    pub(crate) fn immutable_constructor(&self) -> bool {
        self.failure.is_none() && !self.unmodeled_here && !self.declared_here
            && !self.proved_receipt_here && self.effects_mode.is_none() && self.returns_mode.is_none()
            && !self.method_slots_truncated && !self.receiver_stamps.is_empty()
            && !self.method_slots.iter().any(|&(_, slot)| slot < 2)
    }

    pub(crate) fn method_eligible(&self, membership: Option<(u64, u16, [Pc; 2])>) -> bool {
        self.failure.is_none() && !self.unmodeled_here && !self.declared_here && !self.proved_receipt_here
            && self.effects_mode.is_none() && self.returns_mode.is_none() && !self.effects.arch_host_observer
            && self.receiver_stamps.is_empty() && !self.method_slots.iter().any(|&(_, slot)| slot < 2)
            && match membership {
                None => !self.method_slots_truncated,
                Some((table,slot,reserved)) => self.method_slots_truncated && slot >= 2
                    && self.method_slots.contains(&(table,slot)) && !reserved.contains(&self.entry),
            }
    }

    pub(crate) fn immutable_barrier(&self) -> bool {
        self.eligible_fresh_writer() && !self.declared && !self.linked_library && !self.effects.unknown_call
            && !self.effects.unresolved_indirect && !self.effects.host_observer && !self.local_unresolved
            && !self.method_slots_truncated && self.receiver_stamps.is_empty()
            && !self.method_slots.iter().any(|&(_, slot)| slot < 2)
    }

    /// Never change P1's top. Only a closed leaf with a complete accounting
    /// of its top contributors can be refined by a second, exact L1 walk.
    pub(crate) fn preservation(&self, publications: &[Publication], regions: &[GlobalRegion],
        frame: FrameContract) -> Option<Preservation> {
        if !self.eligible_fresh_writer() || self.effects.host_observer || self.direct_inputs_incomplete
            || self.effects.unknown_call || self.effects.unresolved_indirect || self.local_unresolved
            || self.effects.device_read || self.effects.device_write || self.effects.trap_resumes { return None; }
        let fp = &self.transitive_globals;
        let top = [fp.reads.contains(&GlobalSpan::UnknownGlobal), fp.writes.contains(&GlobalSpan::UnknownGlobal)];
        let refined = top != [false; 2];
        // Disjoint global footprints do not exclude an independent access
        // to an element behind a cursor. Force the exact L1 walk.
        let mut element = publications.iter().any(|p| p.buffer_offset.is_some());
        if refined {
            if self.direct_globals != *fp || self.linked_library || !self.calls.is_empty()
                || !self.call_facts.direct.is_empty() || self.indirect_sites.iter().flatten().next().is_some()
                || !self.delegated_accesses.is_empty() || !self.unknown_sites.is_empty()
                || self.unlisted.entry != [0; 2] || self.unlisted.other != [0; 2]
                || self.unlisted.frame != [0; 2] && frame != FrameContract::AbiPrivateLocals { return None; }
            let mut accounted = self.unlisted.frame.map(|count| count != 0);
            let mut spans = [0usize; 2];
            for a in &self.accesses {
                let dir = usize::from(a.write);
                if a.cell {
                    if a.stride != 0 || !publications.iter().any(|p| p.cell == a.base && a.cell_width == Some(p.bits)) {
                        return None;
                    }
                    accounted[dir] = true;
                    element = true;
                } else if !crate::globals::clipped(a, regions, |span| {
                    spans[dir] += 1;
                    if !(if a.write { &fp.writes } else { &fp.reads }).contains(&span) {
                        spans[dir] = crate::GlobalFootprint::LIMIT + 1;
                    }
                }) || spans[dir] > crate::GlobalFootprint::LIMIT { return None; }
            }
            if accounted != top { return None; }
        }
        for p in publications {
            let bytes = p.cell..p.cell.checked_add(u64::from(p.bits/8))?;
            if !refined {
                if fp.may_write(bytes.clone()) { return None; }
                element |= fp.may_read(bytes.clone());
            }
            if fp.writes.iter().any(|s| *s != GlobalSpan::UnknownGlobal && s.may_overlap(bytes.clone())) { return None; }
            for &span in &fp.reads {
                if span == GlobalSpan::UnknownGlobal || !span.may_overlap(bytes.clone()) { continue; }
                if matches!(span, GlobalSpan::UnboundedRegion { .. }) { return None; }
                element = true;
            }
        }
        Some(if element { Preservation::CheckedElementUses }
            else if refined { Preservation::CheckedFrameUses } else { Preservation::DisjointGlobals })
    }

    pub(super) fn validate_return_escape<'a>(&self, origin: &Freshness, stamps: &[Stamp], header: &Header,
        lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        match (&origin.fresh_except_escaped_to, self.confined_return.as_deref()) {
            (None, None) => true,
            (Some(current), Some(proof)) => {
                let original = &proof.origin;
                let mut installed = proof.stamps.iter();
                original.fresh_except_escaped_to.as_ref().is_some_and(|e| current.projects(e))
                    && !stamps.is_empty() && stamps.iter().all(|s| installed.any(|p| p == s))
                    && proof.stamps.iter().all(|s| lookup(s.writer).is_some_and(|row| row.failure.is_none()))
                    && original.allocator == origin.allocator && original.register == origin.register
                    && original.depth == origin.depth && original.min_bytes == origin.min_bytes
                    && original.aliases == origin.aliases && original.nullable == origin.nullable
                    && validate_escape(original, None, header, lookup)
            }
            _ => false,
        }
    }

    pub(crate) fn binds_publication(&self, p: &Publication) -> bool {
        self.accesses.iter().any(|a| a.write && a.width == p.bits && a.stride == 0 && a.source == Some(p.store)
            && a.site == Some((p.block, p.instruction as u32)) && u32::try_from(p.instruction).is_ok()
            && match p.buffer_offset {
                None => !a.cell && a.base.checked_add_signed(a.offset) == Some(p.cell),
                Some(offset) => a.cell && a.base == p.cell && a.cell_width == Some(p.bits)
                    && a.offset == i64::from(offset) && a.arithmetic == "native" && !a.guarded && a.places <= 1,
            })
    }

    pub(super) fn validate_confined_witnesses(&self, header: &Header) -> Result<(), String> {
        if !self.indirect_sites.iter().flatten().filter_map(|s| s.confined_load(self.entry))
            .eq(self.confined_loads.iter().copied()) { return Err("confined load certificate mismatch".into()); }
        if self.publication_stores.is_empty() && self.checked_uses.is_empty() && self.confined_return.is_none() { return Ok(()); }
        let Some((_, abi)) = crate::query::register_model(header) else { return Err("missing publication ABI".into()) };
        let bits = abi.pointer_width.bits();
        let bytes = u64::from(bits/8);
        let valid = |p: &Publication| ConfinedEscape::valid_scope(std::slice::from_ref(p), bits, &[])
            && GlobalRegion::containing(&header.semantic_contract.memory_regions, p.cell).is_some_and(|r| p.cell + bytes <= r.end);
        if !self.eligible_fresh_writer() || !self.publication_stores.is_sorted_by(|a,b| a < b)
            || self.confined_return.as_ref().is_some_and(|proof| !self.declared || !proof.valid(abi)
                || !header.semantic_contract.exclusive_allocator(proof.origin.allocator))
            || self.publication_stores.iter().any(|p| !valid(p) || p.writer != self.entry
                || p.block >= self.blocks || p.instruction >= self.ops as usize
                || !self.binds_publication(p))
            || !self.checked_uses.is_sorted_by(|a,b| a < b)
            || self.checked_uses.iter().any(|w| w.step.caller != self.entry
                || !self.has_call(w.step.block, w.step.callee, Some(w.step.source))
                || !ConfinedEscape::valid_scope(&w.publications, bits, std::slice::from_ref(&w.step))
                || w.publications.len() != usize::from(w.step.regions)
                || !(1..=16).contains(&w.slots.len()) || !w.slots.is_sorted_by(|a,b| a < b)
                || w.slots.iter().any(|&s| !(0..=65535).contains(&s) || s % bytes as i64 != 0)) {
            return Err(format!("invalid confinement witness in {}", self.entry));
        }
        Ok(())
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
                || lookup(p.writer).is_none_or(|r| r.publication_stores.binary_search(p).is_err()) {
                return false;
            }
        }
        0
    };
    for step in &e.calls[skip..] {
        let Some(callee) = lookup(step.callee) else { return false };
        let Some(caller) = lookup(step.caller) else { return false };
        let publications = &e.publications[..usize::from(step.regions)];
        if !caller.has_call(step.block, step.callee, Some(step.source))
            || caller.checked_uses.binary_search_by(|w| (&w.step, w.publications.as_slice(), &w.slots)
                .cmp(&(step, publications, &e.slots_preserved))).is_err() { return false; }
        let Some(required) = callee.preservation(publications, &contract.memory_regions, contract.assumptions.frame)
            else { return false };
        // A live register alias forces inspection even for disjoint globals.
        if step.basis != required && !(required == Preservation::DisjointGlobals
            && step.basis == Preservation::CheckedElementUses) { return false; }
    }
    true
}
