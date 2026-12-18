mod scan;

use super::*;
use fields::Writer;
use scan::SlotMemo;

#[derive(Clone, Copy)]
pub(super) struct Dispatch {
    pub(super) offset: i64,
    pub(super) access: ir_core::ast::Access,
    pub(super) linked_table: Option<u64>,
    pub(super) vptr: Option<i64>,
}

pub(super) struct SlotEvidence<'a> {
    pub(super) cap: usize,
    pub(super) row: &'a mut IndirectRecord,
    pub(super) initial_only: &'a mut BTreeSet<Address>,
    pub(super) abi_only: &'a mut BTreeSet<Address>,
}

pub(super) struct SlotIndex {
    stored_tables: BTreeMap<u64, Writer<'static>>,
    tables_at: BTreeMap<i64, BTreeMap<u64, Writer<'static>>>,
    arg_table_candidates: BTreeMap<u64, Writer<'static>>,
    multiple: BTreeSet<(u64, Option<i64>)>,
    receiver_scopes: receiver::Scopes,
    stored_by_receiver: receiver::TableIndex,
    memo: SlotMemo,
}

impl SlotIndex {
    pub(super) fn new(collected: &BTreeMap<Address, Collected>, leaf_vtables: Option<leaf::LeafVtables<'_>>,
        image: Option<&ir_passes::ReadOnlyImage<'_>>, entry_pc: &dyn Fn(u64) -> bool,
        premises: &dyn Fn(Address) -> CodePtrConditions,
    ) -> Self {
        // Keep a representative per table and per (table, displacement), but
        // remember when that reduction discarded another installation.
        let mut multiple = BTreeSet::new();
        let mut stored_tables: BTreeMap<u64, Writer<'_>> = BTreeMap::new();
        let mut tables_at: BTreeMap<i64, BTreeMap<u64, Writer<'_>>> = BTreeMap::new();
        let mut arg_table_candidates: BTreeMap<u64, Writer<'_>> = BTreeMap::new();
        for (&function, item) in collected {
            let marked = premises(function);
            let offsets: BTreeMap<Site, i64> = item.facts.table_store_offsets.iter().copied().collect();
            for &(site, table) in &item.facts.table_stores {
                let writer = Writer::constant(function, site, item.writer_sources.get(&site).copied(), table, marked);
                let mut retain = |prior: &Writer<'_>, offset| {
                    if (prior.owner, prior.site) != (function, site) { multiple.insert((table, offset)); }
                };
                if let Some(&k) = offsets.get(&site) {
                    retain(tables_at.entry(k).or_default().entry(table).or_insert(writer), Some(k));
                }
                retain(stored_tables.entry(table).or_insert(writer), None);
            }
            for &(_, _, base) in &item.facts.table_arguments {
                arg_table_candidates.entry(base).or_insert(Writer::constant(function, Site::Term(BlockId(0)), None, base, marked));
            }
        }
        let receiver_scopes = receiver::Scopes::recover(leaf_vtables, image, collected,
            stored_tables.keys().copied(), &|table| stored_tables.contains_key(&table), entry_pc);
        let stored_by_receiver = receiver_scopes.index(stored_tables.keys().copied());
        Self { stored_tables, tables_at, arg_table_candidates, multiple, receiver_scopes, stored_by_receiver,
            memo: SlotMemo::default() }
    }

    pub(super) fn scopes(&self) -> &receiver::Scopes { &self.receiver_scopes }
}

impl JoinContext<'_, '_, '_> {
    // Shared by computed calls and virtual tail jumps; the publication pass
    // supplies the remaining allowance, accounting for its own discovery set.
    pub(super) fn dispatch_slot(&mut self, consumer: Consumer<'_>, dispatch: Dispatch, evidence: SlotEvidence<'_>,
        fits: impl FnOnce(&BTreeSet<Address>, Address) -> bool,
    ) -> (Rc<BTreeSet<Address>>, bool, bool) {
        let Consumer { function, item, site } = consumer;
        let owner = (function, item);
        let Dispatch { offset, access, linked_table, vptr } = dispatch;
        let SlotEvidence { cap, row, initial_only, abi_only } = evidence;
        row.evidence.slot = Some(DispatchSlot { offset, vptr });
        let receiver = receiver::at(owner.1, site.block);
        // A possibly aliasing frame store is not indexed by object-relative displacement.
        let vptr = if matches!(receiver, Some((codeptr::DispatchReceiver::EntryShape, _))) { None } else { vptr };
        if let Some(base) = linked_table {
            if let Some(target) = self.linked.get(&base).and_then(|table| table.target(offset, access, site)) {
                row.evidence.linked_table = Some(base);
                row.evidence.conditions.linked_library = true;
                row.reason = Some(IndirectReason::LinkedReadonlyDispatchSlot);
                return (Rc::new(BTreeSet::from([target])), false, false);
            }
            row.reason = Some(IndirectReason::LinkedDispatchSlotUnavailable);
            return (Rc::new(BTreeSet::new()), false, false);
        }
        let width = i64::from(access.width.bits() / 8);
        // The slot's index among the table's words, when it names one.
        let index = (offset >= 0 && width > 0 && offset % width == 0).then(|| (offset / width) as u64);
        // A candidate is a word of a stored table whose code prefix reaches
        // it. Trampoline decoding spends a shared budget, so only a site whose
        // transfer fixes the context can check that prefix; a negative or
        // unaligned offset names no word. Either way the slot corroborates nothing.
        let checkable = index.filter(|_| matches!(site.transfer, Some(Transfer::Context(_))));
        let mut slot_scan_capped = false;
        let leaf = checkable.and_then(|index| self.leaf_runs.answer(owner, site, index,
            (self.premises)(owner.0), self.image.map(|_| self.slots.scopes()), &mut row.evidence.scan_incomplete));
        let (mut budget_empty, mut fat_outside, mut abi) = (false, false, false);
        let mut scoped = false;
        let mut placements = Placements::default();
        // Even a validated leaf only corroborates its own structural run.
        // Never skip the ordinary scan: catalog layouts accept prefixes
        // (e.g. null slots and metadata) that strict leaf recovery does not.
        let mut targets = if let (Some(image), Some(index)) = (self.image, checkable) {
            let scope = receiver.and_then(|(receiver, conditions)| {
                // A competing membership (including one reached through a
                // receiver relay) can be outside the owner's RTTI family.
                if receiver == codeptr::DispatchReceiver::Entry
                    && (leaf.as_ref().is_some_and(|answer| answer.unchecked_membership)
                        || conditions.open_call_preservation
                            && owner.1.facts.register_only_receivers.binary_search(&site.block).is_err())
                { return None; }
                let scope = self.slots.scopes().scope(owner.0, owner.1, receiver)?;
                (matches!(scope, receiver::Scope::Store(_))
                    || access.width == ir_core::ast::Width::B64
                        && access.endian == ir_core::ast::Endian::Little && site.extension.is_none())
                    .then_some((scope, conditions))
            });
            let mut answer = self.slots.query(self.decoder, site, Dispatch { offset, access, vptr, linked_table }, scope.map(|(scope, _)| scope), index, image);
            if let Some((scope, conditions)) = scope {
                scoped = !answer.targets.is_empty();
                if scoped {
                    join_conditions(&mut row.evidence.conditions, conditions.into());
                } else if !(answer.budget_capped || leaf.is_some() && matches!(scope, receiver::Scope::Store(_))) {
                    answer = self.slots.query(self.decoder, site, Dispatch { offset, access, vptr, linked_table }, None, index, image);
                }
            }
            placements = answer.placements;
            row.evidence.scan_incomplete |= answer.budget_capped;
            join_conditions(&mut row.evidence.conditions, answer.conditions);
            abi = row.evidence.conditions.abi();
            budget_empty = answer.budget_capped && answer.targets.is_empty();
            slot_scan_capped = answer.budget_capped;
            fat_outside = answer.used_fat_outside_vptr;
            answer.targets
        } else {
            Rc::new(BTreeSet::new())
        };
        let generic_reason = if slot_scan_capped && scoped {
            IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan
        } else if slot_scan_capped {
            IndirectReason::JoinBudgetCapped
        } else if scoped {
            IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan
        } else {
            match (checkable, vptr, targets.is_empty(), fat_outside) {
                (None, ..) => IndirectReason::SlotExtentNotCheckable,
                (Some(_), Some(_), true, _) => IndirectReason::NoTableStoredAtTheVptrOffsetReachesTheSlot,
                (Some(_), Some(_), false, false) => IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset,
                (Some(_), Some(_), false, true) | (Some(_), None, false, _) => IndirectReason::SlotOfStoredReadonlyTables,
                (Some(_), None, true, _) => IndirectReason::NoStoredTableHoldsATargetAtTheSlot,
            }
        };
        if !targets.is_empty() && (leaf.is_some() || row.reason.is_none()) { row.reason = Some(generic_reason); }
        row.evidence.receiver_scan = (scoped && !slot_scan_capped).then_some(crate::ReceiverScan::Scoped);
        if let Some(CallbackAnswer { targets: merged, initial, abi_targets }) = self.callbacks(owner.1, site, cap, Some(&targets), row, Some(&mut placements)) {
            if merged != targets { row.evidence.receiver_scan = None; }
            abi_only.extend(abi_targets);
            initial_only.extend(initial);
            targets = merged;
            budget_empty = false;
        }
        // A capped catalog scan cannot exclude targets, but it does not
        // invalidate a leaf already corroborated without an open-call premise.
        let omitted_leaf = leaf.as_ref().is_some_and(|answer| !targets.contains(&answer.target));
        if let Some(leaf::Answer { target, writers, writerless, conditions, receiver, .. }) = leaf
            && (!budget_empty || receiver != leaf::Receiver::Conditional)
            && {
                let fits = fits(&targets, target);
                row.evidence.target_set_incomplete |= !fits;
                fits
            }
            && let Some(merged) = union_targets(&targets, BTreeSet::from([target]), |work| self.callback_index.charge(work))
        {
            let competing = targets.iter().any(|&candidate| candidate != target);
            row.evidence.receiver_scan = (receiver == leaf::Receiver::Installed && !slot_scan_capped && !competing)
                .then_some(crate::ReceiverScan::StructuralLeaf);
            row.reason = Some(match receiver {
                leaf::Receiver::Conditional if slot_scan_capped => generic_reason,
                leaf::Receiver::Conditional => IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged,
                leaf::Receiver::Installed if row.evidence.receiver_scan.is_some() => IndirectReason::ReceiverCorroboratedLeafVtable,
                leaf::Receiver::Installed | leaf::Receiver::External => IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding,
            });
            placements.writerless |= writerless;
            for (writer, relay) in writers {
                if let Some(relay) = relay { self.leaf_relays.entry(owner.0).or_default().push((site.block, relay)); }
                placements.coalesced |= writer.base.checked_sub_signed(offset)
                    .is_some_and(|table| self.slots.multiple.contains(&(table, vptr)));
                placements.merge(writer);
                join_conditions(&mut row.evidence.conditions, writer.conditions);
            }
            join_conditions(&mut row.evidence.conditions, conditions);
            if receiver == leaf::Receiver::Conditional {
                if !targets.contains(&target) { abi_only.insert(target); }
            } else {
                abi = row.evidence.conditions.abi();
            }
            targets = merged;
            budget_empty = false;
        } else if scoped && !slot_scan_capped && omitted_leaf {
            // The retained catalog candidates do not exclude an omitted leaf.
            row.evidence.receiver_scan = None;
            if row.reason == Some(generic_reason) {
                row.reason = Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan);
            }
        }
        self.callback_index.take_limits(&mut row.evidence);
        placements.publish(&mut row.evidence, cap);
        row.reason.get_or_insert(generic_reason);
        if row.evidence.scan_incomplete || row.evidence.target_set_incomplete || row.evidence.receiver_scan.is_none() {
            row.clear_receiver_scan();
        }
        (targets, budget_empty, abi)
    }
}
