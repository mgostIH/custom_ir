//! Receiver scopes for image-local C++ dispatch. Observed method membership
//! only anchors an entry receiver; a complete-object RTTI hierarchy decides
//! whether another table is demonstrably outside that scope.
//!
//! A field-loaded receiver does not inherit the enclosing object's family.
//! Only a proved reaching table store (or the separate linked out-write
//! proof) identifies its table. Likewise, a metadata-headed Rust table has
//! no method-count field; a recognizable prefix is corroboration, not a
//! trait identity or a bound on the object behind a dynamic table pointer.
use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::{
    codeptr::{Conditions, DispatchReceiver}, effects::{Effects, Place, RegionBase}, frame::Frame, stride::AddressArithmetic,
};
use ir_core::{ast::{BlockId, RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;

use super::{Collected, MAX_DISPATCH_WORDS, leaf::LeafVtables};
use super::super::rtti::{integer, locator};

const MAX_FAMILY_BASES: usize = crate::whole::rtti::MAX_HIERARCHY as usize;
const MAX_MEMBERSHIP_READS: usize = 1 << 20;
const MAX_CALL_WRITES: usize = 64;

/// Exact writes through call arguments within the caller's incoming ABI home
/// cannot overwrite the vptr of its incoming object. All other write roots
/// stay open here, even if they look like a nearby field or a global.
pub(in crate::whole) fn call_preserves_entry_vptr(
    callee: &Effects, modeled: bool, arguments: &[(RegId, Place)], frame: &Frame, abi: &arch_common::Abi<'_>,
) -> bool {
    modeled && !callee.unknown_call && !callee.unknown_memory_write && !callee.unresolved_indirect
        && !callee.guarded && !callee.may_retire && !callee.trap_resumes && !callee.device_read && !callee.device_write
        && !callee.barrier && callee.memory_writes.len() <= MAX_CALL_WRITES
        && callee.memory_writes.iter().all(|write| {
            let RegionBase::Register(reg) = write.base else { return false };
            if write.address_width != abi.pointer_width || write.arithmetic != AddressArithmetic::Native
                || write.stride.is_some()
            {
                return false;
            }
            let Ok(i) = arguments.binary_search_by_key(&reg, |&(reg, _)| reg) else { return false };
            let place = arguments[i].1;
            place.base == RegionBase::Stack && place.width == abi.pointer_width
                && place.arithmetic == AddressArithmetic::Native && place.stride.is_none()
                && place.offset.checked_add(write.offset).is_some_and(|offset| {
                    frame.entry_receiver_disjoint_home(abi, offset, write.width)
                })
        })
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Scope {
    Store(u64),
    Family(u64),
}

pub(super) fn at(item: &Collected, block: BlockId) -> Option<(DispatchReceiver, Conditions)> {
    let index = item.facts.dispatch_receivers.binary_search_by_key(&block, |&(at, ..)| at).ok()?;
    let (_, receiver, conditions) = item.facts.dispatch_receivers[index];
    Some((receiver, conditions))
}

/// Freeze canonical receiver flow separately from the downstream join. A
/// candidate lacking store provenance or a rereadable word stays positive
/// evidence but cannot exclude a later trace observation.
pub(in crate::whole) fn record_scopes(catalog: &mut [crate::whole::JoinedEntry], indices: &BTreeMap<Address,usize>,
    collected: &BTreeMap<Address,Collected>, joined: &mut super::Joined, abi: &arch_common::Abi<'_>, image: &ReadOnlyImage<'_>) {
    use ir_core::provenance::Site;
    let (bits,big) = crate::dispatch::word_format(abi);
    let step = u64::from(bits/8);
    let mut needed = BTreeSet::new();
    for (&owner,sites) in &joined.records {
        for site in sites.iter().filter(|s| s.evidence.receiver_scan.is_some()) {
            if let Some((DispatchReceiver::Store(store),_)) = site.block.and_then(|b| at(collected.get(&owner)?,BlockId(b))) {
                needed.insert((owner,store));
            }
            needed.extend(site.evidence.writers.iter().map(|w| (Address::from(w.function),Site::Inst(BlockId(w.block),w.instruction))));
        }
    }
    for (owner,store) in needed {
        let (Some(item),Some(&i)) = (collected.get(&owner),indices.get(&owner)) else { continue };
        let row = &mut catalog[i].analysis;
        if row.failure().is_some() { continue; }
        let facts = &item.facts;
        let Site::Inst(block,instruction) = store else { continue };
        let Some(&source) = item.writer_sources.get(&store) else { continue };
        let Ok(k) = facts.table_stores.binary_search_by_key(&store, |s| s.0) else { continue };
        let Ok(j) = facts.table_store_offsets.binary_search_by_key(&store, |s| s.0) else { continue };
        let table = facts.table_stores[k].1;
        let receiver_offset = facts.table_store_offsets[j].1;
        if block.0 < row.blocks && instruction < row.ops as usize && source.0 == row.entry.0
            && table != 0 && table.is_multiple_of(step) && receiver_offset % step as i64 == 0 {
            row.joined_mut().receiver_stores.push(crate::FreshStore { block:block.0,instruction,source,table,receiver_offset });
        }
    }
    let access = ir_core::ast::Access { width:abi.pointer_displacement.word_width(abi.pointer_width),
        endian:if big { ir_core::ast::Endian::Big } else { ir_core::ast::Endian::Little }, align:1 };
    for (&owner,sites) in &mut joined.records {
        for site in sites.iter_mut().filter(|s| s.evidence.receiver_scan.is_some()) {
            let i = indices[&owner];
            let scope = (|| {
                let row = &catalog[i].analysis;
                let block = site.block?;
                let item = collected.get(&owner)?;
                let source = *item.sources.get(&BlockId(block))?;
                let transfers = match site.kind {
                    crate::SiteKind::ComputedCall => &item.facts.sites,
                    crate::SiteKind::IndirectJump => &item.facts.tail_sites,
                    crate::SiteKind::TrampolineCall => return None,
                };
                let k = transfers.binary_search_by_key(&BlockId(block),|s| s.block).ok()?;
                let Some(ir_analysis::codeptr::Origin::Slot { offset,vptr,access:load,linked_table:None }) =
                    transfers[k].origin.as_ref() else { return None };
                if load.width != access.width || load.endian != access.endian { return None; }
                let slot = crate::DispatchSlot { offset:*offset,vptr:*vptr };
                let installation = match at(item,BlockId(block))?.0 {
                    DispatchReceiver::EntryShape => return None,
                    DispatchReceiver::Entry => None,
                    DispatchReceiver::Store(Site::Inst(b,k)) => {
                        let j = row.joined().receiver_stores.binary_search_by_key(&(b.0,k),|s| (s.block,s.instruction)).ok()?;
                        Some(row.joined().receiver_stores[j])
                    }
                    DispatchReceiver::Store(_) => return None,
                };
                if !site.receiver_stores_bound(|pc| Some(&catalog[*indices.get(&pc.into())?].analysis)) { return None; }
                let words = site.evidence.writers.iter().map(|w| {
                    let raw = image.read(w.base,access)?.low_u64();
                    Some((w.base, abi.code_pointer.decode(raw)?.into()))
                }).collect::<Option<Vec<_>>>()?;
                let proof = crate::ReceiverScope { block,source,kind:site.kind,scan:site.evidence.receiver_scan?,
                    slot,installation,words };
                proof.matches(row,site,bits).then_some(proof)
            })();
            if let Some(scope) = scope { catalog[i].analysis.joined_mut().receiver_scopes.push(scope); }
            else { site.clear_receiver_scan(); }
        }
    }
}

const MAX_SECONDARY_WITNESSES: usize = 8;
const MAX_SECONDARY_PAIR_ATTEMPTS: usize = 4096;
const MAX_SECONDARY_WALK_STEPS: usize = 65_536;

/// Verify that two vptr installations (primary at offset 0 and secondary at
/// `disp > 0`) on the same incoming `this` receiver coexist on a unique
/// predecessor chain with no intervening call, clobber, unresolved tail,
/// potentially aliasing store, or overwrite of either vptr slot. Returns any
/// `stack_frame` or address conditions incurred when skipping disjoint local
/// stores, charging every examined block, store, and CFG edge to `steps`.
fn chain_between(
    body: &ir_analysis::codeptr::flow::Body,
    first: (u32, usize),
    second: (u32, usize),
    this: RegId,
    disp: i64,
    width: Width,
    steps: &mut usize,
) -> Option<crate::CodePtrConditions> {
    let charge = |steps: &mut usize, n: usize| -> bool {
        let Some(next) = steps.checked_sub(n) else { return false };
        *steps = next;
        true
    };
    use ir_analysis::codeptr::flow::Base;
    use ir_analysis::memory::Span;
    let prim = Span::scalar(0, width.bits());
    let sec = Span::scalar(disp, width.bits());
    let mut cond = crate::CodePtrConditions::default();
    let mut check_store = |s: &ir_analysis::codeptr::flow::Store| {
        if let Some(addr) = s.address {
            super::join_conditions(&mut cond, addr.conditions.into());
        }
        if body.disjoint_local(s, Base::Entry(this)) {
            cond.stack_frame |= s.local.is_some();
            return true;
        }
        let Some(addr) = s.address else { return false };
        // Conservatively reject any non-`disjoint_local` write through another
        // parameter, loaded pointer, call result, or global that could alias `this`.
        if addr.base != Base::Entry(this) { return false; }
        let span = Span::scalar(addr.offset, s.access.width.bits()).extend(0, addr.index.stride, addr.index.last);
        !(span.overlaps(prim, width) || span.overlaps(sec, width))
    };
    let (fb, fi) = first;
    let (sb, si) = second;
    let post_block_clean = |start: u32, steps: &mut usize, cond_check: &mut dyn FnMut(&ir_analysis::codeptr::flow::Store) -> bool| -> bool {
        if body.blocks.len() > 64 { return false; }
        let mut queue = vec![start];
        let mut visited = BTreeSet::from([start]);
        while let Some(cur) = queue.pop() {
            if !charge(steps, 1 + body.blocks.len()) { return false; }
            let Some(cb) = body.blocks.get(cur as usize) else { return false };
            if cb.clobber.is_some() || cb.callee.is_some() || cb.indirect_call || cb.unresolved_tail { return false; }
            if cur != start
                && (!charge(steps, cb.stores.len()) || !cb.stores.iter().all(&mut *cond_check))
            {
                return false;
            }
            for (next, nb) in body.blocks.iter().enumerate() {
                let next_id = next as u32;
                if nb.predecessors.contains(&BlockId(cur)) && visited.insert(next_id) {
                    queue.push(next_id);
                }
            }
        }
        true
    };
    if fb == sb {
        if fi == si { return None; }
        let b = body.blocks.get(fb as usize)?;
        if !charge(steps, 1 + b.stores.len()) || b.clobber.is_some() { return None; }
        let lo = fi.min(si);
        let hi = fi.max(si);
        for s in &b.stores {
            if s.index > lo && s.index != hi && !check_store(s) { return None; }
        }
        if !post_block_clean(fb, steps, &mut check_store) { return None; }
        return Some(cond);
    }
    let mut at = sb;
    let mut seen = BTreeSet::new();
    for _ in 0..64 {
        if !seen.insert(at) { return None; }
        let b = body.blocks.get(at as usize)?;
        if !charge(steps, 1 + b.stores.len()) || b.clobber.is_some() { return None; }
        for s in &b.stores {
            if at == sb && s.index == si { continue; }
            if at == fb && s.index <= fi { continue; }
            if !check_store(s) { return None; }
        }
        if at == fb {
            if !post_block_clean(sb, steps, &mut check_store) { return None; }
            return Some(cond);
        }
        let &[prev] = b.predecessors.as_slice() else { return None };
        let pb = body.blocks.get(prev.0 as usize)?;
        if pb.callee.is_some() || pb.indirect_call || pb.unresolved_tail { return None; }
        at = prev.0;
    }
    None
}

fn coexisting_install_epoch(
    body: &ir_analysis::codeptr::flow::Body,
    first: (u32, usize),
    second: (u32, usize),
    this: RegId,
    disp: i64,
    width: Width,
    steps: &mut usize,
) -> Option<crate::CodePtrConditions> {
    chain_between(body, first, second, this, disp, width, steps)
        .or_else(|| (first.0 != second.0).then(|| chain_between(body, second, first, this, disp, width, steps)).flatten())
}

/// Additive, strictly non-excluding secondary RTTI corroboration. Runs outside
/// `join/slots/scan.rs` and never modifies `family_bases`, `Scope::Family`,
/// `ReceiverScan::Scoped`, completeness, or `trace-audit` exclusions.
pub(in crate::whole) fn corroborate_secondary_rtti(
    catalog: &mut [crate::whole::JoinedEntry],
    indices: &BTreeMap<Address, usize>,
    collected: &BTreeMap<Address, Collected>,
    joined: &mut super::Joined,
    abi: &arch_common::Abi<'_>,
    image: &ReadOnlyImage<'_>,
) {
    use ir_core::provenance::Site;
    let Some(&this) = abi.args.first() else { return };
    let (bits, big) = crate::dispatch::word_format(abi);
    if big || bits != 64 { return; }
    let step = u64::from(bits / 8);
    // (displacement -> sorted Vec<(secondary_table, Pair)>)
    #[derive(Clone, Copy)]
    struct Pair {
        primary_table: u64,
        secondary_table: u64,
        primary_store: (crate::Pc, u32, usize),
        secondary_store: (crate::Pc, u32, usize),
        constructor: crate::Pc,
        displacement: i64,
        type_descriptor: u64,
        conditions: crate::CodePtrConditions,
    }
    let mut meta_cache = BTreeMap::<u64, Option<crate::whole::rtti::SecondaryMeta>>::new();
    let mut by_disp = BTreeMap::<i64, Vec<Pair>>::new();
    let mut pair_attempts = MAX_SECONDARY_PAIR_ATTEMPTS;
    let mut walk_steps = MAX_SECONDARY_WALK_STEPS;
    'ctors: for (&ctor, item) in collected {
        if item.facts.receiver_table_stores.is_empty() || item.facts.secondary_receiver_stores.is_empty() {
            continue;
        }
        let Some(&idx) = indices.get(&ctor) else { continue };
        let entry = &catalog[idx];
        if entry.analysis.failure().is_some()
            || entry.analysis.local().unmodeled_here
            || entry.analysis.machine().declared
            || entry.analysis.joined().declared_here
            || entry.analysis.local().proved_receipt
            || entry.analysis.joined().proved_receipt_here
            || entry.analysis.authority().is_unbound()
        {
            continue;
        }
        let Some(body) = entry.flow.as_ref() else { continue };
        for &(p_site, p_cond) in &item.facts.receiver_table_stores {
            let Site::Inst(pb, pi) = p_site else { continue };
            let Some(&p_src) = item.writer_sources.get(&p_site) else { continue };
            let Ok(pk) = item.facts.table_stores.binary_search_by_key(&p_site, |s| s.0) else { continue };
            let p_table = item.facts.table_stores[pk].1;
            if p_src.0 != ctor.context.0 || p_table == 0 || !p_table.is_multiple_of(step) { continue; }
            let p_ok = meta_cache.entry(p_table).or_insert_with(|| crate::whole::rtti::secondary_metadata(image, p_table));
            let Some(p_meta) = p_ok.as_ref() else { continue };
            if p_meta.offset != 0 { continue; }
            let (p_image_base, p_class, p_hier, p_bases_len) = (p_meta.image_base, p_meta.class, p_meta.hierarchy, p_meta.bases.len());
            for sec in &item.facts.secondary_receiver_stores {
                let Some(next_attempts) = pair_attempts.checked_sub(1) else { break 'ctors };
                pair_attempts = next_attempts;
                if walk_steps == 0 { break 'ctors; }
                let Site::Inst(sb, si) = sec.site else { continue };
                let Some(&s_src) = item.writer_sources.get(&sec.site) else { continue };
                let Ok(sk) = item.facts.table_stores.binary_search_by_key(&sec.site, |s| s.0) else { continue };
                let s_table = item.facts.table_stores[sk].1;
                let disp = sec.displacement;
                if disp <= 0 || disp % step as i64 != 0 || s_src.0 != ctor.context.0
                    || s_table == 0 || s_table == p_table || !s_table.is_multiple_of(step)
                {
                    continue;
                }
                let s_ok = meta_cache.entry(s_table).or_insert_with(|| crate::whole::rtti::secondary_metadata(image, s_table));
                let Some(s_meta) = s_ok.as_ref() else { continue };
                if s_meta.image_base != p_image_base
                    || s_meta.offset == 0 || u64::from(s_meta.offset) != disp as u64
                    || s_meta.class != p_class || s_meta.hierarchy != p_hier
                    || s_meta.bases.len() != p_bases_len
                    || !s_meta.base_pmds.iter().skip(1).any(|&(member, pmd)| {
                        member != p_class && pmd.pdisp == -1 && i64::from(pmd.mdisp) == disp
                    })
                {
                    continue;
                }
                // Re-verify exact base-set equality after borrowing both metadata entries.
                if meta_cache[&p_table].as_ref().zip(meta_cache[&s_table].as_ref())
                    .is_none_or(|(p, s)| p.bases != s.bases)
                {
                    continue;
                }
                let Some(epoch_cond) = coexisting_install_epoch(body, (pb.0, pi), (sb.0, si), this, disp, abi.pointer_width, &mut walk_steps) else {
                    continue;
                };
                let mut conditions = crate::CodePtrConditions::from(p_cond);
                super::join_conditions(&mut conditions, sec.conditions.into());
                super::join_conditions(&mut conditions, body.frame_conditions.into());
                super::join_conditions(&mut conditions, epoch_cond);
                by_disp.entry(disp).or_default().push(Pair {
                    primary_table: p_table,
                    secondary_table: s_table,
                    primary_store: (p_src, pb.0, pi),
                    secondary_store: (s_src, sb.0, si),
                    constructor: ctor.into(),
                    displacement: disp,
                    type_descriptor: p_class,
                    conditions,
                });
            }
        }
    }
    if by_disp.is_empty() { return; }
    for list in by_disp.values_mut() {
        list.sort_unstable_by_key(|p| (p.secondary_table, p.primary_table, p.constructor, p.primary_store, p.secondary_store));
        list.dedup_by_key(|p| (p.secondary_table, p.primary_table, p.constructor, p.primary_store, p.secondary_store));
    }
    const MAX_SECONDARY_MATCH_COMPARISONS: usize = 65_536;
    let mut match_budget = MAX_SECONDARY_MATCH_COMPARISONS;
    let mut exhausted = false;
    let mut ctor_stores: BTreeMap<usize, BTreeMap<(u32, usize), crate::FreshStore>> = BTreeMap::new();
    let access = ir_core::ast::Access {
        width: abi.pointer_displacement.word_width(abi.pointer_width),
        endian: ir_core::ast::Endian::Little,
        align: 1,
    };
    'match_sites: for (&owner, sites) in &mut joined.records {
        let mut total_edges: usize = sites.iter().map(|s| s.targets.len()).sum();
        let mut total_writers: usize = sites.iter().map(|s| s.evidence.writers.len()).sum();
        for site in sites.iter_mut() {
            // Strictly non-excluding: never touch Exhaustive, Open, Scoped,
            // Linked, WriterAccounting, InstalledLoad, or Fresh sites, and
            // never change completeness or reason.
            if site.origin != crate::SiteOrigin::TableRun
                || site.completeness != crate::Completeness::Corroborated
                || site.evidence.receiver_scan.is_some()
                || site.evidence.installed.is_some()
                || site.evidence.fresh.is_some()
                || site.evidence.linked_table.is_some()
                || !site.evidence.linked_exports.is_empty()
                || site.evidence.writer_accounting.is_some()
                || site.evidence.derivation != Some(crate::TargetDerivation::All)
                || !site.evidence.full_writer_inventory()
                || matches!(
                    site.block.and_then(|b| at(collected.get(&owner)?, BlockId(b))),
                    Some((DispatchReceiver::Store(_), _))
                )
            {
                continue;
            }
            let Some(block) = site.block else { continue };
            let Some(item) = collected.get(&owner) else { continue };
            let consumer = match site.kind {
                crate::SiteKind::ComputedCall => item.facts.sites.iter().find(|s| s.block == BlockId(block)),
                crate::SiteKind::IndirectJump => item.facts.tail_sites.iter().find(|s| s.block == BlockId(block)).or_else(|| {
                    let mut matching = item.discovery.jumps.iter().filter(|j| j.block == Some(BlockId(block)) && j.source == site.source);
                    let residual = matching.next()?.residual?;
                    if matching.next().is_some() { return None; }
                    item.facts.tail_sites.iter().find(|s| s.block == residual)
                }),
                crate::SiteKind::TrampolineCall => None,
            };
            let Some(consumer) = consumer else { continue };
            if consumer.extension.is_some()
                || consumer.transfer != Some(ir_analysis::codeptr::Transfer::Context(owner.context))
            {
                continue;
            }
            let Some(slot) = site.evidence.slot else { continue };
            let Some(disp) = slot.vptr else { continue };
            let Some(ir_analysis::codeptr::Origin::Slot { offset, vptr: Some(v), access: load, linked_table: None }) =
                consumer.origin.as_ref() else { continue };
            if *offset != slot.offset || *v != disp || load.width != access.width || load.endian != access.endian {
                continue;
            }
            let Some(slot_index) = crate::dispatch::slot_index(slot.offset, bits) else { continue };
            let Some(pairs) = by_disp.get(&disp) else { continue };
            for pair in pairs {
                let Some(next_budget) = match_budget.checked_sub(1) else {
                    exhausted = true;
                    break;
                };
                match_budget = next_budget;
                if site.evidence.secondary_rtti.len() >= MAX_SECONDARY_WITNESSES { break; }
                let Some(run) = joined.prefixes.get(&pair.secondary_table) else { continue };
                let Some(&target) = run.words.get(slot_index) else { continue };
                if target.context != owner.context || !indices.contains_key(&target) { continue; }
                let Some(slot_addr) = pair.secondary_table.checked_add_signed(slot.offset) else { continue };
                // Re-decode the slot word directly under the consumer's ABI/access semantics (including alignment).
                if image.read(slot_addr, *load)
                    .and_then(|w| abi.code_pointer.decode(w.low_u64()))
                    != Some(target)
                {
                    continue;
                }
                let ctor_idx = indices[&Address::from(pair.constructor)];
                let p_store = crate::FreshStore {
                    block: pair.primary_store.1,
                    instruction: pair.primary_store.2,
                    source: pair.primary_store.0,
                    table: pair.primary_table,
                    receiver_offset: 0,
                };
                let s_store = crate::FreshStore {
                    block: pair.secondary_store.1,
                    instruction: pair.secondary_store.2,
                    source: pair.secondary_store.0,
                    table: pair.secondary_table,
                    receiver_offset: pair.displacement,
                };
                let store_map = ctor_stores.entry(ctor_idx).or_insert_with(|| {
                    catalog[ctor_idx].analysis.joined().receiver_stores.iter().copied()
                        .map(|s| ((s.block, s.instruction), s))
                        .collect()
                });
                let p_key = (p_store.block, p_store.instruction);
                let s_key = (s_store.block, s_store.instruction);
                if store_map.get(&p_key).is_some_and(|existing| *existing != p_store)
                    || store_map.get(&s_key).is_some_and(|existing| *existing != s_store)
                {
                    continue;
                }
                let target_pc = crate::Pc::from(target);
                let mut added = false;
                if !site.targets.contains(&target_pc) {
                    if site.targets.len() >= 16 || total_edges >= super::MAX_FUNCTION_EDGES
                        || site.evidence.writers.len() >= super::MAX_WRITERS_PER_SITE
                        || total_writers >= super::MAX_WRITERS_PER_FUNCTION
                    {
                        continue;
                    }
                    let Some(source) = site.source else { continue };
                    if site.evidence.writers.iter().any(|w| w.base == slot_addr && w.target == target_pc) {
                        continue;
                    }
                    let base_kind = if pair.conditions.abi() || site.evidence.conditions.abi() {
                        crate::EdgeKind::IndirectAbi
                    } else {
                        crate::EdgeKind::IndirectTableRun
                    };
                    let kind = super::joined_edge_kind(base_kind, site.evidence.conditions.initial_data_section, false);
                    let before_abi = site.evidence.conditions.abi();
                    site.targets.push(target_pc);
                    site.targets.sort_unstable();
                    site.evidence.writers.push(crate::FieldWriter {
                        function: pair.constructor,
                        source: Some(pair.secondary_store.0),
                        block: pair.secondary_store.1,
                        instruction: pair.secondary_store.2,
                        target: target_pc,
                        base: slot_addr,
                        stride: 0,
                        count: Some(1),
                        parameter: None,
                        conditions: pair.conditions,
                    });
                    joined.edges.entry(owner).or_default().push(crate::CallEdge {
                        target: target_pc, kind, source, reads: None, location: Some(slot_addr), args: Vec::new(),
                    });
                    joined.targets.insert(target);
                    joined.profile.edges += 1;
                    joined.profile.writer_witnesses += 1;
                    total_edges += 1;
                    total_writers += 1;
                    added = true;
                    if !before_abi && pair.conditions.abi() {
                        for w in &mut site.evidence.writers {
                            super::join_conditions(&mut w.conditions, pair.conditions);
                        }
                        if let Some(edges) = joined.edges.get_mut(&owner) {
                            for e in edges.iter_mut().filter(|e| e.source == source && e.kind == crate::EdgeKind::IndirectTableRun && site.targets.contains(&e.target)) {
                                e.kind = crate::EdgeKind::IndirectAbi;
                            }
                        }
                    }
                }
                let witness = crate::SecondaryRttiWitness {
                    primary_table: pair.primary_table,
                    secondary_table: pair.secondary_table,
                    primary_store: pair.primary_store,
                    secondary_store: pair.secondary_store,
                    constructor: pair.constructor,
                    displacement: pair.displacement,
                    type_descriptor: pair.type_descriptor,
                    target: target_pc,
                    conditions: pair.conditions,
                };
                if !site.evidence.secondary_rtti.contains(&witness) {
                    if added {
                        super::join_conditions(&mut site.evidence.conditions, pair.conditions);
                    }
                    store_map.insert(p_key, p_store);
                    store_map.insert(s_key, s_store);
                    let ctor_joined = catalog[ctor_idx].analysis.joined_mut();
                    if let Err(pos) = ctor_joined.secondary_tables.binary_search_by_key(&pair.secondary_table, |t| t.base) {
                        let targets = run.words.iter().take(crate::dispatch::MAX_WORDS)
                            .copied().map(crate::Pc::from).collect();
                        ctor_joined.secondary_tables.insert(pos, crate::DispatchTable {
                            base: pair.secondary_table, bits, big_endian: false, targets,
                        });
                    }
                    site.evidence.secondary_rtti.push(witness);
                }
            }
            site.evidence.secondary_rtti.sort();
            if exhausted { break 'match_sites; }
        }
    }
    for (ctor_idx, store_map) in ctor_stores {
        catalog[ctor_idx].analysis.joined_mut().receiver_stores = store_map.into_values().collect();
    }
}

#[derive(Default)]
pub(super) struct Scopes {
    tables: BTreeMap<u64, Hierarchy>,
    families: Vec<BTreeSet<u64>>,
    entry: BTreeMap<Address, u64>,
    members: Option<BTreeMap<Address, Vec<u64>>>,
}

struct Hierarchy {
    primary: bool,
    bases: BTreeSet<u64>,
}

fn hierarchy(image: &ReadOnlyImage<'_>, table: u64) -> Option<Hierarchy> {
    let locator = locator(image, table)?;
    if locator.constructor_offset != 0 { return None; }
    let mut bases = BTreeSet::new();
    crate::whole::rtti::visit_bases(image, &locator, 16, |base| { bases.insert(base); })?;
    Some(Hierarchy { primary: locator.primary, bases })
}

#[derive(Default)]
pub(super) struct TableIndex {
    by_base: BTreeMap<u64, Vec<u64>>,
    unknown: Vec<u64>,
}

impl TableIndex {
    pub(super) fn candidates(
        &self, common: &BTreeSet<u64>, spent: &mut usize, limit: usize, out: &mut BTreeSet<u64>,
    ) -> Option<()> {
        for &table in self.unknown.iter().chain(common.iter().flat_map(|base| {
            self.by_base.get(base).into_iter().flatten()
        })) {
            if *spent >= limit { return None; }
            *spent += 1;
            out.insert(table);
        }
        Some(())
    }
}

fn charge(budget: &mut usize, work: usize) -> Option<()> {
    *budget = budget.checked_sub(work)?;
    Some(())
}

fn visit_owners(
    by_pc: &BTreeMap<u64, Vec<Address>>, pc: u64, budget: &mut usize, mut visit: impl FnMut(Address),
) -> Option<()> {
    for &owner in by_pc.get(&pc).into_iter().flatten() {
        charge(budget, 1)?;
        visit(owner);
    }
    Some(())
}

impl Scopes {
    pub(super) fn recover(
        loader: Option<LeafVtables<'_>>, image: Option<&ReadOnlyImage<'_>>,
        collected: &BTreeMap<Address, Collected>, tables: impl Iterator<Item = u64> + Clone,
        is_start: &dyn Fn(u64) -> bool, entry_pc: &dyn Fn(u64) -> bool,
    ) -> Self {
        let (Some(loader), Some(image)) = (loader, image) else { return Self::default() };
        let mut out = Self {
            tables: tables.clone().filter_map(|base| Some((base, hierarchy(image, base)?))).collect(),
            ..Self::default()
        };
        let dispatchers: BTreeSet<_> = collected.iter().filter(|(_, item)| {
            item.facts.dispatch_receivers.iter().any(|&(_, receiver, _)| receiver == DispatchReceiver::Entry)
        }).map(|(&owner, _)| owner).collect();
        let mut owners: BTreeMap<_, Vec<_>> = collected.iter().filter(|&(owner, item)| {
            dispatchers.contains(owner) || item.facts.receiver_arguments.iter().any(|(callee, block, _)| {
                dispatchers.contains(callee) && item.sources.contains_key(block)
            })
        }).map(|(&owner, _)| (owner, Vec::new())).collect();
        if owners.is_empty() {
            out.members = Some(owners);
            return out;
        }
        let mut by_pc = BTreeMap::<u64, Vec<Address>>::new();
        for &owner in owners.keys() {
            by_pc.entry(owner.pc).or_default().push(owner);
        }
        let mut budget = MAX_MEMBERSHIP_READS;
        // Scan unknown tables too: a competing membership without valid RTTI
        // makes the receiver ambiguous, not evidence for the known hierarchy.
        for table in tables {
            let mut prefix = true;
            let mut fat = false;
            let mut initial = [0; 3];
            for i in 0..MAX_DISPATCH_WORDS {
                let Some(slot) = table.checked_add(i * 8) else { break };
                if i != 0 && is_start(slot) { break; }
                if charge(&mut budget, 1).is_none() { return Self::default(); }
                let Some(raw) = integer(image, slot, Width::B64) else { break };
                let member = if raw == 0 { None } else { (loader.word)(slot) };
                let code = member.is_some() || raw != 0 && entry_pc(raw);
                prefix &= raw == 0 || code;
                if i < 3 {
                    initial[i as usize] = raw;
                } else if i == 3 {
                    // Also admit the metadata-headed prefix accepted by the
                    // slot join. Extra observations only widen the scope.
                    let [drop, size, align] = initial;
                    if size < 1 << 63 && align <= 1 << 63 && align.is_power_of_two() && size.is_multiple_of(align) {
                        fat = drop == 0 || (loader.word)(table).is_some() || entry_pc(drop);
                    }
                }
                fat &= code;
                if !prefix && !fat && (i == 0 || i >= 3) { break; }
                let direct = if let Some(member) = member {
                    if charge(&mut budget, 1).is_none() { return Self::default(); }
                    owners.get_mut(&member)
                } else {
                    None
                };
                let record = |matches: &mut Vec<u64>| {
                    if matches.last() != Some(&table) { matches.push(table); }
                };
                if let Some(matches) = direct {
                    record(matches);
                } else if raw != 0 && visit_owners(&by_pc, raw, &mut budget, |owner| {
                    if let Some(matches) = owners.get_mut(&owner) { record(matches); }
                }).is_none() {
                    return Self::default();
                }
                if i + 1 == MAX_DISPATCH_WORDS { return Self::default(); }
            }
        }
        let mut families = BTreeMap::new();
        for (&owner, matches) in &owners {
            let facts = &collected[&owner].facts;
            if !facts.dispatch_receivers.iter().any(|&(block, receiver, conditions)| {
                receiver == DispatchReceiver::Entry && (!conditions.open_call_preservation
                    || facts.register_only_receivers.binary_search(&block).is_ok())
            }) { continue; }
            if let Some(bases) = out.family_bases(matches, &mut budget) {
                let next = families.len() as u64;
                let family = *families.entry(bases).or_insert(next);
                out.entry.insert(owner, family);
            }
        }
        out.families.resize_with(families.len(), BTreeSet::new);
        for (bases, id) in families {
            out.families[id as usize] = bases;
        }
        out.members = Some(owners);
        out
    }

    /// Catalog membership may extend past a null slot, an unrelocated code
    /// pointer, or recognized metadata. None means the scan could not finish.
    pub(super) fn memberships(&self, member: Address) -> Option<&[u64]> {
        Some(self.members.as_ref()?.get(&member).map_or(&[], Vec::as_slice))
    }

    fn family_bases(&self, tables: &[u64], budget: &mut usize) -> Option<BTreeSet<u64>> {
        if tables.is_empty() { return None; }
        let mut bases = BTreeSet::new();
        let mut seen: BTreeSet<&BTreeSet<u64>> = BTreeSet::new();
        for table in tables {
            let next = self.tables.get(table)?;
            if !next.primary { return None; }
            let table_bases = &next.bases;
            charge(budget, table_bases.len())?;
            if seen.contains(table_bases) { continue; }
            // A common base can link neighboring observations without linking
            // all of them. Check each pair before using the union to scope.
            for other in &seen {
                charge(budget, other.len().min(table_bases.len()))?;
                if other.is_disjoint(table_bases) { return None; }
            }
            bases.extend(table_bases.iter().copied());
            if bases.len() > MAX_FAMILY_BASES { return None; }
            seen.insert(table_bases);
        }
        Some(bases)
    }

    pub(super) fn index(&self, tables: impl Iterator<Item = u64>) -> TableIndex {
        let mut index = TableIndex::default();
        for table in tables {
            if let Some(hierarchy) = self.tables.get(&table) {
                for &base in &hierarchy.bases {
                    index.by_base.entry(base).or_default().push(table);
                }
            } else {
                index.unknown.push(table);
            }
        }
        index
    }

    pub(super) fn family(&self, id: u64) -> &BTreeSet<u64> {
        &self.families[id as usize]
    }

    pub(super) fn scope(&self, owner: Address, item: &Collected, receiver: DispatchReceiver) -> Option<Scope> {
        match receiver {
            DispatchReceiver::Entry => self.entry.get(&owner).copied().map(Scope::Family),
            DispatchReceiver::EntryShape => None,
            DispatchReceiver::Store(site) => item.facts.table_stores.iter().find_map(|&(at, table)| (at == site).then_some(Scope::Store(table))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Access, Endian};

    #[test]
    fn receiver_scope_preserves_sibling_overrides_and_unknown_tables() {
        // Base has no stored vtable. Derived1 inherits Base::M, and Derived2
        // overrides M and calls Base::M with its own receiver.
        let tags = |bases| Hierarchy { primary: true, bases };
        let scopes = Scopes { tables: BTreeMap::from([
            (100, tags(BTreeSet::from([1, 2, 5]))),
            (200, tags(BTreeSet::from([1, 3]))),
            (300, tags(BTreeSet::from([4]))),
        ]), ..Scopes::default() };
        let index = scopes.index([100, 200, 300, 400].into_iter());
        let bases = scopes.family_bases(&[100], &mut 20).expect("inherited member");
        let mut candidates = BTreeSet::new();
        assert_eq!(index.candidates(&bases, &mut 0, 20, &mut candidates), Some(()));
        assert_eq!(candidates, BTreeSet::from([100, 200, 400]));
        assert_eq!(scopes.family_bases(&[100, 200], &mut 20), Some(BTreeSet::from([1, 2, 3, 5])));
        for tables in [&[][..], &[100, 300], &[100, 400]] {
            assert_eq!(scopes.family_bases(tables, &mut 20), None);
        }
    }

    #[test]
    fn receiver_postings_bound_work_across_distinct_families() {
        let scopes = Scopes { tables: (1..=4096).map(|id| (id, Hierarchy {
            primary: true, bases: BTreeSet::from([id]),
        })).collect(), ..Scopes::default() };
        let index = scopes.index((1..=4096).chain([5000]));
        let mut spent = 0;
        for id in 1..=32 {
            let mut candidates = BTreeSet::new();
            assert_eq!(index.candidates(&BTreeSet::from([id]), &mut spent, 64, &mut candidates), Some(()));
            assert_eq!(candidates, BTreeSet::from([id, 5000]));
        }
        let mut candidates = BTreeSet::new();
        assert_eq!(index.candidates(&BTreeSet::from([33]), &mut spent, 64, &mut candidates), None);
        assert!(candidates.is_empty());
        assert_eq!(spent, 64);
    }

    #[test]
    fn receiver_membership_checks_only_matching_pc_and_stops_at_budget() {
        use ir_core::ast::ContextId;
        let at = |context, pc| Address { context: ContextId(context), pc };
        let by_pc = BTreeMap::from([
            (100, vec![at(0, 100), at(1, 100), at(2, 100)]),
            (200, (0..256).map(|id| at(id, 200)).collect()),
        ]);
        let mut seen = Vec::new();
        let mut budget = 2;
        assert_eq!(visit_owners(&by_pc, 300, &mut budget, |owner| seen.push(owner)), Some(()));
        assert_eq!(visit_owners(&by_pc, 100, &mut budget, |owner| seen.push(owner)), None);
        assert_eq!(seen, [at(0, 100), at(1, 100)]);
        assert_eq!(budget, 0);
    }

    #[test]
    fn receiver_membership_scans_past_null_prefix_words() -> Result<(), String> {
        use ir_core::ast::{BlockId, ContextId};
        let owner = Address { context: ContextId(0), pc: 0x4000 };
        let block = BlockId(0);
        let facts = ir_analysis::codeptr::Facts {
            dispatch_receivers: vec![(block, DispatchReceiver::Entry, Default::default())],
            ..Default::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        })]);
        let table = 0x1080;
        let mut bytes = [0; 0x100];
        let mut put = |off: usize, value: u32| bytes[off..off + 4].copy_from_slice(&value.to_le_bytes());
        // Revision-1 locator at RVA 0x10, single base descriptor at RVA 0x50.
        for (off, value) in [(0x10, 1), (0x1c, 0xa0), (0x20, 0x30), (0x24, 0x10),
            (0x38, 1), (0x3c, 0x40), (0x40, 0x50), (0x50, 0xa0), (0x78, 0x1010), (0x88, 0x4000)] {
            put(off, value);
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let loader = LeafVtables { word: &|slot| (slot == table + 8).then_some(owner), leaf_end: &|_| None };
        let scopes = Scopes::recover(Some(loader), Some(&image), &collected, [table].into_iter(),
            &|slot| slot == table, &|pc| pc == owner.pc);
        assert_eq!(scopes.scope(owner, &collected[&owner], DispatchReceiver::Entry), Some(Scope::Family(0)));
        assert_eq!(scopes.family(0), &BTreeSet::from([0x10a0]));
        Ok(())
    }

    #[test]
    fn icf_dispatch_retains_overrides_from_all_observed_receiver_families() -> Result<(), String> {
        use ir_analysis::codeptr::{Evaluations, IndirectSite, Origin, Transfer};
        use ir_core::{ast::{BlockId, ContextId}, provenance::Site};
        let at = |pc| Address { context: ContextId(0), pc };
        let block = BlockId(0);
        let owner = at(0x4000);
        // ICF folds A::f and B::f to owner. D1 : A, X and D2 : B, X
        // list owner; D3 : A overrides f and calls A::f directly.
        let table = |rva| 0x1000 + rva + 0xc0;
        let layouts: [(u64, &[u32], u64, u64); 4] = [
            (0, &[0x600, 0x640, 0x660], 0x4010, owner.pc),
            (0x100, &[0x610, 0x650, 0x660], 0x4020, owner.pc),
            (0x200, &[0x620, 0x640], 0x4030, 0x4040),
            (0x300, &[0x630], 0x4050, 0x4060),
        ];
        let mut bytes = [0; 0x400];
        for (rva, bases, method, slot) in layouts {
            let mut put = |off: usize, value: u32| {
                let i = rva as usize + off;
                bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
            };
            let r = rva as u32;
            let count = bases.len() as u32;
            for (off, value) in [(0x10, 1), (0x1c, bases[0]), (0x20, r + 0x30), (0x24, r + 0x10),
                (0x38, count), (0x3c, r + 0x40), (0x54, count - 1), (0xb8, 0x1010 + r),
                (0xc0, method as u32), (0xc8, slot as u32)] {
                put(off, value);
            }
            for (i, &base) in bases.iter().enumerate() {
                put(0x40 + i * 4, r + 0x50 + i as u32 * 0x20);
                put(0x50 + i * 0x20, base);
            }
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let site = IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)), extension: None,
            conditions: Default::default(), origin: Some(Origin::Slot {
                offset: 8, access, vptr: None, linked_table: None,
            }) };
        let facts = ir_analysis::codeptr::Facts {
            sites: vec![site], dispatch_receivers: vec![(block, DispatchReceiver::Entry,
                Conditions { open_call_preservation: true, ..Default::default() })],
            register_only_receivers: vec![block],
            table_stores: layouts.into_iter().enumerate().map(|(i, (rva, ..))| {
                (Site::Inst(block, i), table(rva))
            }).collect(), ..Default::default()
        };
        let collected = BTreeMap::from([(owner, Collected {
            facts, sources: BTreeMap::from([(block, owner.into())]), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        })]);
        let entry = |address: Address| (0x4000..=0x4060).contains(&address.pc);
        let word = |slot| integer(&image, slot, Width::B64).map(at).filter(|&address| entry(address));
        let loader = LeafVtables { word: &word, leaf_end: &|_| None };
        let joined = super::super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
            &entry, &|pc| entry(at(pc)), Some(&image), &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
        let row = &joined.records[&owner][0];
        assert_eq!(row.reason, Some(crate::IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding));
        assert_eq!(row.targets, [owner.into(), at(0x4040).into()]);
        assert!(row.evidence.conditions.open_call_preservation);
        assert!(row.evidence.receiver_scan.is_none());
        Ok(())
    }

    #[test]
    fn possibly_aliasing_frame_write_keeps_the_installed_table_in_the_join() -> Result<(), String> {
        use ir_analysis::{
            codeptr::{Context, DispatchContext, Evaluations, collect_dispatch},
            frame::{FrameContract::{AbiPrivateLocals, StrictFlatMemory}, recover_with_contract},
            value::analyze,
        };
        use ir_core::{ast::ContextId, provenance::Site, text::parse};

        let at = |pc| Address { context: ContextId(0), pc };
        let owner = at(0x4000);
        let installed = at(0x4010);
        let table = 0x1080u64;
        let other_table = 0x1180u64;
        let mut bytes = [0; 0x200];
        for (rva, ty, method) in [(0, 0x600, owner), (0x100, 0x620, installed)] {
            // Disjoint primary MSVC hierarchies. Only the first lists `owner`.
            for (off, value) in [(0x10, 1), (0x1c, ty), (0x20, rva + 0x30), (0x24, rva + 0x10),
                (0x38, 1), (0x3c, rva + 0x40), (0x40, rva + 0x50), (0x50, ty),
                (0x78, 0x1010 + rva), (0x80, method.pc as u32)] {
                let i = (rva + off) as usize;
                bytes[i..i + 4].copy_from_slice(&value.to_le_bytes());
            }
        }
        let spans = [(0x1000, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let entry = |address| address == owner || address == installed;
        let entry_pc = |pc| entry(at(pc));
        let word = |slot| integer(&image, slot, Width::B64).map(at).filter(|&address| entry(address));
        let loader = LeafVtables { word: &word, leaf_end: &|_| None };
        let veneers = BTreeMap::new();
        let trampolines = Evaluations::new(&veneers, 0);
        let abi = &arch_common::abi::WIN64;
        let block = BlockId(0);
        for (contract, save, scoped) in [
            (AbiPrivateLocals, "add %sp, 40:bv64", false), // Just beyond the incoming home.
            (AbiPrivateLocals, "add %sp, 16:bv64", true), // Within the incoming home.
            (StrictFlatMemory, "sub %sp, 8:bv64", false),
            (AbiPrivateLocals, "sub %sp, 8:bv64", true),
        ] {
            let body = parse(&format!("fn @dispatch() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %local: bv64 = sub %sp, 64:bv64
                write_reg[4, bv64] %local
                %save: bv64 = {save}
                write_mem[bv64, le, align=8] %save, {other_table}:bv64
                %this: bv64 = read_reg[1, bv64]
                %table: bv64 = read_mem[bv64, le, align=8] %this
                %target: bv64 = read_mem[bv64, le, align=8] %table
                call 0:bv32, %target, done
              done:
                ret
            }}"))?;
            let frame = recover_with_contract(&body, abi, contract)?;
            let ranges = analyze(&body)?;
            let cx = Context {
                abi, image: Some(&image), entry: &entry, entry_pc: &entry_pc, frame: Some(&frame),
                trampolines: &trampolines, closed_writes: &BTreeMap::new(), returns: &|_| None,
                indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let mut facts = collect_dispatch(&body, &ranges, &cx, DispatchContext {
                source: &Default::default(), preserves_entry_vptr: &|_| false,
            });
            // The first table has a separate, ordinary constructor store. The
            // frame store is the only evidence for the unrelated table.
            let constructor = Site::Inst(BlockId(1), 0);
            facts.table_stores.push((constructor, table));
            facts.table_store_offsets.push((constructor, 0));
            let collected = BTreeMap::from([(owner, Collected {
                facts, sources: BTreeMap::from([(block, owner.into())]), writer_sources: BTreeMap::from([(constructor, owner.into())]),
                discovery: Default::default(), callbacks: Default::default(),
            })]);
            let mut joined = super::super::join(None, &collected, &trampolines, &entry, &entry_pc, Some(&image),
                &|_| Default::default(), &BTreeMap::new(), Some(loader), None);
            let row = &joined.records[&owner][0];
            let reason = if scoped { crate::IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan } else { crate::IndirectReason::SlotOfStoredReadonlyTables };
            assert_eq!(row.reason, Some(reason), "{contract:?}: {save}");
            assert_eq!(row.evidence.conditions.stack_frame, scoped);
            assert_eq!(row.evidence.receiver_scan, scoped.then_some(crate::ReceiverScan::Scoped));
            let expected = [owner, installed].map(ir_analysis::Pc::from);
            assert_eq!(row.targets, expected[..if scoped { 1 } else { 2 }]);
            if !scoped {
                assert!(row.evidence.writers.iter().any(|writer| {
                    writer.base == other_table && writer.target == installed.into() && writer.instruction == 4
                }));
            }
            let mut dispatcher = crate::whole::JoinedEntry::fixture(owner,"dispatch".into());
            dispatcher.analysis.edit_identity().blocks = 2;
            dispatcher.analysis.edit_identity().ops = 10;
            dispatcher.analysis.edit_joined().method_slots.push((table,0));
            let mut catalog = [dispatcher];
            record_scopes(&mut catalog,&BTreeMap::from([(owner,0)]),&collected,&mut joined,abi,&image);
            let row = &joined.records[&owner][0];
            assert_eq!(row.evidence.receiver_scan,scoped.then_some(crate::ReceiverScan::Scoped),"{row:?}");
            if scoped {
                assert_eq!(catalog[0].analysis.joined().receiver_scopes[0].words,[(table,owner.into())]);
                assert_eq!(catalog[0].analysis.joined().receiver_stores[0].table,table);
            }
        }
        Ok(())
    }

    #[test]
    fn receiver_walk_requires_closed_disjoint_writes_and_a_preserved_receiver() -> Result<(), String> {
        use ir_analysis::{
            analyze_with_options, codeptr::{Context, DispatchContext, Evaluations, collect_dispatch},
            effects::{DelegationLimits, Transfers, summarize_region},
            extract::destination, frame::FrameContract::{AbiPrivateLocals, StrictFlatMemory},
        };
        use ir_core::{ast::ContextId, provenance::{Site, SourceInst}, text::parse};

        let abi = &arch_common::abi::WIN64;
        let at = |pc| Address { context: ContextId(0), pc };
        let (owner, helper) = (at(0x4000), at(0x5000));
        let call_block = BlockId(0);
        let event = [SourceInst { address: owner, bytes: Box::new([0xe8, 0xfb, 0x0f, 0, 0]) }].into();
        let source = BTreeMap::from([(owner, ir_core::provenance::Provenance::from([
            (Site::Inst(call_block, 7), event),
            (Site::Term(call_block), [SourceInst { address: owner, bytes: Box::new([0xe8, 0xfb, 0x0f, 0, 0]) }].into()),
        ]))]);
        let trampolines = BTreeMap::new();
        let evaluations = Evaluations::new(&trampolines, 0);
        let write = "write_mem[bv64, le, align=1] %where, 1:bv64";
        for (contract, arg, offset, extra_effect, target, loaded_field, expected) in [
            (AbiPrivateLocals, "%home", 8, "", "0x5000:bv64", false, true),
            (AbiPrivateLocals, "%home", 36, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%this", 8, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%this", 0, "", "0x5000:bv64", false, false),
            (StrictFlatMemory, "%home", 8, "", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "write_reg[3, bv64] 0:bv64", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "0x6000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "%indirect", false, false),
            (AbiPrivateLocals, "%home", 8, "write_mem[bv64, le, align=1] %unknown, 1:bv64", "0x5000:bv64", false, false),
            (AbiPrivateLocals, "%home", 8, "", "0x5000:bv64", true, false),
        ] {
            let recv = if loaded_field { "%field: bv64 = read_mem[bv64, le, align=1] %saved" }
                else { "%field: bv64 = add %saved, 0:bv64" };
            let body = parse(&format!("fn @dispatch() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %home: bv64 = add %sp, {offset}:bv64
                %this: bv64 = read_reg[1, bv64]
                write_reg[3, bv64] %this
                write_mem[bv32, le, align=1] %home, 1:bv32
                write_reg[1, bv64] {arg}
                %push: bv64 = sub %sp, 48:bv64
                write_mem[bv64, le, align=1] %push, 0x4005:bv64
                write_reg[4, bv64] %push
                %indirect: bv64 = read_reg[2, bv64]
                call 0:bv32, {target}, resume
              resume:
                %saved: bv64 = read_reg[3, bv64]
                {recv}
                write_reg[1, bv64] %field
                %table: bv64 = read_mem[bv64, le, align=1] %field
                %method: bv64 = read_mem[bv64, le, align=1] %table
                call 0:bv32, %method, done
              done:
                ret
            }}"))?;
            let callee = parse(&format!("fn @helper() -> () {{
              entry:
                %where: bv64 = read_reg[1, bv64]
                %unknown: bv64 = read_input[1, bv64]
                {write}
                {extra_effect}
                ret
            }}"))?;
            let fs = BTreeMap::from([(owner, body), (helper, callee)]);
            let analysis = analyze_with_options(&fs, abi, 1000, &source, contract)?;
            let region = summarize_region(&fs, &analysis, abi, &BTreeMap::new(), &Transfers::default(),
                &source, DelegationLimits::default())?;
            let frame = &analysis.frames[&owner];
            let preserves = |block: BlockId| {
                let Some(callee) = destination(&fs[&owner].blocks[block.0 as usize].term)
                    .and_then(|callee| Some((callee, region.effects.get(&callee)?))) else { return false };
                let args = region.arguments.get(&(owner, block)).map_or(&[][..], Vec::as_slice);
                call_preserves_entry_vptr(callee.1, !analysis.unmodeled.contains(&callee.0), args, frame, abi)
            };
            let cx = Context {
                abi, image: None, entry: &|a| a == helper, entry_pc: &|pc| pc == helper.pc,
                frame: Some(frame), trampolines: &evaluations, closed_writes: &analysis.closed_writes,
                returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let facts = collect_dispatch(&fs[&owner], &analysis.ranges[&owner], &cx, DispatchContext {
                source: &source[&owner], preserves_entry_vptr: &preserves,
            });
            let expected_receivers = [(BlockId(1), DispatchReceiver::Entry, Conditions {
                stack_frame: true, ..Default::default()
            })];
            assert_eq!(facts.dispatch_receivers, &expected_receivers[..usize::from(expected)],
                "{contract:?} {arg} {offset} {target} {extra_effect}; field-loaded: {loaded_field}");
        }
        // An unimplemented terminator can leave the memory footprint empty
        // and its unknown flags clear. That is not a modeled call.
        let trap = parse("fn @helper() -> () { entry: trap_exit[unimplemented] }")?;
        let wrapper = parse("fn @wrapper() -> () { entry: call 0:bv32, 0x5000:bv64, done\n done: ret }")?;
        let fs = BTreeMap::from([(helper, trap), (owner, wrapper)]);
        let analysis = analyze_with_options(&fs, abi, 1000, &BTreeMap::new(), AbiPrivateLocals)?;
        let region = summarize_region(&fs, &analysis, abi, &BTreeMap::new(), &Transfers::default(),
            &BTreeMap::new(), DelegationLimits::default())?;
        assert!(analysis.unmodeled_calls.contains(&(owner, call_block)));
        let footprint = &region.effects[&helper];
        assert!(!footprint.unknown_memory_write && footprint.memory_writes.is_empty());
        assert!(!call_preserves_entry_vptr(footprint, !analysis.unmodeled_calls.contains(&(owner, call_block)),
            &[], &analysis.frames[&owner], abi));
        Ok(())
    }

    #[test]
    fn family_bases_rejects_secondary_tables() {
        let prim_table = 0x1400_1000u64;
        let sec_table = 0x1400_2000u64;
        let td = 0x1400_9000u64;
        let base_td = 0x1400_b000u64;
        let mut tables = BTreeMap::new();
        tables.insert(prim_table, Hierarchy {
            primary: true,
            bases: BTreeSet::from([td, base_td]),
        });
        tables.insert(sec_table, Hierarchy {
            primary: false,
            bases: BTreeSet::from([base_td]),
        });
        let scopes = Scopes { tables, ..Scopes::default() };
        let mut budget = 100usize;
        assert!(scopes.family_bases(&[prim_table], &mut budget).is_some());
        assert!(scopes.family_bases(&[sec_table], &mut budget).is_none());
        assert!(scopes.family_bases(&[prim_table, sec_table], &mut budget).is_none());
    }

    #[test]
    fn secondary_rtti_corroboration_is_non_excluding_and_validates_pmd() -> Result<(), String> {
        use ir_core::ast::ContextId;
        use ir_core::provenance::Site;
        use ir_core::text::parse;
        use ir_analysis::codeptr::{Facts, SecondaryReceiverStore};
        let abi = &arch_common::abi::WIN64;
        let this = abi.args[0].0;
        let base = 0x1_0000u64;
        let mut buf = [0u8; 512];
        // Layout:
        //   primary vtable at base+0x08 (COL ptr at base+0x00, slot0 at base+0x08, slot1 at base+0x10)
        //   secondary vtable at base+0x28 (COL ptr at base+0x20, slot0 at base+0x28, slot1 at base+0x30)
        //   primary COL at base+0x40 (offset=0, cdOffset=0, type=base+0x100, hierarchy=base+0x80, pSelf=0x40)
        //   secondary COL at base+0x60 (offset=16, cdOffset=0, type=base+0x100, hierarchy=base+0x80, pSelf=0x60)
        //   hierarchy at base+0x80 (count=2, array=base+0x90)
        //   array at base+0x90 -> [base+0xa0, base+0xc0]
        //   self BaseClassDesc at base+0xa0 (type=0x100, numContained=1, pmd=(0,-1,0))
        //   secondary BaseClassDesc at base+0xc0 (type=0x120, numContained=0, pmd=(16,-1,0))
        let prim_table = base + 0x08;
        let sec_table = base + 0x28;
        let prim_col = base + 0x40;
        let sec_col = base + 0x60;
        let target_a = Address { context: ContextId(0), pc: 0x2_0000 };
        let target_b = Address { context: ContextId(0), pc: 0x2_0040 };
        let ctor = Address { context: ContextId(0), pc: 0x2_0100 };
        let caller = Address { context: ContextId(0), pc: 0x2_0200 };
        let put64 = |b: &mut [u8], off: usize, v: u64| b[off..off + 8].copy_from_slice(&v.to_le_bytes());
        let put32 = |b: &mut [u8], off: usize, v: u32| b[off..off + 4].copy_from_slice(&v.to_le_bytes());
        put64(&mut buf, 0x00, prim_col);
        put64(&mut buf, 0x08, target_a.pc);
        put64(&mut buf, 0x10, target_a.pc);
        put64(&mut buf, 0x20, sec_col);
        put64(&mut buf, 0x28, target_b.pc);
        put64(&mut buf, 0x30, target_b.pc);
        // Primary COL
        put32(&mut buf, 0x40, 1); put32(&mut buf, 0x44, 0); put32(&mut buf, 0x48, 0);
        put32(&mut buf, 0x4c, 0x100); put32(&mut buf, 0x50, 0x80); put32(&mut buf, 0x54, 0x40);
        // Secondary COL
        put32(&mut buf, 0x60, 1); put32(&mut buf, 0x64, 16); put32(&mut buf, 0x68, 0);
        put32(&mut buf, 0x6c, 0x100); put32(&mut buf, 0x70, 0x80); put32(&mut buf, 0x74, 0x60);
        // Hierarchy + array
        put32(&mut buf, 0x88, 2); put32(&mut buf, 0x8c, 0x90);
        put32(&mut buf, 0x90, 0xa0); put32(&mut buf, 0x94, 0xc0);
        // Self BaseClassDesc
        put32(&mut buf, 0xa0, 0x100); put32(&mut buf, 0xa4, 1);
        put32(&mut buf, 0xa8, 0); put32(&mut buf, 0xac, (-1i32) as u32); put32(&mut buf, 0xb0, 0);
        // Secondary BaseClassDesc (mdisp=16, pdisp=-1)
        put32(&mut buf, 0xc0, 0x120); put32(&mut buf, 0xc4, 0);
        put32(&mut buf, 0xc8, 16); put32(&mut buf, 0xcc, (-1i32) as u32); put32(&mut buf, 0xd0, 0);

        let build_and_check = |bytes: &[u8], ctor_body: &str| -> Result<Vec<crate::SecondaryRttiWitness>, String> {
            let spans = [(base, bytes)];
            let image = ReadOnlyImage::new(&spans)?;
            let ctor_fn = parse(ctor_body)?;
            let mut sources = ir_core::provenance::Provenance::new();
            for (bi, b) in ctor_fn.blocks.iter().enumerate() {
                for (ii, _) in b.insts.iter().enumerate() {
                    sources.insert(Site::Inst(BlockId(bi as u32), ii), vec![ir_core::provenance::SourceInst {
                        address: Address { context: ContextId(0), pc: ctor.pc + (bi as u64) * 16 + ii as u64 },
                        bytes: Box::default(),
                    }].into());
                }
                sources.insert(Site::Term(BlockId(bi as u32)), vec![ir_core::provenance::SourceInst {
                    address: Address { context: ContextId(0), pc: ctor.pc + (bi as u64) * 16 + 15 },
                    bytes: Box::default(),
                }].into());
            }
            let flow = ir_analysis::codeptr::flow::collect(&ctor_fn, abi,
                ir_analysis::frame::FrameContract::AbiPrivateLocals, &sources, &|_, _| None);
            let p_site = Site::Inst(BlockId(0), 1);
            let s_site = Site::Inst(BlockId(0), 3);
            let facts = Facts {
                table_stores: vec![(p_site, prim_table), (s_site, sec_table)],
                table_store_offsets: vec![(p_site, 0), (s_site, 16)],
                receiver_table_stores: vec![(p_site, Default::default())],
                secondary_receiver_stores: vec![SecondaryReceiverStore { site: s_site, displacement: 16, conditions: Default::default() }],
                ..Default::default()
            };
            let collected_ctor = Collected {
                facts,
                sources: BTreeMap::new(),
                writer_sources: BTreeMap::from([
                    (p_site, crate::Pc(0, ctor.pc + 1)),
                    (s_site, crate::Pc(0, ctor.pc + 3)),
                ]),
                discovery: Default::default(),
                callbacks: Default::default(),
            };
            collected_ctor.validate()?;
            let caller_access = ir_core::ast::Access { width: abi.pointer_width, endian: ir_core::ast::Endian::Little, align: 1 };
            let caller_facts = Facts {
                sites: vec![ir_analysis::codeptr::IndirectSite {
                    block: BlockId(0),
                    forwarded: false,
                    transfer: Some(ir_analysis::codeptr::Transfer::Context(ContextId(0))),
                    origin: Some(ir_analysis::codeptr::Origin::Slot {
                        offset: 8, vptr: Some(16), access: caller_access, linked_table: None,
                    }),
                    extension: None,
                    conditions: Default::default(),
                }],
                ..Default::default()
            };
            let collected_caller = Collected {
                facts: caller_facts,
                sources: BTreeMap::new(),
                writer_sources: BTreeMap::new(),
                discovery: Default::default(),
                callbacks: Default::default(),
            };
            let collected = BTreeMap::from([(ctor, collected_ctor), (caller, collected_caller)]);
            let make_entry = |addr: Address, flow_opt| {
                let mut e = crate::whole::JoinedEntry::fixture(addr, String::new());
                if let Some(fl) = flow_opt { e.set_flow(fl); }
                e
            };
            let mut catalog = vec![
                make_entry(ctor, Some(flow)),
                make_entry(target_a, None),
                make_entry(target_b, None),
                make_entry(caller, None),
            ];
            let indices: BTreeMap<_, _> = catalog.iter().enumerate().map(|(i, e)| (Address::from(e.analysis.entry), i)).collect();
            let mut joined = crate::whole::codeptr::Joined {
                edges: BTreeMap::new(), targets: BTreeSet::new(), records: BTreeMap::new(),
                registry_checks: BTreeMap::new(), reserved_slots: BTreeMap::new(), callback_checks: BTreeMap::new(),
                uncorroborated: BTreeSet::new(), profile: Default::default(), leaf_vtables: BTreeMap::new(),
                prefixes: BTreeMap::from([(sec_table, crate::whole::codeptr::leaf::Run::immutable(vec![target_b, target_b]))]),
                membership_incomplete: false, omitted_members: BTreeSet::new(), leaf_relays: BTreeMap::new(),
                losses: BTreeMap::new(), producers: BTreeMap::new(), certified_dispatches: BTreeSet::new(),
            };
            let site = crate::IndirectRecord {
                block: Some(0), source: Some(caller.into()), kind: crate::SiteKind::ComputedCall,
                origin: crate::SiteOrigin::TableRun, location: None,
                completeness: crate::Completeness::Corroborated,
                reason: Some(crate::IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset),
                targets: vec![target_a.into()],
                evidence: crate::IndirectEvidence {
                    slot: Some(crate::DispatchSlot { offset: 8, vptr: Some(16) }),
                    derivation: Some(crate::TargetDerivation::All),
                    ..Default::default()
                },
            };
            joined.records.insert(caller, vec![site]);
            corroborate_secondary_rtti(&mut catalog, &indices, &collected, &mut joined, abi, &image);
            let out = &joined.records[&caller][0];
            assert_eq!(out.completeness, crate::Completeness::Corroborated);
            assert!(out.evidence.receiver_scan.is_none());
            assert!(out.targets.contains(&target_a.into()));
            Ok(out.evidence.secondary_rtti.clone())
        };
        let good_ctor = format!(
            "fn @ctor() -> () {{ entry:
             %p: bv64 = read_reg[{this}, bv64]
             write_mem[bv64, le, align=1] %p, {prim_table:#x}:bv64
             %q: bv64 = add %p, 16:bv64
             write_mem[bv64, le, align=1] %q, {sec_table:#x}:bv64
             ret }}"
        );
        let w = build_and_check(&buf, &good_ctor)?;
        assert_eq!(w.len(), 1);
        assert_eq!(w[0].primary_table, prim_table);
        assert_eq!(w[0].secondary_table, sec_table);
        assert_eq!(w[0].target, target_b.into());
        assert_eq!(w[0].displacement, 16);
        assert_eq!(w[0].type_descriptor, base + 0x100);

        // Negative 1: virtual base (pdisp = 0) rejected.
        let mut virt = buf;
        put32(&mut virt, 0xcc, 0);
        assert!(build_and_check(&virt, &good_ctor)?.is_empty());

        // Negative 2: construction table (constructor_offset != 0) rejected.
        let mut ctor_tab = buf;
        put32(&mut ctor_tab, 0x68, 4);
        assert!(build_and_check(&ctor_tab, &good_ctor)?.is_empty());

        // Negative 3: mismatched COL offset rejected.
        let mut bad_disp = buf;
        put32(&mut bad_disp, 0x64, 24);
        assert!(build_and_check(&bad_disp, &good_ctor)?.is_empty());

        // Negative 4: overwritten primary store after secondary store (same block) rejected.
        let overwritten = format!(
            "fn @ctor() -> () {{ entry:
             %p: bv64 = read_reg[{this}, bv64]
             write_mem[bv64, le, align=1] %p, {prim_table:#x}:bv64
             %q: bv64 = add %p, 16:bv64
             write_mem[bv64, le, align=1] %q, {sec_table:#x}:bv64
             write_mem[bv64, le, align=1] %p, {sec_table:#x}:bv64
             ret }}"
        );
        assert!(build_and_check(&buf, &overwritten)?.is_empty());

        // Negative 4b: overwritten primary store in a successor block rejected.
        let overwritten_next = format!(
            "fn @ctor() -> () {{ entry:
             %p: bv64 = read_reg[{this}, bv64]
             write_mem[bv64, le, align=1] %p, {prim_table:#x}:bv64
             %q: bv64 = add %p, 16:bv64
             write_mem[bv64, le, align=1] %q, {sec_table:#x}:bv64
             jump tail
             tail:
             write_mem[bv64, le, align=1] %p, {sec_table:#x}:bv64
             ret }}"
        );
        assert!(build_and_check(&buf, &overwritten_next)?.is_empty());

        // Negative 5: aliasing write through a second parameter between stores rejected.
        let alias_ctor = format!(
            "fn @ctor() -> () {{ entry:
             %p: bv64 = read_reg[{this}, bv64]
             %other: bv64 = read_reg[{}, bv64]
             write_mem[bv64, le, align=1] %p, {prim_table:#x}:bv64
             write_mem[bv64, le, align=1] %other, {sec_table:#x}:bv64
             %q: bv64 = add %p, 16:bv64
             write_mem[bv64, le, align=1] %q, {sec_table:#x}:bv64
             ret }}", abi.args[1].0
        );
        assert!(build_and_check(&buf, &alias_ctor)?.is_empty());

        // Negative 6: non-8-byte-aligned type_descriptor (0x104) rejected.
        let mut bad_td = buf;
        put32(&mut bad_td, 0x4c, 0x104);
        put32(&mut bad_td, 0x6c, 0x104);
        put32(&mut bad_td, 0xa0, 0x104);
        assert!(build_and_check(&bad_td, &good_ctor)?.is_empty());

        // Negative 8: non-zero self PMD mdisp rejected.
        let mut bad_self_pmd = buf;
        put32(&mut bad_self_pmd, 0xa8, 16);
        assert!(build_and_check(&bad_self_pmd, &good_ctor)?.is_empty());

        // Negative 9: secondary-only self PMD (no distinct non-self base) rejected.
        let mut self_only = buf;
        put32(&mut self_only, 0x88, 1);
        put32(&mut self_only, 0xa4, 0);
        put32(&mut self_only, 0xa8, 16);
        assert!(build_and_check(&self_only, &good_ctor)?.is_empty());

        // Negative 7: unresolved_tail exit in post-store walk rejected.
        let mut steps = MAX_SECONDARY_WALK_STEPS;
        let tail_fn = parse(&good_ctor)?;
        let mut tail_flow = ir_analysis::codeptr::flow::collect(
            &tail_fn, abi, ir_analysis::frame::FrameContract::AbiPrivateLocals,
            &ir_core::provenance::Provenance::new(), &|_, _| None,
        ).map_err(|e| format!("{e:?}"))?;
        tail_flow.blocks[0].unresolved_tail = true;
        assert!(coexisting_install_epoch(&tail_flow, (0, 1), (0, 3), abi.args[0], 16, abi.pointer_width, &mut steps).is_none());

        // Collected::validate rejects invalid secondary_receiver_stores (zero disp, unaligned, duplicate with primary).
        let bad = Collected {
            facts: Facts {
                secondary_receiver_stores: vec![SecondaryReceiverStore {
                    site: Site::Inst(BlockId(0), 0), displacement: 0, conditions: Default::default(),
                }],
                ..Default::default()
            },
            sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
            discovery: Default::default(), callbacks: Default::default(),
        };
        assert!(bad.validate().is_err());
        Ok(())
    }
}
