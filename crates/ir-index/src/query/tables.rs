//! Located indirect transfers and dispatch-table evidence. A site's candidate
//! set is not a relation between its candidate tables and candidate targets.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};
use serde::Serialize;

use super::{FnName, Names, Selector, edge_sites, is_indirect};
use crate::{CodePtrConditions, Completeness, DispatchSlot, Index, IndirectRecord, Pc, SiteKind, SiteOrigin};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Site {
    owner: Pc,
    source: Option<Pc>,
    block: Option<u32>,
    kind: SiteKind,
}

impl Site {
    fn new(owner: Pc, site: &IndirectRecord) -> Self {
        Self { owner, source: site.source, block: site.block, kind: site.kind }
    }

    fn write(self, names: &Names<'_>, out: &mut impl Write) -> io::Result<()> {
        let owner = FnName(names, names.callee_view().get(self.owner), self.owner);
        let role = if self.kind == SiteKind::IndirectJump { "jump" } else { "caller" };
        write!(out, "    {role} {owner} at ")?;
        if let Some(pc) = self.source { write!(out, "{pc}")?; } else { write!(out, "no_pc")?; }
        if let Some(block) = self.block { write!(out, " bb{block}")?; }
        Ok(())
    }
}

#[derive(Serialize)]
struct LocatedSite {
    #[serde(flatten)]
    site: Site,
    completeness: Completeness,
    target_count: usize,
    targets: Vec<Pc>,
    #[serde(skip_serializing_if = "CodePtrConditions::is_empty")]
    conditions: CodePtrConditions,
}

#[derive(Serialize)]
struct Location {
    address: u64,
    kind: &'static str,
    site_count: usize,
    jump_sites: usize,
    target_count: usize,
    sites: Vec<LocatedSite>,
    targets: Vec<Pc>,
}

#[derive(Clone, Copy, Serialize)]
struct Witness {
    #[serde(flatten)]
    site: Site,
    target: Pc,
    linked: bool,
    #[serde(skip_serializing_if = "CodePtrConditions::is_empty")]
    conditions: CodePtrConditions,
}

#[repr(transparent)]
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
struct TableBase(u64);

#[repr(transparent)]
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
struct SlotAddress(u64);

impl TableBase {
    fn slot(self, offset: i64) -> Option<SlotAddress> { self.0.checked_add_signed(offset).map(SlotAddress) }
}

#[derive(Serialize)]
struct Slot {
    table_base: TableBase,
    slot_offset: i64,
    vptr_offset: Option<i64>,
    slot_address: SlotAddress,
    witness_count: usize,
    witnesses: Vec<Witness>,
}

#[derive(Default, Serialize)]
struct Dispatch {
    call_sites: usize,
    jump_sites: usize,
    distinct_slot_addresses: usize,
    call_slot_addresses: usize,
    jump_slot_addresses: usize,
    #[serde(flatten)]
    limits: Limits,
    unattributed_site_targets: usize,
    unattributed_call_targets: usize,
    unattributed_jump_targets: usize,
    slots: Vec<Slot>,
}

#[derive(Default, Serialize)]
struct Limits {
    installation_coalesced_sites: usize,
    placement_omitted_sites: usize,
    placement_witnesses_omitted: usize,
    scan_incomplete_sites: usize,
    target_set_incomplete_sites: usize,
}

impl Limits {
    fn record(&mut self, e: &crate::IndirectEvidence) {
        self.installation_coalesced_sites += usize::from(e.installation_witnesses_coalesced);
        self.placement_omitted_sites += usize::from(e.placement_witnesses_omitted != 0);
        self.placement_witnesses_omitted += e.placement_witnesses_omitted as usize;
        self.scan_incomplete_sites += usize::from(e.scan_incomplete);
        self.target_set_incomplete_sites += usize::from(e.target_set_incomplete);
    }

    fn write(&self, out: &mut impl Write) -> io::Result<()> {
        let sites = |n| if n == 1 { "site" } else { "sites" };
        writeln!(out, "  Installations coalesced: {} {}; placement witnesses omitted: {} across {} {}; incomplete scans: {} {}; capped target sets: {} {}",
            self.installation_coalesced_sites, sites(self.installation_coalesced_sites), self.placement_witnesses_omitted,
            self.placement_omitted_sites, sites(self.placement_omitted_sites), self.scan_incomplete_sites, sites(self.scan_incomplete_sites),
            self.target_set_incomplete_sites, sites(self.target_set_incomplete_sites))
    }
}

#[derive(Serialize)]
struct Report {
    locations: Vec<Location>,
    corroborated_dispatch: Dispatch,
    #[serde(skip_serializing_if = "Option::is_none")]
    open_dispatch_limits: Option<Limits>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    slot_candidates: Vec<SlotCandidate>,
}

// A linked stamp identifies a table, not a target. Read only the exact word
// of its validated placed prefix, including for mixed host/library sites.
fn placements<'a>(index: &'a Index, site: &'a IndirectRecord, slot: DispatchSlot)
    -> impl Iterator<Item = (TableBase, Pc, bool, Option<CodePtrConditions>, CodePtrConditions)> + 'a {
    let evidence = &site.evidence;
    let writers = evidence.writers.iter().filter(|w| !site.writer_uses_shape_offset()
        && w.stride == 0 && w.count == Some(1) && w.parameter.is_none())
        .filter_map(move |w| Some((TableBase(slot.table(w.base)?), w.target, false, Some(w.conditions), evidence.conditions)));
    let linked = evidence.linked_table.into_iter().chain(evidence.linked_exports.iter().map(|e| e.stamp.table))
        .filter_map(move |base| Some((TableBase(base), crate::dispatch::layout(&index.linked_dispatch, base)?.slot(slot.offset)?, true, None, evidence.conditions)));
    writers.chain(linked).filter(move |(_, target, _, _, _)| site.targets.binary_search(target).is_ok())
}

fn report(index: &Index, names: &Names<'_>, selector: Option<Selector>, limit: usize) -> Report {
    let range = selector.map(|s| s.bytes(&index.header.semantic_contract.memory_regions));
    let selected = |address: u64| range.as_ref().is_none_or(|r| r.contains(&u128::from(address)));
    let mut dispatch = Dispatch::default();
    let mut open = None;
    let mut slots = BTreeMap::<(TableBase, DispatchSlot), Slot>::new();
    // A word can serve both calls and jumps and have several receiver offsets.
    let mut words = BTreeMap::<SlotAddress, (bool, bool)>::new();
    type Group = (BTreeMap<Site, LocatedSite>, BTreeSet<Pc>);
    let mut locations = BTreeMap::<(u64, &'static str), Group>::new();
    let mut located = BTreeMap::new();
    let mut edge_targets = BTreeSet::new();
    let mut placed = BTreeMap::new();
    // Visit owners, transfers and targets in canonical order before capping.
    for function in names.callee_view().values() {
        let owner = function.entry;
        located.clear();
        edge_targets.clear();
        let static_target = |site: &IndirectRecord, target: Pc| match &site.evidence.derivation {
            Some(crate::TargetDerivation::Subset(targets)) => targets.binary_search(&target).is_ok(),
            _ => site.targets.binary_search(&target).is_ok(),
        };
        // Flow records the selected word on its edge, not necessarily on
        // the canonical transfer. Preserve that transfer's kind and block.
        for edge in function.joined().calls.iter().filter(|e| is_indirect(e)) {
            let Some(address) = edge.location else { continue };
            let kind = edge.kind.as_str().trim_start_matches("indirect:");
            let matches = |s: &&IndirectRecord| static_target(s, edge.target) && edge_matches_site(edge.kind, s);
            let mut candidates = edge_sites(function, edge).filter(matches);
            let Some(mut site) = candidates.next() else {
                let id = Site { owner, source: Some(edge.source), block: None, kind: SiteKind::ComputedCall };
                let completeness = if edge.kind.exhaustive() { Completeness::Exhaustive } else { Completeness::Corroborated };
                located.insert((id, address, edge.target), (kind, completeness, super::edge_abi(function, edge)));
                continue;
            };
            if candidates.next().is_some() {
                // A native jump table stands on its own in the record pass below,
                // so a Flow sibling keeps its canonical block even under boot_memory.
                let mut non_native = edge_sites(function, edge)
                    .filter(|s| matches(s) && !is_native_jump(s));
                if let Some(unique) = non_native.next() && non_native.next().is_none() {
                    site = unique;
                } else {
                    // A source PC alone cannot select a sibling block. Require
                    // one exact location; independent placements stand on their own.
                    let mut exact = edge_sites(function, edge)
                        .filter(|s| s.location == Some(address) && matches(s));
                    let Some(unique) = exact.next() else { continue };
                    if exact.next().is_some() { continue; }
                    site = unique;
                }
            }
            let id = Site::new(owner, site);
            located.insert((id, address, edge.target), (kind, site.completeness, site.evidence.conditions));
            if site.evidence.slot.is_some() && site.evidence.writers.is_empty() {
                edge_targets.insert((id, edge.target));
            }
        }
        let mut records: Vec<_> = function.joined().indirect_sites.iter().flatten().map(|s| (Site::new(owner, s), s)).collect();
        records.sort_unstable_by_key(|&(id, _)| id);
        for (id, site) in records {
            let conditions = site.evidence.conditions;
            // Sourced joins emit located edges only for their local targets,
            // not for the discovery union. An unsourced transfer or a native
            // jump table can instead have only the record's static proof;
            // non-exhaustive unsourced computed calls are not proven to draw
            // all targets from one static location, even without `derivation`.
            let unsourced_proven = site.source.is_none()
                && (site.kind != SiteKind::ComputedCall || site.completeness == Completeness::Exhaustive);
            let native_jump = site.kind == SiteKind::IndirectJump && site.origin == SiteOrigin::Table;
            if let Some(address) = site.location && selected(address) && (unsourced_proven || native_jump) {
                let kind = match site.origin {
                    SiteOrigin::Field => Some("field"), SiteOrigin::Table => Some("table"), SiteOrigin::TableRun => Some("table_run"),
                    SiteOrigin::Constant | SiteOrigin::Param | SiteOrigin::Unclassified => None,
                };
                if let Some(kind) = kind {
                    let targets = match &site.evidence.derivation {
                        Some(crate::TargetDerivation::Subset(targets)) => targets,
                        _ => &site.targets,
                    };
                    for &target in targets {
                        located.entry((id, address, target)).or_insert((kind, site.completeness, conditions));
                    }
                }
            }
            // The edge cap rejects an entire site, including every
            // placement. Such sites have no selectable address; never add
            // them to either a selected range or the corroborated counts.
            if selector.is_none() && site.completeness == Completeness::Open && site.evidence.slot.is_some()
                && !site.evidence.full_writer_inventory() {
                open.get_or_insert_with(Limits::default).record(&site.evidence);
            }
            if let Some(slot) = site.evidence.slot && site.completeness == Completeness::Corroborated {
                placed.clear();
                for (base, target, linked, _, _) in placements(index, site, slot) {
                    let Some(word) = base.slot(slot.offset) else { continue };
                    // Remove only this exact projection, never another
                    // independent location or another target at this word.
                    located.remove(&(id, word.0, target));
                    placed.entry((target, base)).or_insert((word, linked));
                }
                // A writerless Flow transfer may have only located edges.
                // These are static witnesses, not a second dispatch site.
                if placed.is_empty() && site.evidence.writers.is_empty() && site.evidence.linked_table.is_none()
                    && site.evidence.linked_exports.is_empty() && !site.targets.is_empty()
                    && site.targets.iter().all(|&target| edge_targets.contains(&(id, target))) {
                    continue;
                }
                let mut included = selector.is_none();
                let mut attributed = 0;
                let mut previous = None;
                for (&(target, base), &(word, linked)) in &placed {
                    if previous != Some(target) {
                        attributed += 1;
                        previous = Some(target);
                    }
                    if !selected(base.0) && !selected(word.0) { continue; }
                    included = true;
                    let (call, jump) = words.entry(word).or_default();
                    if site.kind == SiteKind::IndirectJump { *jump = true; } else { *call = true; }
                    let row = slots.entry((base, slot)).or_insert_with(|| Slot {
                        table_base: base, slot_offset: slot.offset, vptr_offset: slot.vptr, slot_address: word,
                        witness_count: 0, witnesses: Vec::new(),
                    });
                    row.witness_count += 1;
                    if row.witnesses.len() < limit { row.witnesses.push(Witness { site: id, target, linked, conditions }); }
                }
                if included {
                    dispatch.limits.record(&site.evidence);
                    // Count once per selected site, never once per table. A word
                    // outside the selected range still accounts for its target.
                    let missing = site.targets.len() - attributed;
                    if site.kind == SiteKind::IndirectJump {
                        dispatch.jump_sites += 1;
                        dispatch.unattributed_jump_targets += missing;
                    } else {
                        dispatch.call_sites += 1;
                        dispatch.unattributed_call_targets += missing;
                    }
                }
            }
        }
        for (&(site, address, target), &(kind, completeness, conditions)) in &located {
            if !selected(address) { continue; }
            let (sites, targets) = locations.entry((address, kind)).or_default();
            let witness = sites.entry(site).or_insert_with(|| LocatedSite {
                site, completeness, conditions, target_count: 0, targets: Vec::new(),
            });
            witness.target_count += 1;
            if witness.targets.len() < limit { witness.targets.push(target); }
            targets.insert(target);
        }
    }
    dispatch.distinct_slot_addresses = words.len();
    dispatch.call_slot_addresses = words.values().filter(|(call, _)| *call).count();
    dispatch.jump_slot_addresses = words.values().filter(|(_, jump)| *jump).count();
    dispatch.unattributed_site_targets = dispatch.unattributed_call_targets + dispatch.unattributed_jump_targets;
    dispatch.slots = slots.into_values().collect();
    let locations = locations.into_iter().map(|((address, kind), (sites, targets))| Location {
        address, kind, site_count: sites.len(), target_count: targets.len(),
        jump_sites: sites.keys().filter(|s| s.kind == SiteKind::IndirectJump).count(),
        sites: sites.into_values().take(limit).collect(), targets: targets.into_iter().take(limit).collect(),
    }).collect();
    Report { locations, corroborated_dispatch: dispatch, open_dispatch_limits: open, slot_candidates: Vec::new() }
}

/// Optional read-only image word oracle supplied by image-bound callers without
/// coupling `ir-index` to `ir-image`.
pub struct ImageWordProbe<'a> {
    pub word_bytes: u64,
    /// Returns `(encoded_word, is_immutable)` for a concrete mapped word at `addr`.
    pub read_word: &'a dyn Fn(u64) -> Option<(u64, bool)>,
    /// Returns `true` when `encoded_word` points inside an executable code span.
    pub is_code_addr: &'a dyn Fn(u64) -> bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SlotCandidateTier {
    RetainedWord,
    CorroboratedUnretained,
    RttiRunCandidate,
    NearestRttiUnproved,
}

#[derive(Clone, Debug, Serialize)]
pub struct SlotCandidate {
    pub tier: u8,
    pub kind: SlotCandidateTier,
    pub slot_address: u64,
    pub table_base: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub byte_offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub slot_index: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_name: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<ExactLabel>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub run_words: Option<usize>,
    pub label: String,
}

const MAX_RTTI_RUN_WORDS: u64 = 512;

/// Ranked 4-tier reverse lookup for a table/slot address:
/// 1. Exact retained word in `Index::slot_inventory`.
/// 2. Corroborated dispatch placement outside retained inventory.
/// 3. Matched-image RTTI base + exact displacement with bounded contiguous
///    immutable code-word run validation (table extent still not retained/proved).
/// 4. Nearest preceding RTTI label only (unproved candidate).
pub(crate) fn reverse_slot_candidates(
    index: &Index,
    names: &Names<'_>,
    slot_addr: u64,
    probe: Option<&ImageWordProbe<'_>>,
) -> Vec<SlotCandidate> {
    reverse_slot_candidates_batch(index, names, &[slot_addr], probe)
        .into_iter()
        .next()
        .unwrap_or_default()
}

pub(crate) fn reverse_slot_candidates_batch(
    index: &Index,
    names: &Names<'_>,
    slot_addrs: &[u64],
    probe: Option<&ImageWordProbe<'_>>,
) -> Vec<Vec<SlotCandidate>> {
    if slot_addrs.is_empty() {
        return Vec::new();
    }
    let step = Index::slot_word_bytes(&index.header);
    let functions = names.callee_view();
    type RetainedRow = (u64, u16, Option<i64>, Pc);
    type UnretainedRow = (u64, i64, Option<u64>, Pc);
    let wanted: BTreeSet<u64> = slot_addrs.iter().copied().collect();
    let mut retained_by_addr: BTreeMap<u64, Vec<RetainedRow>> = BTreeMap::new();
    let mut retained_keys = BTreeSet::new();
    let mut table_bases = BTreeSet::new();
    for (table, slot_index, target) in index.slot_inventory() {
        table_bases.insert(table);
        let (byte_offset, word_addr) = word_geometry(step, table, slot_index);
        if let Some(off) = byte_offset {
            retained_keys.insert((table, off, target));
        }
        if let Some(addr) = word_addr && wanted.contains(&addr) {
            retained_by_addr.entry(addr).or_default().push((table, slot_index, byte_offset, target));
        }
    }
    for linked in &index.linked_dispatch {
        table_bases.insert(linked.base);
    }
    let all_placements = collect_placements(index, names);
    let mut unretained_by_addr: BTreeMap<u64, Vec<UnretainedRow>> = BTreeMap::new();
    let mut seen_t2 = BTreeSet::new();
    for (&(table, off, target), hits) in &all_placements {
        table_bases.insert(table);
        if retained_keys.contains(&(table, off, target)) { continue; }
        let Some(word_addr) = table.checked_add_signed(off) else { continue; };
        if !wanted.contains(&word_addr) { continue; }
        if !seen_t2.insert((table, off, target)) { continue; }
        let slot_index = hits.iter().find_map(|h| h.slot_index).map(u64::from)
            .or_else(|| step.filter(|&s| s != 0 && off >= 0 && (off as u64).is_multiple_of(s)).map(|s| off as u64 / s));
        unretained_by_addr.entry(word_addr).or_default().push((table, off, slot_index, target));
    }
    let mut needed_tables = BTreeSet::new();
    for rows in retained_by_addr.values() {
        for &(table, _, _, _) in rows {
            needed_tables.insert(table);
        }
    }
    for rows in unretained_by_addr.values() {
        for &(table, _, _, _) in rows {
            needed_tables.insert(table);
        }
    }
    let mut labels_by_table: BTreeMap<u64, BTreeSet<(&str, &'static str)>> = BTreeMap::new();
    if !needed_tables.is_empty() {
        for obj in &index.objects {
            if needed_tables.contains(&obj.base) {
                let prov = obj.provenance.map_or("object", crate::ObjectProvenance::label);
                labels_by_table
                    .entry(obj.base)
                    .or_default()
                    .insert((obj.name.as_str(), prov));
            }
        }
    }
    let table_labels = |table: u64| -> Vec<ExactLabel> {
        let mut labels: BTreeSet<(&str, &'static str)> = labels_by_table.get(&table).cloned().unwrap_or_default();
        if let Some(note) = names.sidecar.and_then(|o| o.global(table))
            && let Some(name) = &note.name
        {
            labels.insert((name.value.as_str(), "overlay"));
        }
        labels
            .into_iter()
            .map(|(name, provenance)| ExactLabel { name: name.to_owned(), provenance })
            .collect()
    };
    let mut rtti_anchors: Vec<&crate::ObjectName> = index.objects.iter()
        .filter(|o| o.provenance == Some(crate::ObjectProvenance::Rtti))
        .collect();
    rtti_anchors.sort_unstable_by_key(|o| o.base);
    let rtti_bases: BTreeSet<u64> = rtti_anchors.iter().map(|o| o.base).collect();

    slot_addrs.iter().copied().map(|slot_addr| {
        let mut out = Vec::new();
        if let Some(rows) = retained_by_addr.get(&slot_addr) {
            for &(table, slot_index, byte_offset, target) in rows {
                let labels = table_labels(table);
                let target_name = functions.get(target).map(|f| f.name.clone());
                let off_text = byte_offset.map_or_else(String::new, |o| format!(" +{o:#x}"));
                out.push(SlotCandidate {
                    tier: 1,
                    kind: SlotCandidateTier::RetainedWord,
                    slot_address: slot_addr,
                    table_base: table,
                    byte_offset,
                    slot_index: Some(u64::from(slot_index)),
                    target: Some(target),
                    target_name,
                    labels,
                    run_words: None,
                    label: format!("retained slot word: {table:#x}{off_text}, slot {slot_index}"),
                });
            }
        }
        if let Some(rows) = unretained_by_addr.get(&slot_addr) {
            for &(table, off, slot_index, target) in rows {
                let labels = table_labels(table);
                let target_name = functions.get(target).map(|f| f.name.clone());
                out.push(SlotCandidate {
                    tier: 2,
                    kind: SlotCandidateTier::CorroboratedUnretained,
                    slot_address: slot_addr,
                    table_base: table,
                    byte_offset: Some(off),
                    slot_index,
                    target: Some(target),
                    target_name,
                    labels,
                    run_words: None,
                    label: format!("corroborated placement (outside retained inventory): {table:#x} ({})", crate::display::Offset(i128::from(off))),
                });
            }
        }
        let anchor_pos = rtti_anchors.partition_point(|o| o.base <= slot_addr);
        if let Some(&anchor) = anchor_pos.checked_sub(1).and_then(|i| rtti_anchors.get(i)) {
            let word_bytes = probe.map(|p| p.word_bytes).or(step).filter(|&s| s != 0);
            let delta = slot_addr - anchor.base;
            let slot_index = word_bytes.filter(|&s| delta.is_multiple_of(s)).map(|s| delta / s);
            let byte_offset = i64::try_from(delta).ok();
            let competing = anchor.base.checked_add(1)
                .filter(|&start| start <= slot_addr)
                .is_some_and(|start| table_bases.range(start..=slot_addr).next().is_some());
            let anchor_label = ExactLabel { name: anchor.name.clone(), provenance: "RTTI" };
            let clean_name = crate::display::text_token(&anchor.name);
            let mut emitted_t3 = false;
            if let (Some(probe), Some(s), Some(idx)) = (probe, word_bytes, slot_index)
                && !competing
                && idx < MAX_RTTI_RUN_WORDS
                && (probe.read_word)(slot_addr).is_some_and(|(w, imm)| imm && (probe.is_code_addr)(w))
            {
                let run_ok = (0..=idx).all(|k| {
                    k.checked_mul(s)
                        .and_then(|off| anchor.base.checked_add(off))
                        .and_then(|a| (probe.read_word)(a))
                        .is_some_and(|(w, imm)| imm && (probe.is_code_addr)(w))
                });
                if run_ok {
                    let mut run_words = (idx + 1) as usize;
                    let mut k = idx + 1;
                    while k < MAX_RTTI_RUN_WORDS {
                        let Some(addr) = k.checked_mul(s).and_then(|off| anchor.base.checked_add(off)) else { break; };
                        if table_bases.contains(&addr) || rtti_bases.contains(&addr) {
                            break;
                        }
                        if (probe.read_word)(addr).is_some_and(|(w, imm)| imm && (probe.is_code_addr)(w)) {
                            run_words += 1;
                            k += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(SlotCandidate {
                        tier: 3,
                        kind: SlotCandidateTier::RttiRunCandidate,
                        slot_address: slot_addr,
                        table_base: anchor.base,
                        byte_offset,
                        slot_index: Some(idx),
                        target: None,
                        target_name: None,
                        labels: vec![anchor_label.clone()],
                        run_words: Some(run_words),
                        label: format!(
                            "candidate: {clean_name} [RTTI] +{delta:#x}, slot {idx}; exact immutable image word; table extent not retained/proved"
                        ),
                    });
                    emitted_t3 = true;
                }
            }
            if !emitted_t3 {
                let slot_text = slot_index.map_or_else(String::new, |idx| format!(", slot {idx}"));
                let reason = if probe.is_none() {
                    "pass matched image to verify immutable words"
                } else if competing {
                    "competing table anchor intervenes"
                } else {
                    "unverified run"
                };
                out.push(SlotCandidate {
                    tier: 4,
                    kind: SlotCandidateTier::NearestRttiUnproved,
                    slot_address: slot_addr,
                    table_base: anchor.base,
                    byte_offset,
                    slot_index,
                    target: None,
                    target_name: None,
                    labels: vec![anchor_label],
                    run_words: None,
                    label: format!(
                        "unproved candidate: {clean_name} [RTTI] +{delta:#x}{slot_text}; nearest preceding RTTI label only ({reason}); table extent not retained/proved"
                    ),
                });
            }
        }
        out
    }).collect()
}

pub(super) fn write(
    index: &Index,
    names: &Names<'_>,
    selector: Option<Selector>,
    limit: usize,
    probe: Option<&ImageWordProbe<'_>>,
    json: bool,
    out: &mut impl Write,
) -> io::Result<()> {
    let mut report = report(index, names, selector, limit);
    if let Some(Selector::Address(slot_addr) | Selector::Human(slot_addr, _)) = selector {
        report.slot_candidates = reverse_slot_candidates(index, names, slot_addr, probe);
    }
    if json { crate::display::write_address_json(out, &report)?; return writeln!(out); }
    let functions = names.callee_view();
    let target_name = |target, linked| names.target(functions.get(target).map(|f| f.name.as_str()), target, linked);
    let plural = |count| if count == 1 { "" } else { "s" };
    writeln!(out, "Indirect-call locations: {} (completeness is per site, not per location)", report.locations.len())?;
    for row in report.locations {
        let (sites, targets) = (row.site_count, row.target_count);
        let role = if row.jump_sites == 0 { "call" } else { "transfer" };
        write!(out, "  {} {}: {sites} {role} site{}, {targets} target{}",
            names.object_labels().address(row.address), row.kind, plural(sites), plural(targets))?;
        if row.jump_sites != 0 { write!(out, " ({} calls, {} indirect jumps)", sites - row.jump_sites, row.jump_sites)?; }
        writeln!(out)?;
        for witness in row.sites {
            witness.site.write(names, out)?;
            write!(out, " {:?} targets={}", witness.completeness, witness.target_count)?;
            for target in witness.targets { write!(out, " {target}")?; }
            if witness.target_count > limit { write!(out, " …")?; }
            if !witness.conditions.is_empty() { write!(out, " [{}]", witness.conditions)?; }
            writeln!(out)?;
        }
        for target in row.targets { writeln!(out, "    target {}", target_name(target, row.kind == "linked_library"))?; }
        let (sites, targets) = (sites.saturating_sub(limit), targets.saturating_sub(limit));
        if limit != 0 && (sites != 0 || targets != 0) {
            write!(out, "    … ")?;
            if sites != 0 { write!(out, "{sites} {role} site{}", plural(sites))?; }
            if sites != 0 && targets != 0 { write!(out, " and ")?; }
            if targets != 0 { write!(out, "{targets} target{}", plural(targets))?; }
            writeln!(out, " omitted (use --all-witnesses)")?;
        }
    }
    if let Some(open) = report.open_dispatch_limits {
        writeln!(out, "Open dispatch limits (no attributed slot address):")?;
        open.write(out)?;
    }
    let d = report.corroborated_dispatch;
    writeln!(out, "Corroborated dispatch slots: {} groups, {} distinct slot addresses (not exhaustive)", d.slots.len(), d.distinct_slot_addresses)?;
    writeln!(out, "  Selected sites: {} calls, {} indirect jumps; {} unattributed site-target pairs",
        d.call_sites, d.jump_sites, d.unattributed_site_targets)?;
    d.limits.write(out)?;
    writeln!(out, "  Calls: {} slot addresses, {} unattributed pairs; jumps: {} slot addresses, {} unattributed pairs",
        d.call_slot_addresses, d.unattributed_call_targets, d.jump_slot_addresses, d.unattributed_jump_targets)?;
    for row in d.slots {
        let slot = DispatchSlot { offset: row.slot_offset, vptr: row.vptr_offset };
        let linked = crate::dispatch::layout(&index.linked_dispatch, row.table_base.0).is_some();
        writeln!(out, "  table={} {slot} word={} witnesses={}", names.address(row.table_base.0, linked),
            names.address(row.slot_address.0, linked), row.witness_count)?;
        for witness in row.witnesses {
            witness.site.write(names, out)?;
            write!(out, " -> {} ({})", target_name(witness.target, linked), if witness.linked { "linked table" } else { "writer" })?;
            if !witness.conditions.is_empty() { write!(out, " [{}]", witness.conditions)?; }
            writeln!(out)?;
        }
        if limit != 0 && row.witness_count > limit {
            writeln!(out, "    … {} omitted (use --all-witnesses)", row.witness_count - limit)?;
        }
    }
    if !report.slot_candidates.is_empty() {
        writeln!(out, "Reverse slot candidates (ranked tiers; unretained RTTI candidates do not prove table extent):")?;
        for cand in &report.slot_candidates {
            writeln!(out, "  [tier {}] {}", cand.tier, cand.label)?;
        }
    }
    Ok(())
}

fn is_native_jump(site: &IndirectRecord) -> bool {
    site.kind == SiteKind::IndirectJump && site.origin == SiteOrigin::Table
}

fn edge_matches_site(kind: crate::EdgeKind, site: &IndirectRecord) -> bool {
    use crate::EdgeKind;
    if is_native_jump(site) {
        return matches!(kind, EdgeKind::IndirectTable)
            || (site.evidence.boot_memory.is_some() && matches!(kind, EdgeKind::IndirectTableRun));
    }
    true
}

/// Exact-base-only label for a table address point. Never assigns a nearest
/// preceding zero-sized RTTI label to subsequent words.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct ExactLabel {
    pub name: String,
    pub provenance: &'static str,
}

pub(super) fn write_table_coord(
    out: &mut impl Write,
    names: &Names<'_>,
    table: u64,
    linked: bool,
    labels: &[ExactLabel],
) -> io::Result<()> {
    if linked && let Some(link) = crate::display::linked_address(names.contract, table) {
        write!(out, "{link}")?;
    } else {
        write!(out, "{table:#x}")?;
    }
    write_exact_labels(out, labels)
}

pub(super) fn write_exact_labels(
    out: &mut impl Write,
    labels: &[ExactLabel],
) -> io::Result<()> {
    for label in labels {
        write!(out, " {} [{}]", crate::display::text_token(&label.name), label.provenance)?;
    }
    Ok(())
}

pub(super) fn exact_table_labels(index: &Index, names: &Names<'_>, base: u64) -> Vec<ExactLabel> {
    let mut labels = BTreeSet::new();
    for obj in index.objects.iter().filter(|o| o.base == base) {
        let prov = obj.provenance.map_or("object", crate::ObjectProvenance::label);
        labels.insert(ExactLabel { name: obj.name.clone(), provenance: prov });
    }
    if let Some(note) = names.sidecar.and_then(|o| o.global(base))
        && let Some(name) = &note.name
    {
        labels.insert(ExactLabel {
            name: name.value.clone(),
            provenance: "overlay",
        });
    }
    labels.into_iter().collect()
}

/// Relation 1: retained immutable word claim from `Index::slot_inventory`.
#[derive(Clone, Debug, Serialize)]
pub(super) struct TableWord {
    pub(super) table: u64,
    pub(super) slot_index: u16,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) byte_offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) word_addr: Option<u64>,
    pub(super) target: Pc,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) target_name: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub(super) labels: Vec<ExactLabel>,
}

/// Relation 2: corroborated site-to-(table, slot, target) placement witness
/// reusing `placements()` so candidate tables and targets are never cross-producted.
#[derive(Clone, Debug, Serialize)]
pub(super) struct DispatchPlacement {
    pub(super) owner: Pc,
    pub(super) owner_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) source: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) block: Option<u32>,
    pub(super) kind: SiteKind,
    pub(super) table: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) slot_index: Option<u16>,
    pub(super) slot_offset: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) vptr_offset: Option<i64>,
    pub(super) target: Pc,
    pub(super) linked: bool,
    #[serde(skip_serializing_if = "CodePtrConditions::is_empty")]
    pub(super) writer_conditions: CodePtrConditions,
    #[serde(skip_serializing_if = "CodePtrConditions::is_empty")]
    pub(super) site_conditions: CodePtrConditions,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) boot_memory: Option<crate::BootMemory>,
}

/// Relation 3: compatible open dispatch shape (NOT proof of a call edge).
#[derive(Clone, Debug, Serialize)]
pub(super) struct OpenSlotSite {
    pub(super) owner: Pc,
    pub(super) owner_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) source: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) block: Option<u32>,
    pub(super) kind: SiteKind,
    pub(super) slot_offset: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) vptr_offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(super) reason: Option<crate::IndirectReason>,
}

pub(super) struct FunctionSlotNav {
    pub(super) table_memberships: Vec<TableWord>,
    pub(super) corroborated_placements: Vec<DispatchPlacement>,
    pub(super) compatible_open_sites: Vec<OpenSlotSite>,
    pub(super) omitted_open_sites: usize,
}

fn word_geometry(step: Option<u64>, table: u64, slot_index: u16) -> (Option<i64>, Option<u64>) {
    let Some(bytes) = step else { return (None, None) };
    let off = u64::from(slot_index).checked_mul(bytes);
    (
        off.and_then(|o| i64::try_from(o).ok()),
        off.and_then(|o| table.checked_add(o)),
    )
}

fn collect_placements(index: &Index, names: &Names<'_>) -> BTreeMap<(u64, i64, Pc), Vec<DispatchPlacement>> {
    let mut out = BTreeMap::<(u64, i64, Pc), Vec<DispatchPlacement>>::new();
    let step = Index::slot_word_bytes(&index.header);
    let inventory_indices: BTreeMap<(u64, i64, Pc), u16> = index.slot_inventory().into_iter()
        .filter_map(|(table, idx, target)| {
            let (Some(off), _) = word_geometry(step, table, idx) else { return None };
            Some(((table, off, target), idx))
        })
        .collect();
    let functions = names.callee_view();
    for function in functions.values() {
        let owner = function.entry;
        let owner_name = function.name.clone();
        for site in function.joined().indirect_sites.iter().flatten() {
            let Some(slot) = site.evidence.slot else { continue };
            if site.completeness != Completeness::Corroborated { continue; }
            let mut seen = BTreeSet::new();
            for (base, target, linked, writer_conditions, site_conditions) in placements(index, site, slot) {
                if !seen.insert((base.0, target)) { continue; }
                let slot_index = if linked {
                    crate::dispatch::layout(&index.linked_dispatch, base.0).and_then(|t| {
                        let word_bytes = u64::from(t.bits / 8);
                        if word_bytes == 0 { return None; }
                        u64::try_from(slot.offset).ok()
                            .filter(|off| off.is_multiple_of(word_bytes))
                            .and_then(|off| u16::try_from(off / word_bytes).ok())
                    })
                } else {
                    inventory_indices.get(&(base.0, slot.offset, target)).copied()
                };
                out.entry((base.0, slot.offset, target)).or_default().push(DispatchPlacement {
                    owner,
                    owner_name: owner_name.clone(),
                    source: site.source,
                    block: site.block,
                    kind: site.kind,
                    table: base.0,
                    slot_index,
                    slot_offset: slot.offset,
                    vptr_offset: slot.vptr,
                    target,
                    linked,
                    writer_conditions: writer_conditions.unwrap_or_default(),
                    site_conditions,
                    boot_memory: site.evidence.boot_memory,
                });
            }
        }
    }
    for list in out.values_mut() {
        list.sort_unstable_by_key(|p| (p.table, p.slot_offset, p.owner, p.source, p.block, p.kind, p.target, p.linked));
    }
    out
}

pub(super) fn function_slot_nav(
    index: &Index,
    names: &Names<'_>,
    target: Option<Pc>,
    addr: u64,
    open_limit: usize,
    include_open: bool,
) -> Option<FunctionSlotNav> {
    let step = Index::slot_word_bytes(&index.header);
    let functions = names.callee_view();
    let matches_target = |pc: Pc| target.map_or(pc.1 == addr, |want| pc == want);
    let mut table_memberships = Vec::new();
    let mut byte_offsets = BTreeSet::new();
    let mut has_match = target.is_some();
    for (table, slot_index, word_target) in index.slot_inventory() {
        if !matches_target(word_target) { continue; }
        has_match = true;
        let (byte_offset, word_addr) = word_geometry(step, table, slot_index);
        if let Some(off) = byte_offset {
            byte_offsets.insert(off);
        }
        table_memberships.push(TableWord {
            table,
            slot_index,
            byte_offset,
            word_addr,
            target: word_target,
            target_name: functions.get(word_target).map(|f| f.name.clone()),
            labels: exact_table_labels(index, names, table),
        });
    }
    let all_placements = collect_placements(index, names);
    let mut corroborated_placements = Vec::new();
    for (&(_, _, placed_target), hits) in &all_placements {
        if !matches_target(placed_target) { continue; }
        has_match = true;
        for hit in hits {
            byte_offsets.insert(hit.slot_offset);
            corroborated_placements.push(hit.clone());
        }
    }
    if !has_match {
        return None;
    }
    corroborated_placements.sort_unstable_by_key(|p| (p.table, p.slot_offset, p.owner, p.source, p.block, p.kind, p.target, p.linked));

    let mut compatible_open_sites = Vec::new();
    let mut omitted_open_sites = 0;
    if include_open && !byte_offsets.is_empty() {
        let mut candidates = Vec::new();
        for function in functions.values() {
            for site in function.joined().indirect_sites.iter().flatten() {
                if site.completeness != Completeness::Open { continue; }
                let Some(slot) = site.evidence.slot else { continue };
                if !byte_offsets.contains(&slot.offset) { continue; }
                candidates.push(OpenSlotSite {
                    owner: function.entry,
                    owner_name: function.name.clone(),
                    source: site.source,
                    block: site.block,
                    kind: site.kind,
                    slot_offset: slot.offset,
                    vptr_offset: slot.vptr,
                    reason: site.reason,
                });
            }
        }
        candidates.sort_unstable_by_key(|s| (s.owner, s.block, s.source, s.kind, s.slot_offset, s.vptr_offset, s.reason));
        omitted_open_sites = candidates.len().saturating_sub(open_limit);
        candidates.truncate(open_limit);
        compatible_open_sites = candidates;
    }
    if table_memberships.is_empty() && corroborated_placements.is_empty() && compatible_open_sites.is_empty() && omitted_open_sites == 0 {
        return None;
    }
    Some(FunctionSlotNav {
        table_memberships,
        corroborated_placements,
        compatible_open_sites,
        omitted_open_sites,
    })
}

#[derive(Serialize)]
struct TableEntryRow {
    #[serde(flatten)]
    word: TableWord,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    placements: Vec<DispatchPlacement>,
    #[serde(skip_serializing_if = "crate::is_zero")]
    omitted_placements: usize,
}

#[derive(Serialize)]
struct UnretainedTablePlacement {
    #[serde(flatten)]
    placement: DispatchPlacement,
    #[serde(skip_serializing_if = "Option::is_none")]
    word_addr: Option<u64>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    labels: Vec<ExactLabel>,
}

#[derive(Serialize)]
struct TableEntriesReport {
    query: &'static str,
    selector: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    word_bytes: Option<u64>,
    total_entries: usize,
    result_offset: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_offset: Option<usize>,
    omitted_entries: usize,
    truncated_presentation: bool,
    inventory_note: &'static str,
    entries: Vec<TableEntryRow>,
    #[serde(skip_serializing_if = "crate::is_zero")]
    total_unretained_placements: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    unretained_next_offset: Option<usize>,
    #[serde(skip_serializing_if = "crate::is_zero")]
    omitted_unretained_placements: usize,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    unretained_placements: Vec<UnretainedTablePlacement>,
}

pub(super) fn write_entries(
    index: &Index,
    names: &Names<'_>,
    selector_text: &str,
    selector: Selector,
    opts: super::WitnessOptions,
    json: bool,
    out: &mut impl Write,
) -> io::Result<()> {
    let range = selector.bytes(&index.header.semantic_contract.memory_regions);
    let step = Index::slot_word_bytes(&index.header);
    let functions = names.callee_view();
    let all_placements = collect_placements(index, names);
    let placement_cap = opts.cap(3);
    let result_offset = opts.result_offset.unwrap_or(0);
    let matches_selector = |table: u64, word_addr: Option<u64>| match selector {
        Selector::Address(base) | Selector::Human(base, _) => table == base,
        Selector::Symbol(extent) if extent.1 == 0 => table == extent.0,
        Selector::Range(..) | Selector::Symbol(_) | Selector::Hardware(_) => {
            range.contains(&u128::from(table))
                || word_addr.is_some_and(|w| range.contains(&u128::from(w)))
        }
    };
    let mut rows = Vec::new();
    let mut retained_keys = BTreeSet::new();
    for (table, slot_index, target) in index.slot_inventory() {
        let (byte_offset, word_addr) = word_geometry(step, table, slot_index);
        if let Some(off) = byte_offset {
            retained_keys.insert((table, off, target));
        }
        if !matches_selector(table, word_addr) { continue; }
        let hits = byte_offset
            .and_then(|off| all_placements.get(&(table, off, target)))
            .cloned()
            .unwrap_or_default();
        let total_hits = hits.len();
        let placements: Vec<_> = hits.into_iter().take(placement_cap).collect();
        let omitted_placements = total_hits.saturating_sub(placements.len());
        rows.push(TableEntryRow {
            word: TableWord {
                table,
                slot_index,
                byte_offset,
                word_addr,
                target,
                target_name: functions.get(target).map(|f| f.name.clone()),
                labels: exact_table_labels(index, names, table),
            },
            placements,
            omitted_placements,
        });
    }
    let unretained_limit = opts.result_limit.unwrap_or(if json { 100 } else { 20 });
    let mut total_unretained_placements = 0usize;
    let mut unretained_placements = Vec::new();
    let mut cached_labels: Option<(u64, Vec<ExactLabel>)> = None;
    for (&(table, off, target), hits) in &all_placements {
        if retained_keys.contains(&(table, off, target)) { continue; }
        let word_addr = table.checked_add_signed(off);
        if !matches_selector(table, word_addr) { continue; }
        let group_start = total_unretained_placements;
        total_unretained_placements = total_unretained_placements.saturating_add(hits.len());
        if unretained_placements.len() >= unretained_limit { continue; }
        let skip = result_offset.saturating_sub(group_start);
        if skip >= hits.len() { continue; }
        let take = unretained_limit.saturating_sub(unretained_placements.len());
        let labels = match &cached_labels {
            Some((prev, labels)) if *prev == table => labels,
            _ => {
                let fresh = exact_table_labels(index, names, table);
                &cached_labels.insert((table, fresh)).1
            }
        };
        for placement in hits.iter().skip(skip).take(take) {
            unretained_placements.push(UnretainedTablePlacement {
                placement: placement.clone(),
                word_addr,
                labels: labels.clone(),
            });
        }
    }
    let unretained_end = result_offset.saturating_add(unretained_placements.len());
    let unretained_next_offset = (unretained_limit != 0 && unretained_end < total_unretained_placements)
        .then_some(unretained_end);
    let omitted_unretained_placements = total_unretained_placements.saturating_sub(unretained_placements.len());

    let total_entries = rows.len();
    let limit = if json { Some(opts.result_limit.unwrap_or(100)) } else { opts.result_limit };
    let mut entries = if result_offset >= total_entries {
        Vec::new()
    } else {
        let mut sliced = rows.split_off(result_offset);
        if let Some(cap) = limit { sliced.truncate(cap); }
        sliced
    };
    let end = result_offset.saturating_add(entries.len());
    let next_offset = (limit != Some(0) && end < total_entries).then_some(end);
    let omitted_entries = total_entries.saturating_sub(entries.len());
    let nested_omitted = entries.iter().any(|r| r.omitted_placements != 0);
    let truncated_presentation = end < total_entries || nested_omitted || omitted_unretained_placements != 0;
    let inventory_note = "Retained immutable dispatch-slot inventory only (bounded: max 512 words per archived prefix, max 64 memberships per method). Missing entries do not prove absence; use `search-image --pointer` to scan raw image words. RTTI/symbol labels attach strictly to exact matching table bases.";
    if json {
        let report = TableEntriesReport {
            query: "table-entries",
            selector: selector_text.to_owned(),
            word_bytes: step,
            total_entries,
            result_offset,
            limit,
            next_offset,
            omitted_entries,
            truncated_presentation,
            inventory_note,
            entries,
            total_unretained_placements,
            unretained_next_offset,
            omitted_unretained_placements,
            unretained_placements,
        };
        crate::display::write_address_json(out, &report)?;
        return writeln!(out);
    }
    writeln!(out, "Table entries for {selector_text:?} ({total_entries} retained word(s)):")?;
    writeln!(out, "  Note: {inventory_note}")?;
    let mut last_table = None;
    for row in entries.drain(..) {
        let w = &row.word;
        if last_table != Some(w.table) {
            last_table = Some(w.table);
            let linked = crate::dispatch::layout(&index.linked_dispatch, w.table).is_some();
            write!(out, "  Table ")?;
            write_table_coord(out, names, w.table, linked, &w.labels)?;
            writeln!(out)?;
        }
        let target_label = FnName(names, functions.get(w.target), w.target);
        write!(out, "    slot[{}]", w.slot_index)?;
        if let Some(off) = w.byte_offset { write!(out, " (+{off:#x})")?; }
        if let Some(addr) = w.word_addr { write!(out, " word={addr:#x}")?; }
        writeln!(out, " -> {target_label}")?;
        for p in &row.placements {
            let owner = FnName(names, functions.get(p.owner), p.owner);
            let src = p.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
            write!(out, "      corroborated placement: {owner} at {src}")?;
            if let Some(bb) = p.block { write!(out, " bb{bb}")?; }
            write!(out, " ({})", if p.linked { "linked table" } else { "writer" })?;
            if !p.writer_conditions.is_empty() { write!(out, " [writer: {}]", p.writer_conditions)?; }
            if !p.site_conditions.is_empty() { write!(out, " [site: {}]", p.site_conditions)?; }
            if let Some(boot) = p.boot_memory { write!(out, " [boot_memory={boot:?}]")?; }
            writeln!(out)?;
        }
        if row.omitted_placements != 0 {
            writeln!(out, "      … {} placement(s) omitted (use --all-witnesses)", row.omitted_placements)?;
        }
    }
    if omitted_entries != 0 {
        writeln!(out, "  … {omitted_entries} table entry(ies) omitted (adjust --limit / --result-offset)")?;
    }
    if !unretained_placements.is_empty() || omitted_unretained_placements != 0 {
        writeln!(out, "  Corroborated dispatch placements outside retained slot inventory ({total_unretained_placements} witness(es); NOT retained immutable table words — run --indirect-tables or search-image --pointer):")?;
        let mut last_unretained = None;
        for row in &unretained_placements {
            let p = &row.placement;
            if last_unretained != Some(p.table) {
                last_unretained = Some(p.table);
                write!(out, "    Table ")?;
                write_table_coord(out, names, p.table, p.linked, &row.labels)?;
                writeln!(out)?;
            }
            let target_label = FnName(names, functions.get(p.target), p.target);
            let owner = FnName(names, functions.get(p.owner), p.owner);
            let src = p.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
            write!(out, "      slot ({})", crate::display::Offset(p.slot_offset.into()))?;
            if let Some(addr) = row.word_addr { write!(out, " word={addr:#x}")?; }
            write!(out, " -> {target_label} via {owner} at {src}")?;
            if let Some(bb) = p.block { write!(out, " bb{bb}")?; }
            write!(out, " ({})", if p.linked { "linked table" } else { "writer" })?;
            if !p.writer_conditions.is_empty() { write!(out, " [writer: {}]", p.writer_conditions)?; }
            if !p.site_conditions.is_empty() { write!(out, " [site: {}]", p.site_conditions)?; }
            if let Some(boot) = p.boot_memory { write!(out, " [boot_memory={boot:?}]")?; }
            writeln!(out)?;
        }
        if omitted_unretained_placements != 0 {
            writeln!(out, "    … {omitted_unretained_placements} unretained placement(s) omitted (adjust --limit / --result-offset)")?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Header, ObjectName, ObjectProvenance, PublishedSummary, SemanticContract};

    #[test]
    fn reverse_slot_candidates_rank_all_four_tiers() {
        let mut caller = PublishedSummary::fixture();
        caller.edit_identity().entry = Pc(0, 0x4000);
        let mut site = IndirectRecord {
            source: Some(Pc(0, 0x4010)),
            block: Some(0),
            kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field,
            completeness: Completeness::Corroborated,
            location: None,
            reason: None,
            targets: vec![Pc(0, 0x5000)],
            evidence: crate::IndirectEvidence::default(),
        };
        site.evidence.slot = Some(DispatchSlot { offset: 0x10, vptr: Some(0) });
        site.evidence.writers.push(crate::FieldWriter {
            function: Pc(0, 0x4000),
            source: Some(Pc(0, 0x4010)),
            block: 0,
            instruction: 0,
            base: 0x9010,
            stride: 0,
            count: Some(1),
            target: Pc(0, 0x5000),
            parameter: None,
            conditions: CodePtrConditions::default(),
        });
        caller.edit_joined().indirect_sites = Some(vec![site]);

        let mut target_fn = PublishedSummary::fixture();
        target_fn.edit_identity().entry = Pc(0, 0x5000);
        target_fn.edit_joined().method_slots.push((0x9000, 0));
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"e".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![caller, target_fn],
            objects: vec![
                ObjectName { base: 0x9000, size: 0, name: "PlayLayer".into(), provenance: Some(ObjectProvenance::Rtti) },
            ],
            ..Index::default()
        };
        let names = index.query_names(None, None);

        let read_all_code = |addr: u64| matches!(addr, 0x9000 | 0x9008 | 0x9010 | 0x9018).then_some((0x5000, true));
        let is_code = |w: u64| w == 0x5000;
        let probe = ImageWordProbe { word_bytes: 8, read_word: &read_all_code, is_code_addr: &is_code };

        // Slot 0 (0x9000): Tier 1 retained word + Tier 3 RTTI candidate (ranked strictly 1 then 3).
        let t1 = reverse_slot_candidates(&index, &names, 0x9000, Some(&probe));
        assert_eq!(t1.iter().map(|c| c.tier).collect::<Vec<_>>(), vec![1, 3], "{t1:?}");
        assert_eq!(t1[0].kind, SlotCandidateTier::RetainedWord);
        assert!(t1[1].label.contains("table extent not retained/proved"), "{t1:?}");

        // Slot 2 (0x9010): Tier 2 corroborated unretained + Tier 3 RTTI run candidate.
        let t2 = reverse_slot_candidates(&index, &names, 0x9010, Some(&probe));
        assert_eq!(t2.iter().map(|c| c.tier).collect::<Vec<_>>(), vec![2, 3], "{t2:?}");
        assert_eq!(t2[0].kind, SlotCandidateTier::CorroboratedUnretained);
        assert!(t2[1].label.contains("PlayLayer [RTTI] +0x10, slot 2"), "{t2:?}");
        assert_eq!(t2[1].run_words, Some(4));

        // Without image probe: Tier 2 falls back to Tier 4 (unproved nearest RTTI label).
        let no_probe = reverse_slot_candidates(&index, &names, 0x9010, None);
        assert_eq!(no_probe.iter().map(|c| c.tier).collect::<Vec<_>>(), vec![2, 4], "{no_probe:?}");
        assert_eq!(no_probe[1].kind, SlotCandidateTier::NearestRttiUnproved);

        // Hole at 0x9008 prevents Tier 3 promotion for 0x9010, emitting Tier 4 instead.
        let read_hole = |addr: u64| matches!(addr, 0x9000 | 0x9010).then_some((0x5000, true));
        let hole_probe = ImageWordProbe { word_bytes: 8, read_word: &read_hole, is_code_addr: &is_code };
        let with_hole = reverse_slot_candidates(&index, &names, 0x9010, Some(&hole_probe));
        assert_eq!(with_hole.iter().map(|c| c.tier).collect::<Vec<_>>(), vec![2, 4], "{with_hole:?}");
    }
}
