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
        let owner = FnName(names, names.indexed_functions().get(&self.owner).copied(), self.owner);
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
}

// A linked stamp identifies a table, not a target. Read only the exact word
// of its validated placed prefix, including for mixed host/library sites.
fn placements<'a>(index: &'a Index, site: &'a IndirectRecord, slot: DispatchSlot)
    -> impl Iterator<Item = (TableBase, Pc, bool)> + 'a {
    let evidence = &site.evidence;
    let writers = evidence.writers.iter().filter(|w| !site.writer_uses_shape_offset()
        && w.stride == 0 && w.count == Some(1) && w.parameter.is_none())
        .filter_map(move |w| Some((TableBase(slot.table(w.base)?), w.target, false)));
    let linked = evidence.linked_table.into_iter().chain(evidence.linked_exports.iter().map(|e| e.stamp.table))
        .filter_map(move |base| Some((TableBase(base), crate::dispatch::layout(&index.linked_dispatch, base)?.slot(slot.offset)?, true)));
    writers.chain(linked).filter(move |(_, target, _)| site.targets.binary_search(target).is_ok())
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
    for &function in names.indexed_functions().values() {
        let owner = function.entry;
        located.clear();
        edge_targets.clear();
        let static_target = |site: &IndirectRecord, target: Pc| match &site.evidence.derivation {
            Some(crate::TargetDerivation::Subset(targets)) => targets.binary_search(&target).is_ok(),
            _ => site.targets.binary_search(&target).is_ok(),
        };
        // Flow records the selected word on its edge, not necessarily on
        // the canonical transfer. Preserve that transfer's kind and block.
        for edge in function.calls.iter().filter(|e| is_indirect(e)) {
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
        let mut records: Vec<_> = function.indirect_sites.iter().flatten().map(|s| (Site::new(owner, s), s)).collect();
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
                for (base, target, linked) in placements(index, site, slot) {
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
    Report { locations, corroborated_dispatch: dispatch, open_dispatch_limits: open }
}

pub(super) fn write(index: &Index, names: &Names<'_>, selector: Option<Selector>, limit: usize, json: bool, out: &mut impl Write) -> io::Result<()> {
    let report = report(index, names, selector, limit);
    if json { crate::display::write_address_json(out, &report)?; return writeln!(out); }
    let functions = names.indexed_functions();
    let target_name = |target, linked| names.target(functions.get(&target).map(|f| f.name.as_str()), target, linked);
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
