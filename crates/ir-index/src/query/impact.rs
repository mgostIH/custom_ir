//! Revision impact is a dependency query on the *base* snapshot, not an
//! equivalence proof or permission to replay any particular cached summary.
use super::{LiteralJoinIndex, ReferencePoint};
use crate::{Completeness, GlobalSpan, Index, ObjectName, Pc, PublishedSummary, SiteKind};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

// A PatchEdit has a checked, representable exclusive end. The query also
// accepts raw spans, but never silently treats a wrapped edit as empty.
type Edit = (u64, u64, bool);
type Scope = (Pc, u64, u64);
type Hits<'a> = BTreeMap<Pc, BTreeSet<Witness<'a>>>;
const STRIDED_WORK: usize = 1 << 20;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Function<'a> {
    entry: Pc,
    name: &'a str,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Witness<'a> {
    edit_addr: u64,
    ref_kind: &'static str,
    address: u64,
    source_pc: Option<Pc>,
    object: Option<&'a ObjectName>,
}

#[derive(Serialize)]
struct Hit<'a> {
    #[serde(flatten)]
    function: Function<'a>,
    witnesses: BTreeSet<Witness<'a>>,
}

#[derive(Serialize)]
struct Dependency<'a> {
    #[serde(flatten)]
    function: Function<'a>,
    via: BTreeSet<Pc>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    witnesses: BTreeSet<Witness<'a>>,
}

#[derive(Default, Serialize)]
struct Widening<'a> {
    reason: &'static str,
    functions: BTreeSet<Function<'a>>,
    edit_addrs: BTreeSet<u64>,
    all_components: bool,
}

#[derive(Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct NewCall {
    caller: Pc,
    target: Pc,
    indexed: bool,
}

/// Components are ordered by their first entry, members by (context, PC).
/// An affected component need not itself have changed: its live types may
/// be needed by a caller being reanalyzed.
#[derive(Serialize)]
pub struct PatchImpact<'a> {
    scope: &'static str,
    directly_patched_functions: Vec<Hit<'a>>,
    data_reader_functions: Vec<Hit<'a>>,
    evidence_dependents: Vec<Dependency<'a>>,
    transitive_callers: Vec<Dependency<'a>>,
    added_calls: BTreeSet<NewCall>,
    reuse_cone_sccs: Vec<Vec<Function<'a>>>,
    conservative_widening: Vec<Widening<'a>>,
    unaffected_components: Vec<Vec<Function<'a>>>,
    completeness: &'static str,
    recommended_commands: Vec<&'static str>,
}

#[derive(Default)]
struct Seeds<'a> {
    direct: Hits<'a>,
    readers: Hits<'a>,
    tables: Hits<'a>,
    widening: BTreeMap<&'static str, Widening<'a>>,
}

impl<'a> Seeds<'a> {
    fn widen(&mut self, reason: &'static str) -> &mut Widening<'a> {
        self.widening.entry(reason).or_insert_with(|| Widening { reason, ..Default::default() })
    }

    fn unbounded(&mut self, reason: &'static str, addr: u64) {
        let gap = self.widen(reason);
        gap.all_components = true;
        gap.edit_addrs.insert(addr);
    }

    fn check_summary(&mut self, row: &'a PublishedSummary) {
        let local = row.local();
        let machine = row.machine();
        let effects = &machine.effects;
        let joined = row.joined();
        let opaque_read = joined.transitive_globals.reads.last() == Some(&GlobalSpan::UnknownGlobal)
            || joined.direct_globals.reads.last() == Some(&GlobalSpan::UnknownGlobal);
        let cell = local.accesses.iter().any(|a| a.cell) || local.delegated_accesses.iter().any(|d| d.access.cell);
        let open = joined.indirect_sites.iter().flatten().any(|site| site.completeness != Completeness::Exhaustive);
        for (blocked, reason) in [
            (row.globals_opaque(), "globals_opaque"),
            (effects.unknown_read || opaque_read || !local.unknown_sites.read.is_empty() || local.unknown_sites.read_truncated, "unknown_read"),
            (cell, "access.cell"),
            (local.data_refs_truncated, "data_refs_truncated"),
            (local.call_args_truncated, "call_args_truncated"),
            (local.param_fields_truncated, "param_fields_truncated"),
            (row.delegation_truncated(), "delegation_truncated"),
            (joined.method_slots_truncated, "method_slots_truncated"),
            (local.unmodeled || local.unmodeled_here || machine.discovery_unsupported, "unmodeled"),
            (row.failure().is_some(), "failure"),
            (effects.unknown_call, "unknown_call"),
            (effects.unresolved_indirect || machine.local_unresolved || !machine.indirect_analysis_limits.is_empty() || open, "unresolved_indirect"),
        ] {
            if blocked { self.widen(reason).functions.insert(identity(row)); }
        }
    }

    fn code(&mut self, edits: &[Edit], scopes: &[Scope], rows: &BTreeMap<Pc, usize>) {
        // PE cold fragments can share an owner. Union actual overlapping
        // extents; neither a neighboring entry nor one covered byte proves
        // the rest of the edit is indexed.
        let mut spans: Vec<_> = scopes.iter().filter(|(entry, start, end)| start < end && rows.contains_key(entry)).collect();
        spans.sort_unstable_by_key(|&&(entry, start, end)| (start, end, entry));
        let mut covered: Vec<_> = edits.iter().map(|e| e.0).collect();
        for &(entry, start, end) in spans {
            let first = edits.partition_point(|&(_, past, _)| past <= start);
            for (i, &(addr, _, executable)) in edits.iter().enumerate().skip(first).take_while(|(_, e)| e.0 < end) {
                if !executable { continue; }
                self.direct.entry(entry).or_default().insert(Witness {
                    edit_addr: addr, ref_kind: "code", address: addr.max(start), source_pc: None, object: None,
                });
                if start <= covered[i] { covered[i] = covered[i].max(end); }
            }
        }
        for (&(addr, end, executable), prefix) in edits.iter().zip(covered) {
            if executable && prefix < end {
                self.unbounded("unindexed_code_edit", addr);
                // Even without a certified extent, an entry byte is known.
                for &entry in rows.keys().filter(|pc| (addr..end).contains(&pc.1)) {
                    self.direct.entry(entry).or_default().insert(Witness {
                        edit_addr: addr, ref_kind: "code", address: entry.1, source_pc: None, object: None,
                    });
                }
            }
        }
    }

    fn reference(&mut self, edit_addr: u64, point: &ReferencePoint, object: Option<&'a ObjectName>, kind: Option<&'static str>) {
        if point.kind == "write" { return; }
        self.readers.entry(point.owner).or_default().insert(Witness {
            edit_addr, ref_kind: kind.unwrap_or(point.kind), source_pc: point.source, address: point.address, object,
        });
    }

    fn data(&mut self, index: &'a Index, edits: &[Edit], work: &mut usize) {
        let join = index.join_references(true);
        let mut incomplete = false;
        // Code is also addressable as data. Never make these two joins
        // mutually exclusive, including on an initial-only mapping.
        for &(addr, end, _) in edits {
            for point in join.material_overlaps(addr, end.into()) { self.reference(addr, point, None, None); }
            if !incomplete {
                incomplete = join.visit_strided(addr, end, work, |point| self.reference(addr, point, None, Some("strided_read")));
            }
        }
        if incomplete {
            let gap = self.widen("strided_budget_hit");
            let readers: BTreeSet<_> = join.strided_readers().collect();
            gap.functions.extend(index.functions.iter().filter(|row| readers.contains(&row.entry)).map(identity));
        }
        // A load may only leave an address materialization of the object
        // base. Join every overlapping extent, not just the closest label.
        for object in index.objects.iter().filter(|o| o.size != 0) {
            let first = edits.partition_point(|&(_, end, _)| end <= object.base);
            for &(addr, _, _) in edits[first..].iter().take_while(|e| u128::from(e.0) < object.end()) {
                for point in join.material_overlaps(object.base, object.end()) {
                    self.reference(addr, point, Some(object), None);
                }
            }
        }
        self.table_words(index, &join, edits);
    }

    fn table_words(&mut self, index: &'a Index, join: &LiteralJoinIndex, edits: &[Edit]) {
        let Some(step) = Index::slot_word_bytes(&index.header) else { return };
        let mut touched = BTreeMap::new();
        for &(addr, end, _) in edits {
            for (&word, slots) in join.table_words.range(addr.saturating_sub(step - 1)..end) {
                for &(base, slot, target) in slots {
                    let witness = Witness { edit_addr: addr, ref_kind: "table_word", address: word, source_pc: None, object: None };
                    touched.entry((base, slot)).or_insert_with(Vec::new).push(witness);
                    // The target's slot membership is evidence, not proof
                    // that the target itself ever read the dispatch table.
                    if join.function_entries.contains(&target) { self.tables.entry(target).or_default().insert(witness); }
                    for point in join.material_overlaps(base, u128::from(base) + 1) {
                        self.reference(addr, point, None, Some("table_word"));
                    }
                }
            }
        }
        if touched.is_empty() { return; }
        let mut by_location = BTreeMap::<u64, Vec<Witness<'a>>>::new();
        for (&(base, _), witnesses) in &touched {
            for &w in witnesses {
                by_location.entry(base).or_default().push(w);
                if w.address != base { by_location.entry(w.address).or_default().push(w); }
            }
        }
        for row in &index.functions {
            for (base, slot, _) in row.slot_claims(&index.header) {
                if let Some(hits) = touched.get(&(base, slot)) { self.tables.entry(row.entry).or_default().extend(hits); }
            }
            let mut reader = |loc: u64, source_pc: Option<Pc>| {
                if let Some(hits) = by_location.get(&loc) {
                    self.readers.entry(row.entry).or_default().extend(hits.iter().map(|&w| Witness { source_pc, ..w }));
                }
            };
            for edge in &row.joined().calls {
                if let Some(loc) = edge.location { reader(loc, Some(edge.source)); }
            }
            for site in row.joined().indirect_sites.iter().flatten() {
                for loc in site.location.into_iter().chain(site.evidence.writers.iter().map(|w| w.base)) {
                    reader(loc, site.evidence.load_source.or(site.source));
                }
            }
        }
    }
}

fn identity(row: &PublishedSummary) -> Function<'_> { Function { entry: row.entry, name: &row.name } }

fn calls(row: &PublishedSummary) -> impl Iterator<Item = Pc> + '_ {
    let joined = row.joined();
    row.global_callees()
        .chain(row.call_facts().redirects.iter().flat_map(|&(_, analysis, machine)| [analysis, machine]))
        .chain(joined.calls.iter().filter(|e| super::is_call(e) || super::is_indirect(e)).map(|e| e.target))
        .chain(joined.indirect_sites.iter().flatten().filter(|site| matches!(site.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall))
            .flat_map(|site| site.targets.iter().copied()))
}

impl Index {
    /// Estimate impact using only a base archive and admitted `(owner, start,
    /// end)` decode extents. Edits are sorted, disjoint `(start, end, executable)`
    /// half-open spans. No new call edges can be inferred from addresses alone.
    pub fn patch_impact(&self, edits: &[Edit], scopes: &[Scope]) -> Result<super::PatchImpact<'_>, String> {
        self.patch_impact_with_calls(edits, scopes, &[], |_| None)
    }

    /// Add initial-only mapping starts and the direct calls observed in each
    /// patched body. Keep the old edges too: removal invalidates their uses.
    /// A failed probe invalidates any bound on newly reachable components.
    pub fn patch_impact_with_calls(
        &self, edits: &[Edit], scopes: &[Scope], initial_only: &[u64],
        mut probe: impl FnMut(Pc) -> Option<Result<Vec<Pc>, &'static str>>,
    ) -> Result<super::PatchImpact<'_>, String> {
        if edits.iter().any(|&(start, end, _)| start >= end) || edits.windows(2).any(|w| w[0].1 > w[1].0) {
            return Err("patch impact requires sorted, nonempty, disjoint half-open edit spans".into());
        }
        let rows: BTreeMap<_, _> = self.functions.iter().enumerate().map(|(i, f)| (f.entry, i)).collect();
        let mut seeds = Seeds::default();
        if !edits.is_empty() {
            if edits.iter().any(|e| e.2) { seeds.code(edits, scopes, &rows); }
            let mut work = STRIDED_WORK;
            seeds.data(self, edits, &mut work);
            for row in &self.functions { seeds.check_summary(row); }
            for &addr in initial_only { seeds.unbounded("non_immutable_edit", addr); }
        }
        let n = self.functions.len();
        let mut edges = vec![Vec::new(); n];
        let mut evidence = vec![Vec::new(); n];
        let mut added_calls = BTreeSet::new();
        let mut observed = false;
        for (i, row) in self.functions.iter().enumerate() {
            let targets = &mut edges[i];
            targets.extend(calls(row).filter_map(|pc| rows.get(&pc).copied()));
            row.evidence_dependencies(|pc| {
                if let Some(&j) = rows.get(&pc) { evidence[j].push(i); }
            });
            if !seeds.direct.contains_key(&row.entry) { continue; }
            let Some(result) = probe(row.entry) else { continue };
            observed = true;
            let mut failed = None;
            match result {
                Ok(found) => {
                    for target in found {
                        let indexed = rows.get(&target);
                        if let Some(&j) = indexed {
                            if targets.contains(&j) { continue; }
                            targets.push(j);
                        } else {
                            failed = Some("unindexed_call_target");
                        }
                        added_calls.insert(NewCall { caller: row.entry, target, indexed: indexed.is_some() });
                    }
                }
                Err(reason) => failed = Some(reason),
            }
            if let Some(reason) = failed {
                let gap = seeds.widen(reason);
                gap.functions.insert(identity(row));
                gap.all_components = true;
            }
        }
        let mut reverse = vec![Vec::new(); n];
        for (i, targets) in edges.iter_mut().enumerate() {
            targets.sort_unstable();
            targets.dedup();
            for &j in targets.iter() { reverse[j].push(i); }
        }
        // A replay record is indivisible, even when some of its machine
        // edges were not published. A ring preserves that constraint while
        // allowing new edges to merge old SCCs. Without records this is the
        // same iterative SCC computation used by whole::worklist::Graph.
        let mut table = self.reuse.as_ref();
        while let Some(reuse) = table {
            for record in &reuse.components {
                let mut members = record.entries().filter_map(|pc| rows.get(&pc).copied());
                if let Some(first) = members.next() {
                    let mut prev = first;
                    for next in members { edges[prev].push(next); prev = next; }
                    if prev != first { edges[prev].push(first); }
                }
            }
            table = reuse.leaf.as_deref();
        }
        let mut affected = vec![false; n];
        for pc in seeds.direct.keys().chain(seeds.readers.keys()).chain(seeds.tables.keys()) {
            affected[rows[pc]] = true;
        }
        // Reverse closure must cross both kinds of edge in the same walk:
        // a caller of a proof consumer is itself a consumer of that change.
        let mut pending: Vec<_> = (0..n).filter(|&i| affected[i]).collect();
        let mut callers = BTreeMap::<Pc, BTreeSet<Pc>>::new();
        let mut dependents = BTreeMap::<Pc, BTreeSet<Pc>>::new();
        for &pc in seeds.tables.keys() { dependents.entry(pc).or_default(); }
        while let Some(i) = pending.pop() {
            for (parents, bucket) in [(&reverse[i], &mut callers), (&evidence[i], &mut dependents)] {
                for &j in parents {
                    let entry = self.functions[j].entry;
                    if i != j && !seeds.direct.contains_key(&entry) && !seeds.readers.contains_key(&entry) {
                        bucket.entry(entry).or_default().insert(self.functions[i].entry);
                    }
                    if !affected[j] { affected[j] = true; pending.push(j); }
                }
            }
        }
        // Keep the observed witness paths above separate from uncertainty.
        // A caller of an opaque row needs reanalysis but is not necessarily
        // a caller of the changed code or of an observed data reader.
        if seeds.widening.values().any(|w| w.all_components) {
            affected.fill(true);
        } else {
            for f in seeds.widening.values().flat_map(|w| &w.functions) {
                let i = rows[&f.entry];
                if !affected[i] { affected[i] = true; pending.push(i); }
            }
            while let Some(i) = pending.pop() {
                for &j in reverse[i].iter().chain(&evidence[i]) {
                    if !affected[j] { affected[j] = true; pending.push(j); }
                }
            }
            pending.extend((0..n).filter(|&i| affected[i]));
        }
        // See whole/tests/reuse_cone.rs: ancestors need live callee schemes,
        // but other callers of those schemes do not need reanalysis.
        while let Some(i) = pending.pop() {
            for &j in &edges[i] {
                if !affected[j] { affected[j] = true; pending.push(j); }
            }
        }
        let mut reuse_cone_sccs = Vec::new();
        let mut unaffected_components = Vec::new();
        for group in ir_analysis::module::components::callee_first(&edges) {
            let list = if affected[group[0]] { &mut reuse_cone_sccs } else { &mut unaffected_components };
            let mut members: Vec<_> = group.into_iter().map(|i| identity(&self.functions[i])).collect();
            members.sort_unstable();
            list.push(members);
        }
        reuse_cone_sccs.sort_unstable();
        unaffected_components.sort_unstable();
        let function = |pc: Pc| identity(&self.functions[rows[&pc]]);
        let mut recommended_commands = Vec::new();
        if !edits.is_empty() {
            recommended_commands.push("custom-ir compare --base-vs-patch --patch FILE IMAGE --entry ADDR");
            recommended_commands.push(if self.reuse.is_some() {
                "custom-ir inspect PATCHED_IMAGE --index-all --reuse-index BASE_INDEX --index-out NEW_INDEX"
            } else {
                "custom-ir inspect PATCHED_IMAGE --index-all --index-reusable --index-out NEW_INDEX"
            });
        }
        Ok(PatchImpact {
            scope: if observed { "base_index_plus_patched_calls" } else { "base_index" },
            directly_patched_functions: seeds.direct.into_iter().map(|(pc, witnesses)| Hit { function: function(pc), witnesses }).collect(),
            data_reader_functions: seeds.readers.into_iter().map(|(pc, witnesses)| Hit { function: function(pc), witnesses }).collect(),
            evidence_dependents: dependents.into_iter().map(|(pc, via)| Dependency {
                function: function(pc), via, witnesses: seeds.tables.remove(&pc).unwrap_or_default(),
            }).collect(),
            transitive_callers: callers.into_iter().map(|(pc, via)| Dependency {
                function: function(pc), via, witnesses: BTreeSet::new(),
            }).collect(),
            added_calls, reuse_cone_sccs, unaffected_components,
            completeness: if seeds.widening.is_empty() { "exact_under_index" } else { "conservatively_widened" },
            conservative_widening: seeds.widening.into_values().collect(),
            recommended_commands,
        })
    }
}

impl PatchImpact<'_> {
    pub fn write_text(&self, mut out: impl Write) -> io::Result<()> {
        writeln!(out, "{} ({}, not a proof of equivalence)", self.completeness, self.scope)?;
        for (title, hits) in [("directly_patched_functions", &self.directly_patched_functions), ("data_reader_functions", &self.data_reader_functions)] {
            writeln!(out, "{title}: {}", hits.len())?;
            for hit in hits {
                writeln!(out, "  {} {}", hit.function.entry, hit.function.name)?;
                witnesses(&mut out, &hit.witnesses)?;
            }
        }
        for edge in &self.added_calls {
            writeln!(out, "added call {} -> {} (indexed: {})", edge.caller, edge.target, edge.indexed)?;
        }
        for (title, deps) in [("evidence_dependents", &self.evidence_dependents), ("transitive_callers", &self.transitive_callers)] {
            writeln!(out, "{title}: {}", deps.len())?;
            for d in deps {
                write!(out, "  {} {}", d.function.entry, d.function.name)?;
                for via in &d.via { write!(out, " via {via}")?; }
                writeln!(out)?;
                witnesses(&mut out, &d.witnesses)?;
            }
        }
        for w in &self.conservative_widening {
            write!(out, "conservative_widening: {}", w.reason)?;
            if w.all_components { write!(out, " (all components)")?; }
            for addr in &w.edit_addrs { write!(out, " edit {addr:#x}")?; }
            for f in &w.functions { write!(out, " {} {}", f.entry, f.name)?; }
            writeln!(out)?;
        }
        for (title, groups) in [("reuse_cone_sccs", &self.reuse_cone_sccs), ("unaffected_components", &self.unaffected_components)] {
            writeln!(out, "{title}: {}", groups.len())?;
            for members in groups {
                write!(out, "  SCC")?;
                for f in members { write!(out, " {} {}", f.entry, f.name)?; }
                writeln!(out)?;
            }
        }
        for command in &self.recommended_commands { writeln!(out, "next: {command}")?; }
        Ok(())
    }
}

fn witnesses(out: &mut impl Write, hits: &BTreeSet<Witness<'_>>) -> io::Result<()> {
    for w in hits {
        write!(out, "    edit {:#x}: {} at {:#x}", w.edit_addr, w.ref_kind, w.address)?;
        if let Some(pc) = w.source_pc { write!(out, " from {pc}")?; }
        if let Some(o) = w.object { write!(out, " in {} ({:#x})", o.name, o.base)?; }
        writeln!(out)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Access, CallEdge, DataRef, DelegatedAccess, EdgeKind, IndirectRecord, SiteOrigin};

    fn row(at: u64) -> PublishedSummary {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, at);
        f
    }

    #[test]
    fn coverage_requires_the_entire_edit_and_keeps_code_data_aliases() -> Result<(), String> {
        let mut reader = row(90);
        reader.edit_local().accesses.push(Access { base: 11, width: 16, address_bits: 64, ..Default::default() });
        let index = Index { functions: vec![row(10), row(14), reader], ..Default::default() };
        let scopes = [(Pc(0, 14), 14, 20), (Pc(0, 10), 10, 14)];
        let r = index.patch_impact(&[(12, 14, true)], &scopes)?;
        assert_eq!(r.directly_patched_functions.iter().map(|h| h.function.entry).collect::<Vec<_>>(), [Pc(0,10)]);
        assert_eq!(r.data_reader_functions[0].function.entry, Pc(0,90));
        assert_eq!(r.unaffected_components[0][0].entry, Pc(0,14));
        assert_eq!(index.patch_impact(&[(12, 20, true)], &scopes)?.completeness, "exact_under_index");
        let gap = index.patch_impact(&[(12, 21, true)], &scopes)?;
        assert_eq!(gap.conservative_widening[0].reason, "unindexed_code_edit");
        assert!(gap.unaffected_components.is_empty());
        for malformed in [vec![(20, 20, false)], vec![(u64::MAX, 1, true)], vec![(8, 10, true), (9, 12, false)]] {
            assert!(index.patch_impact(&malformed, &[]).is_err());
        }
        Ok(())
    }

    #[test]
    fn high_objects_strided_holes_and_shared_budget_are_not_silent_misses() -> Result<(), String> {
        let mut f = row(10);
        f.edit_local().data_refs.push(DataRef { addr: u64::MAX - 15, source: Some(Pc(0, 10)) });
        f.edit_local().accesses.push(Access { base: u64::MAX - 3, width: 32, address_bits: 64, ..Default::default() });
        let mut g = row(20);
        g.edit_local().accesses.push(Access { base: 100, width: 16, stride: 8, bounds: Some((0, 4)), address_bits: 64, ..Default::default() });
        let index = Index { functions: vec![f, g], objects: vec![ObjectName { base: u64::MAX - 15, size: 16, ..Default::default() }], ..Default::default() };
        let high = index.patch_impact(&[(u64::MAX - 5, u64::MAX - 4, false)], &[])?;
        assert_eq!(high.data_reader_functions[0].function.entry, Pc(0, 10));
        assert!(index.literal_join_index().has_material_reference(u64::MAX, u64::MAX));
        let hit = index.patch_impact(&[(109, 110, false)], &[])?;
        assert_eq!(hit.data_reader_functions[0].witnesses.first().expect("strided witness").ref_kind, "strided_read");
        assert!(index.patch_impact(&[(110, 116, false)], &[])?.data_reader_functions.is_empty());
        let mut seeds = Seeds::default();
        let mut budget = 1;
        seeds.data(&index, &[(110, 111, false), (116, 117, false)], &mut budget);
        assert_eq!(seeds.widening["strided_budget_hit"].functions.first().expect("unscanned reader").entry, Pc(0,20));
        Ok(())
    }

    #[test]
    fn dispatch_word_interior_finds_source_and_target_without_confusing_their_roles() -> Result<(), String> {
        let mut reader = row(10);
        let mut target = row(20);
        target.edit_joined().method_slots.push((1000, 2));
        reader.edit_joined().calls.push(CallEdge {
            target: target.entry, source: Pc(0, 12), kind: EdgeKind::IndirectTable, location: Some(1000),
            reads: None, args: Vec::new(),
        });
        let mut index = Index { functions: vec![reader, target, row(30)], ..Default::default() };
        let (isa, abi) = arch_common::MachineTarget::X86_SYSV.identity();
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
        let report = index.patch_impact(&[(1023, 1024, false)], &[])?;
        let hit = &report.data_reader_functions[0];
        assert_eq!(hit.function.entry, Pc(0,10));
        let w = hit.witnesses.first().expect("dispatch word witness");
        assert_eq!((w.ref_kind, w.address, w.source_pc), ("table_word", 1016, Some(Pc(0,12))));
        assert_eq!(report.evidence_dependents[0].function.entry, Pc(0,20));
        assert!(index.patch_impact(&[(1024, 1025, false)], &[])?.reuse_cone_sccs.is_empty());
        Ok(())
    }

    #[test]
    fn proof_only_dependency_then_unsourced_indirect_call_propagates_through_a_cycle() -> Result<(), String> {
        let mut consumer = row(20);
        consumer.edit_local().delegated_accesses.push(DelegatedAccess {
            callee: Pc(0,10), leaf: Pc(0,10), tail: Vec::new(), block: 0, leaf_site: (0,0), leaf_source: None, leaf_field: None,
            access: Access { base: 500, width: 8, address_bits: 64, ..Default::default() },
        });
        let mut caller = row(30);
        caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
            kind: SiteKind::ComputedCall, origin: SiteOrigin::Constant, block: Some(0), source: None, location: None,
            completeness: Completeness::Exhaustive, reason: None, targets: vec![Pc(0,20)], evidence: Default::default(),
        }]);
        consumer.edit_call_facts().direct.push((0, Pc(0,30), None));
        let index = Index { functions: vec![row(10), consumer, caller, row(40)], ..Default::default() };
        let report = index.patch_impact(&[(10,11,true)], &[(Pc(0,10),10,11)])?;
        assert!(report.evidence_dependents.iter().any(|d| d.function.entry == Pc(0,20) && d.via.contains(&Pc(0,10))));
        assert!(report.transitive_callers.iter().any(|d| d.function.entry == Pc(0,30) && d.via.contains(&Pc(0,20))));
        assert_eq!(report.reuse_cone_sccs[1].iter().map(|f| f.entry).collect::<Vec<_>>(), [Pc(0,20), Pc(0,30)]);
        assert_eq!(report.unaffected_components[0][0].entry, Pc(0,40));
        Ok(())
    }
}
