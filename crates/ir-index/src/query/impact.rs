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
type DispatchLoads = BTreeMap<u64, BTreeSet<(Pc, Option<Pc>)>>;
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
    recommended_commands: Vec<String>,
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
        // Export truncation need not set a machine effect or have a local site.
        let unknown_read = effects.unknown_read || !local.unknown_causes.read.is_empty()
            || !local.unknown_sites.read.is_empty() || local.unknown_sites.read_truncated
            || joined.transitive_globals.reads.last() == Some(&GlobalSpan::UnknownGlobal)
            || joined.direct_globals.reads.last() == Some(&GlobalSpan::UnknownGlobal);
        let cell = local.accesses.iter().any(|a| a.cell) || local.delegated_accesses.iter().any(|d| d.access.cell);
        let open = joined.indirect_sites.iter().flatten().any(|site| site.completeness != Completeness::Exhaustive);
        for (blocked, reason) in [
            (row.globals_opaque(), "globals_opaque"),
            (unknown_read, "unknown_read"),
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
        // Located transfers can be published without a retained method slot.
        // Include unsourced sites, but not object-relative writer offsets.
        let mut loads = DispatchLoads::new();
        for row in &index.functions {
            for edge in &row.joined().calls {
                if let Some(loc) = edge.location { loads.entry(loc).or_default().insert((row.entry, Some(edge.source))); }
            }
            for site in row.joined().indirect_sites.iter().flatten() {
                let writers = site.evidence.writers.iter().filter(|_| !site.writer_uses_shape_offset()).map(|w| w.base);
                for loc in site.location.into_iter().chain(writers) {
                    loads.entry(loc).or_default().insert((row.entry, site.evidence.load_source.or(site.source)));
                }
            }
        }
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
                for (&loc, readers) in loads.range(object.base..).take_while(|&(&at, _)| u128::from(at) < object.end()) {
                    self.dispatch_readers(addr, loc, Some(object), readers);
                }
            }
        }
        self.table_words(index, &join, &loads, edits);
    }

    fn dispatch_readers(&mut self, addr: u64, loc: u64, object: Option<&'a ObjectName>, readers: &BTreeSet<(Pc, Option<Pc>)>) {
        self.unbounded("patched_dispatch_word", addr);
        for &(pc, source_pc) in readers {
            self.readers.entry(pc).or_default().insert(Witness {
                edit_addr: addr, ref_kind: "dispatch_load", address: loc, source_pc, object,
            });
        }
    }

    fn table_words(&mut self, index: &'a Index, join: &LiteralJoinIndex, loads: &DispatchLoads, edits: &[Edit]) {
        let Some(step) = Index::slot_word_bytes(&index.header) else { return };
        let mut touched = BTreeMap::new();
        for &(addr, end, _) in edits {
            let words = addr.saturating_sub(step - 1)..end;
            for (&loc, readers) in loads.range(words.clone()) {
                self.dispatch_readers(addr, loc, None, readers);
            }
            for (&word, slots) in join.table_words.range(words) {
                // Even a one-byte edit can retarget a transfer or break a
                // receiver prefix. The base inventory certifies neither the
                // replacement word nor the post-edit set of consumers.
                self.unbounded("patched_dispatch_word", addr);
                for &(base, slot, target) in slots {
                    let witness = Witness { edit_addr: addr, ref_kind: "table_word", address: word, source_pc: None, object: None };
                    touched.entry((base, slot)).or_insert_with(Vec::new).push(witness);
                    for loc in [base, word] {
                        for &(pc, source_pc) in loads.get(&loc).into_iter().flatten() {
                            self.readers.entry(pc).or_default().insert(Witness { source_pc, ..witness });
                        }
                    }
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
        for row in &index.functions {
            for (base, slot, _) in row.slot_claims(&index.header) {
                if let Some(hits) = touched.get(&(base, slot)) { self.tables.entry(row.entry).or_default().extend(hits); }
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
        // Only now add the replay constraints. An archived SCC can contain
        // unpublished machine edges, not caller witnesses. Seed each ring
        // where it crosses the witnessed frontier; the same worklist then
        // closes over sibling callers, proof users and local uncertainty.
        // Newly probed calls already participate in both real directions.
        let mut parents = reverse;
        let mut link = |i: usize, j: usize| {
            edges[i].push(j);
            parents[j].push(i);
            if affected[j] && !affected[i] { affected[i] = true; pending.push(i); }
        };
        let mut table = self.reuse.as_ref();
        while let Some(reuse) = table {
            for record in &reuse.components {
                let mut members = record.entries().filter_map(|pc| rows.get(&pc).copied());
                if let Some(first) = members.next() {
                    let mut prev = first;
                    for next in members { link(prev, next); prev = next; }
                    if prev != first { link(prev, first); }
                }
            }
            table = reuse.leaf.as_deref();
        }
        if seeds.widening.values().any(|w| w.all_components) {
            affected.fill(true);
            pending.clear();
        } else {
            for f in seeds.widening.values().flat_map(|w| &w.functions) {
                let i = rows[&f.entry];
                if !affected[i] { affected[i] = true; pending.push(i); }
            }
            while let Some(i) = pending.pop() {
                for &j in parents[i].iter().chain(&evidence[i]) {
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
        let contract = &self.header.semantic_contract;
        if !edits.is_empty() && let Some(target) = arch_common::MachineTarget::from_identity(&contract.isa, &contract.abi) {
            use arch_common::AbiId;
            let (flag, compare) = match target.abi_id() {
                AbiId::SysV => ("--elf", Some("--elf IMAGE")),
                AbiId::Win64 => ("--pe", Some("--pe IMAGE")),
                AbiId::Aapcs => ("--rom", Some("--gba-elf SYMBOLS --gba-rom IMAGE")),
                AbiId::O32 => ("--n64", None),
            };
            if let Some(image) = compare {
                recommended_commands.push(format!("custom-ir compare --base-vs-patch --patch FILE {image} --entry ADDR"));
            }
            let reuse = if self.reuse.is_some() { "--reuse-index BASE_INDEX" } else { "--index-reusable" };
            recommended_commands.push(format!("custom-ir inspect {flag} PATCHED_IMAGE --index-all {reuse} --index-out NEW_INDEX"));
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
        assert_eq!(report.conservative_widening[0].reason, "patched_dispatch_word");
        assert_eq!(report.conservative_widening[0].edit_addrs, BTreeSet::from([1023]));
        assert!(report.unaffected_components.is_empty());
        assert!(index.patch_impact(&[(1024, 1025, false)], &[])?.reuse_cone_sccs.is_empty());
        Ok(())
    }

    #[test]
    fn located_dispatch_without_a_retained_slot_still_invalidates_the_old_target_set() -> Result<(), String> {
        let mut reader = row(10);
        reader.edit_joined().indirect_sites = Some(vec![IndirectRecord {
            kind: SiteKind::ComputedCall, origin: SiteOrigin::Table, block: Some(0), source: None, location: Some(1000),
            completeness: Completeness::Exhaustive, reason: None, targets: vec![Pc(0,20)], evidence: Default::default(),
        }]);
        let mut index = Index { functions: vec![reader, row(20), row(30)], ..Default::default() };
        let (isa, abi) = arch_common::MachineTarget::X86_SYSV.identity();
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
        let check = |index: &Index, addr| -> Result<(), String> {
            let report = index.patch_impact(&[(addr, addr + 1, false)], &[])?;
            assert_eq!(report.conservative_widening[0].reason, "patched_dispatch_word");
            assert!(report.unaffected_components.is_empty());
            assert_eq!(report.data_reader_functions[0].function.entry, Pc(0, 10));
            Ok(())
        };
        check(&index, 1007)?;
        assert!(index.patch_impact(&[(1008, 1009, false)], &[])?.reuse_cone_sccs.is_empty());
        index.objects.push(ObjectName { base: 1000, size: 24, ..Default::default() });
        check(&index, 1017)?;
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
