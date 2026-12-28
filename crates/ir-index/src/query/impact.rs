//! Base evidence explains *why* a component is affected. Only a closed
//! revision probe can exclude components. Neither is an equivalence proof
//! or permission to replay a particular cached summary.
use super::{LiteralJoinIndex, ReferencePoint};
use crate::{Access, Completeness, EdgeKind, FieldType, GlobalSpan, Index, ObjectName, Pc, PublishedSummary, SiteKind, SiteOrigin};
use ir_passes::ReadOnlyImage;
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
type Readers = BTreeSet<(Pc, Option<Pc>)>;
const STRIDED_WORK: usize = 1 << 20;

/// Admission binds the base code scopes and read policy. A successful
/// discovery must cover every possible post-edit direct transfer under
/// both in-memory and exported decode bounds, and reject effects requiring
/// a nonlocal projection (e.g. installing a dispatch table). Failure is
/// not an empty set.
pub struct ImpactProbe<'a> {
    pub admission: Result<(), &'static str>,
    /// Guaranteed loader roots, independent of published entry witnesses.
    /// None certifies the loader cannot grant exhaustive entry coverage.
    pub loader_root: Option<&'a dyn Fn(Pc) -> bool>,
    /// Base and revised initial mappings, including writable bytes. The
    /// catalog's address-escape scan is independent of observed reads.
    pub initial_bytes: [Vec<(u64, &'a [u8])>; 2],
    pub discover: &'a mut dyn FnMut(Pc) -> Result<Vec<Pc>, &'static str>,
}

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

/// Typed summary of one function entry carried by [`PatchImpact`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ImpactFunction<'a> {
    pub entry: Pc,
    pub name: &'a str,
}

/// Typed summary of one conservative widening reason on [`PatchImpact`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImpactWidening<'a> {
    pub reason: &'static str,
    pub all_components: bool,
    pub functions: Vec<ImpactFunction<'a>>,
    pub edit_addrs: Vec<u64>,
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
    added_calls: Vec<NewCall>,
    reuse_cone_sccs: Vec<Vec<Function<'a>>>,
    conservative_widening: Vec<Widening<'a>>,
    unaffected_components: Vec<Vec<Function<'a>>>,
    completeness: &'static str,
    recommended_commands: Vec<String>,
}

/// A published location is the first cell, not a byte extent. In particular
/// distinct targets do not count slots: many words can name one callee.
#[derive(Default)]
struct DispatchLoads {
    cells: BTreeMap<u64, Readers>,
    unknown_extents: BTreeMap<u64, Readers>,
    producers: BTreeSet<(Pc, Pc)>,
}

impl DispatchLoads {
    fn collect(index: &Index, edits: &[Edit], back: u64) -> Self {
        let mut loads = Self::default();
        let widths = index.header.target().map(|t| t.profile().pointer_layout().widths());
        for row in &index.functions {
            for edge in &row.joined().calls {
                let Some(loc) = edge.location else { continue };
                let reader = (row.entry, Some(edge.source));
                loads.cells.entry(loc).or_default().insert(reader);
                // A located edge can stand alone. Where a canonical site
                // survives, let its producer evidence decide the extent.
                if matches!(edge.kind, EdgeKind::IndirectTable | EdgeKind::IndirectTableRun)
                    && !super::edge_sites(row, edge).any(|s| s.location == Some(loc)
                        && matches!(s.origin, SiteOrigin::Table | SiteOrigin::TableRun)) {
                    loads.unknown_extents.entry(loc).or_default().insert(reader);
                }
            }
            for site in row.joined().indirect_sites.iter().flatten() {
                let reader = (row.entry, site.evidence.load_source.or(site.source));
                // Only an authenticated, unique producer binds Access bounds
                // to this transfer. A coincident base can prove a possible
                // hit, but cannot exclude other cells.
                let producer = widths.and_then(|(word, native)| crate::audit::load_witness(row, site, word, native));
                if let Some((a, _)) = producer && let Some(source) = a.source {
                    loads.producers.insert((row.entry, source));
                }
                if let Some(loc) = site.location {
                    loads.cells.entry(loc).or_default().insert(reader);
                    if matches!(site.origin, SiteOrigin::Table | SiteOrigin::TableRun)
                        && producer.is_none_or(|(a, _)| a.bounds.is_none()) {
                        loads.unknown_extents.entry(loc).or_default().insert(reader);
                    }
                }
                if site.writer_uses_shape_offset() { continue; }
                for w in &site.evidence.writers {
                    loads.cells.entry(w.base).or_default().insert(reader);
                    if w.stride == 0 || w.count == Some(1) { continue; }
                    // Project just the first intersecting cell per edit.
                    // Counts can be enormous or absent; neither enumerating
                    // them nor applying the discovery scan cap is sound.
                    let first = edits.partition_point(|e| e.1 <= w.base);
                    for &(addr, end, _) in &edits[first..] {
                        let i = addr.saturating_sub(back).saturating_sub(w.base).div_ceil(w.stride);
                        if w.count.is_some_and(|count| i >= count) { break; }
                        let Some(cell) = i.checked_mul(w.stride).and_then(|off| w.base.checked_add(off)) else { break };
                        if cell < end { loads.cells.entry(cell).or_default().insert(reader); }
                    }
                }
            }
        }
        loads
    }

    fn read_kind(&self, owner: Pc, access: &Access, coordinate: u64) -> &'static str {
        if access.type_hint == Some(FieldType::Code)
            || access.source.is_some_and(|pc| self.producers.contains(&(owner, pc)))
            || self.cells.contains_key(&coordinate)
            || access.stride != 0 && self.cells.contains_key(&access.base) {
            "dispatch_load"
        } else {
            "read"
        }
    }
}

#[derive(Default)]
struct Seeds<'a> {
    direct: Hits<'a>,
    readers: Hits<'a>,
    tables: Hits<'a>,
    installations: BTreeMap<Pc, BTreeSet<u64>>,
    members: BTreeMap<u64, BTreeSet<Pc>>,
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

    fn uncertified(&mut self, reason: &'static str, row: &'a PublishedSummary) {
        let gap = self.widen(reason);
        gap.all_components = true;
        gap.functions.insert(identity(row));
    }

    fn unbounded_cone(&self) -> bool {
        self.widening.values().any(|w| w.all_components)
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

    fn code(&mut self, index: &'a Index, edits: &[Edit], scopes: &[Scope], rows: &BTreeMap<Pc, usize>) {
        // PE cold fragments can share an owner. Union actual overlapping
        // extents; neither a neighboring entry nor one covered byte proves
        // the rest of the edit is indexed.
        let mut spans: Vec<_> = scopes.iter().filter(|(entry, start, end)| start < end && rows.contains_key(entry)).collect();
        spans.sort_unstable_by_key(|&&(entry, start, end)| (start, end, entry));
        let mut covered: Vec<_> = edits.iter().map(|e| e.0).collect();
        let mut bounded = vec![false; index.functions.len()];
        for &(entry, start, end) in spans {
            bounded[rows[&entry]] |= (start..end).contains(&entry.1);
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
            if executable && prefix < end { self.unbounded("unindexed_code_edit", addr); }
        }
        // Coverage of the edited bytes is not coverage of all owners. A
        // root without an extent can decode a label inside another body.
        for (row, known) in index.functions.iter().zip(bounded) {
            if known { continue; }
            self.uncertified("uncertified_code_owner", row);
            let entry = row.entry;
            let i = edits.partition_point(|e| e.1 <= entry.1);
            if let Some(&(addr, _, true)) = edits.get(i) && addr <= entry.1 {
                self.direct.entry(entry).or_default().insert(Witness {
                    edit_addr: addr, ref_kind: "code", address: entry.1, source_pc: None, object: None,
                });
            }
        }
    }

    // numeric::join scans *every* stored-word start in both byte orders.
    // Clip each image to just the words intersecting this edit. Adjacent
    // fragments must remain adjacent, even across a readonly/writable fence.
    fn entry_pointers(&mut self, index: &'a Index, edits: &[Edit], rows: &BTreeMap<Pc, usize>,
        image: &ReadOnlyImage<'_>) -> Result<(), String> {
        if image.is_empty() { return Ok(()); }
        let abi = index.header.target().ok_or("missing patch impact target")?.abi();
        let bits = abi.pointer_displacement.word_width(abi.pointer_width).bits();
        let back = u64::from(bits / 8) - 1;
        let ranges = image.ranges();
        let mut window = Vec::new();
        for &(addr, end, _) in edits {
            let lo = addr.saturating_sub(back);
            let last = (end - 1).saturating_add(back);
            let first = ranges.partition_point(|&(base, bytes)| lo.saturating_sub(base) >= bytes.len() as u64);
            window.clear();
            for &(base, bytes) in ranges[first..].iter().take_while(|r| r.0 <= last) {
                let start = base.max(lo);
                let through = (last - base).min((bytes.len() - 1) as u64);
                window.push((start, &bytes[(start - base) as usize..=through as usize]));
            }
            crate::numeric::pointer_words(&ReadOnlyImage::new(&window)?, None, bits, |word| {
                if let Some(pc) = abi.code_pointer.decode(word)
                    && let Some(&i) = rows.get(&Pc::from(pc)) {
                    // Escaping or unsealing an entry can invalidate the
                    // shared catalog and forwarded closed-caller ranges.
                    let gap = self.widen("patched_entry_pointer");
                    gap.all_components = true;
                    gap.functions.insert(identity(&index.functions[i]));
                    gap.edit_addrs.insert(addr);
                }
            });
        }
        Ok(())
    }

    fn reference(&mut self, edit_addr: u64, point: &ReferencePoint, object: Option<&'a ObjectName>, kind: Option<&'static str>) {
        if point.kind == "write" { return; }
        if point.kind == "dispatch_load" { self.unbounded("patched_dispatch_word", edit_addr); }
        self.readers.entry(point.owner).or_default().insert(Witness {
            edit_addr, ref_kind: kind.unwrap_or(point.kind), source_pc: point.source, address: point.address, object,
        });
    }

    fn data(&mut self, index: &'a Index, edits: &[Edit], work: &mut usize) {
        // An unknown ABI still admits exact location hits. Only look back
        // for interior bytes when the storage width is known.
        let back = Index::slot_word_bytes(&index.header).map_or(0, |step| step - 1);
        let loads = DispatchLoads::collect(index, edits, back);
        let join = index.join_references(true, |owner, access, addr| loads.read_kind(owner, access, addr));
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
            let mut readers = BTreeSet::new();
            for point in join.strided_reads() {
                readers.insert(point.owner);
                gap.all_components |= point.kind == "dispatch_load";
            }
            gap.functions.extend(index.functions.iter().filter(|row| readers.contains(&row.entry)).map(identity));
        }
        // A materialized base can name the whole object. Names add possible
        // hits, never bounds: even a sized symbol may label just one slot.
        for object in index.objects.iter().filter(|o| o.size != 0) {
            let first = edits.partition_point(|&(_, end, _)| end <= object.base);
            for &(addr, _, _) in edits[first..].iter().take_while(|e| u128::from(e.0) < object.end()) {
                for point in join.material_overlaps(object.base, object.end()) {
                    self.reference(addr, point, Some(object), None);
                }
                for (&loc, readers) in loads.cells.range(object.base..).take_while(|&(&at, _)| u128::from(at) < object.end()) {
                    self.dispatch_readers(addr, loc, Some(object), "dispatch_load", readers);
                }
            }
        }
        // Without a bound, the archive cannot rule out a later word.
        // Keep this possibility distinct from observed load/slot hits.
        for (loc, readers) in loads.unknown_extents {
            let first = edits.partition_point(|e| e.0.saturating_sub(loc) <= back);
            for &(addr, _, _) in &edits[first..] {
                self.dispatch_readers(addr, loc, None, "dispatch_extent_unknown", &readers);
            }
        }
        self.installations(index, &join, edits);
        self.table_words(index, &join, &loads.cells, edits, back);
    }

    fn dispatch_readers(&mut self, addr: u64, loc: u64, object: Option<&'a ObjectName>, ref_kind: &'static str, readers: &Readers) {
        self.unbounded("patched_dispatch_word", addr);
        for &(pc, source_pc) in readers {
            self.readers.entry(pc).or_default().insert(Witness { edit_addr: addr, ref_kind, address: loc, source_pc, object });
        }
    }

    // V34 publishes positive slot claims, not the failed/terminating
    // word of a scan. Keep the two sides of the installer -> table ->
    // method relation separate; only expand a writer reached by the walk.
    fn installations(&mut self, index: &Index, join: &LiteralJoinIndex, edits: &[Edit]) {
        for &(base, _, target) in join.table_words.values().flatten() {
            if join.function_entries.contains(&target) { self.members.entry(base).or_default().insert(target); }
        }
        for row in &index.functions {
            let joined = row.joined();
            for stamp in joined.receiver_stamps.iter().chain(joined.installations.iter().map(|i| &i.stamp))
                .chain(joined.installed_return.iter().flat_map(|p| &p.stamps)) {
                self.installations.entry(stamp.writer).or_default().insert(stamp.table);
                self.members.entry(stamp.table).or_default();
            }
            for &(base, _) in &joined.method_slots { self.members.entry(base).or_default().insert(row.entry); }
        }
        // Include holes, nulls and metadata, not just one word after the
        // last retained method. Use the analysis scan limit, not a symbol
        // size, and do the exclusive-end arithmetic in the wider domain.
        let span = Index::slot_word_bytes(&index.header).map(|step|
            u128::from(step) * u128::from(crate::whole::MAX_DISPATCH_WORDS.max(crate::dispatch::MAX_WORDS as u64 + 1)));
        for &(addr, end, _) in edits {
            if let Some((&base, _)) = self.members.range(..end).next_back()
                && span.is_none_or(|bytes| u128::from(addr) < u128::from(base) + bytes) {
                self.unbounded("patched_dispatch_word", addr);
            }
        }
    }

    fn table_words(&mut self, index: &'a Index, join: &LiteralJoinIndex, loads: &BTreeMap<u64, Readers>, edits: &[Edit], back: u64) {
        let mut touched = BTreeMap::new();
        for &(addr, end, _) in edits {
            let words = addr.saturating_sub(back)..end;
            for (&loc, readers) in loads.range(words.clone()) {
                self.dispatch_readers(addr, loc, None, "dispatch_load", readers);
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
    /// Explain base-snapshot dependencies. Without revised bytes a nonempty
    /// edit cannot certify any component unaffected.
    pub fn patch_impact(&self, edits: &[Edit], scopes: &[Scope]) -> Result<super::PatchImpact<'_>, String> {
        self.patch_impact_with_probe(edits, scopes, &[], None)
    }

    /// Edits are sorted, disjoint `(start, end, executable)` half-open spans;
    /// scopes are the loader's `(owner, start, end)` decode extents. The
    /// historical graph and the revised graph are unioned, not substituted:
    /// even a removed dependency may invalidate its former consumers.
    pub fn patch_impact_with_probe(
        &self, edits: &[Edit], scopes: &[Scope], initial_only: &[u64], probe: Option<ImpactProbe<'_>>,
    ) -> Result<super::PatchImpact<'_>, String> {
        if edits.iter().any(|&(start, end, _)| start >= end) || edits.windows(2).any(|w| w[0].1 > w[1].0) {
            return Err("patch impact requires sorted, nonempty, disjoint half-open edit spans".into());
        }
        let rows: BTreeMap<_, _> = self.functions.iter().enumerate().map(|(i, f)| (f.entry, i)).collect();
        let mut seeds = Seeds::default();
        if !edits.is_empty() {
            if edits.iter().any(|e| e.2) { seeds.code(self, edits, scopes, &rows); }
            let mut work = STRIDED_WORK;
            seeds.data(self, edits, &mut work);
            // numeric::join requires more rows than loader roots. If any
            // non-root is possible, an edit can *enable* the entire catalog
            // as well as invalidate it: discovery, fitted facts, observers,
            // foreign windows and folded literals are not replayed here.
            // No published witnesses is not a certificate of ineligibility.
            let loader_root = probe.as_ref().and_then(|p| p.loader_root);
            for row in &self.functions {
                seeds.check_summary(row);
                if loader_root.is_some_and(|root| !root(row.entry))
                    || matches!(row.joined().entry_coverage, Some(crate::EntryCoverage::Internal | crate::EntryCoverage::AddressTaken)) {
                    seeds.uncertified("entry_catalog_eligibility_unverified", row);
                }
            }
            for &addr in initial_only { seeds.unbounded("non_immutable_edit", addr); }
            if let Err(reason) = probe.as_ref().map_or(Err("revision_probe_unavailable"), |p| p.admission) {
                seeds.widen(reason).all_components = true;
            }
        }
        let n = self.functions.len();
        let mut edges = vec![Vec::new(); n];
        let mut evidence = vec![Vec::new(); n];
        let mut added_calls = BTreeSet::new();
        for (i, row) in self.functions.iter().enumerate() {
            edges[i].extend(calls(row).filter_map(|pc| rows.get(&pc).copied()));
            row.evidence_dependencies(|pc| {
                if let Some(&j) = rows.get(&pc) { evidence[j].push(i); }
            });
        }
        let observed = !edits.is_empty() && probe.is_some();
        if !edits.is_empty() && let Some(probe) = probe {
            for spans in probe.initial_bytes {
                seeds.entry_pointers(self, edits, &rows, &ReadOnlyImage::from_owned(spans)?)?;
            }
            // Prioritize explanations at changed roots. Certification then
            // covers the rest of the catalog: folded-away reads, veneers
            // and unsuccessful installer candidates need not be published.
            // Stop the certification pass as soon as exclusion is impossible.
            for primary in [true, false] {
                for (i, row) in self.functions.iter().enumerate() {
                    if !primary && seeds.unbounded_cone() { break; }
                    let caller = row.entry;
                    if primary != (seeds.direct.contains_key(&caller) || seeds.readers.contains_key(&caller)) { continue; }
                    if primary && (!row.local().delegated_accesses.is_empty() || !row.call_facts().redirects.is_empty()
                        || row.joined().indirect_sites.iter().flatten().any(|site|
                            site.kind == SiteKind::TrampolineCall || site.origin == SiteOrigin::Param)) {
                        seeds.uncertified("unbounded_call_projection", row);
                    }
                    match (probe.discover)(caller) {
                        Err(reason) => seeds.uncertified(reason, row),
                        Ok(found) => for target in found {
                            let indexed = rows.get(&target);
                            if let Some(&j) = indexed {
                                if edges[i].contains(&j) { continue; }
                                edges[i].push(j);
                            } else {
                                seeds.uncertified("unindexed_call_target", row);
                                if probe.loader_root.is_some_and(|root| !root(target)) {
                                    seeds.uncertified("entry_catalog_eligibility_unverified", row);
                                }
                            }
                            if !primary { seeds.uncertified("unattributed_transfer_change", row); }
                            added_calls.insert(NewCall { caller, target, indexed: indexed.is_some() });
                        },
                    }
                }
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
            let row = &self.functions[i];
            if seeds.installations.contains_key(&row.entry) {
                // A revised installer can invalidate old memberships and
                // introduce a previously unknown table at the same store.
                seeds.uncertified("patched_dispatch_installer", row);
                for base in &seeds.installations[&row.entry] {
                    evidence[i].extend(seeds.members[base].iter().map(|target| rows[target]));
                }
            }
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
        // Archived SCCs can contain unpublished machine edges. Their rings
        // constrain replay, but must not manufacture caller witnesses.
        let mut parents = reverse;
        let mut link = |i: usize, j: usize| {
            edges[i].push(j);
            parents[j].push(i);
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
        if seeds.unbounded_cone() {
            affected.fill(true);
        } else {
            for f in seeds.widening.values().flat_map(|w| &w.functions) {
                affected[rows[&f.entry]] = true;
            }
            pending.extend((0..n).filter(|&i| affected[i]));
            // Alternate complete reverse and forward closures on one queue.
            // Each row is enqueued once and scanned once per direction.
            let mut expand = |queue: &mut Vec<usize>, wave: std::ops::Range<usize>, links: &[Vec<usize>]| {
                for pos in wave {
                    for &j in &links[queue[pos]] {
                        if !affected[j] { affected[j] = true; queue.push(j); }
                    }
                }
            };
            let (mut up, mut down) = (0, 0);
            while up < pending.len() {
                let end = pending.len();
                expand(&mut pending, up..end, &parents);
                // Only a forward wave (up < down) brings in new callee
                // schemes. replay::digests binds *all* callers to the same
                // bounded resident keys. V34 cannot exclude demand (Select).
                // Record outside callers before adding other proof users.
                if up < down && end < pending.len() {
                    seeds.widen("shared_callee_specialization_demand").functions
                        .extend(pending[end..].iter().map(|&j| identity(&self.functions[j])));
                }
                let after_parents = pending.len();
                expand(&mut pending, up..end, &evidence);
                if up < down && after_parents < pending.len() {
                    // Evidence-only dependents of forward-wave callees are also
                    // outside the direct reverse edit cone; record them so
                    // `exact_under_index` stays consistent with the cone.
                    seeds.widen("shared_callee_specialization_demand").functions
                        .extend(pending[after_parents..].iter().map(|&j| identity(&self.functions[j])));
                }
                up = end;
                if up < pending.len() { continue; }
                // Reach every live scheme before looking for outside callers:
                // an internal diamond or SCC does not itself require widening.
                while down < pending.len() {
                    let end = pending.len();
                    expand(&mut pending, down..end, &edges);
                    down = end;
                }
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
        if !edits.is_empty() && let Some(target) = self.header.target() {
            use crate::{ElfPlacement, ImagePlacement};
            use arch_common::AbiId;
            // The launcher cannot select a base. The archive records the actual
            // placement, not whether it was the loader's default for this file.
            let placed = match self.header.semantic_contract.placement {
                ImagePlacement::Elf64 { mode: ElfPlacement::PositionIndependent, load_base, .. } =>
                    Some(("Program::<Elf64>::from_elf_bytes_at", load_base)),
                ImagePlacement::Pe32Plus { load_base, .. } =>
                    Some(("Program::<Pe64>::from_pe_bytes_at", load_base)),
                ImagePlacement::Unmapped | ImagePlacement::Elf64 { mode: ElfPlacement::Fixed, .. }
                | ImagePlacement::Cartridge { .. } | ImagePlacement::MappedBoot { .. } => None,
            };
            if let Some((admit, base)) = placed {
                let (replay, note) = if self.reuse.is_some() {
                    ("Replay::From(\"BASE_INDEX\".into())",
                     " // SCC replay requires the same executable identity. A CLI-built BASE_INDEX falls back to cold analysis in a separate SDK executable.")
                } else {
                    ("Replay::Record", "")
                };
                recommended_commands.push(format!(
                    "ir_sdk: let source = std::path::PathBuf::from(\"PATCHED_IMAGE\"); \
                     let program = {admit}(std::fs::read(&source)?, PlacementRequest::at({base:#x}))?; \
                     let mut request = IndexBuildRequest::new(&program); request.options.replay = {replay}; \
                     let mut output = IndexOutput::new(\"NEW_INDEX\"); output.sources.push(source); \
                     request.output = Some(output); request.build()?;{note}"
                ));
            } else {
                let input = match target.abi_id() {
                    AbiId::SysV => "elf PATCHED_IMAGE",
                    AbiId::Win64 => "pe PATCHED_IMAGE",
                    // The base project cannot authenticate the exported revision's digest.
                    AbiId::Aapcs => "gba --rom PATCHED_IMAGE --project PROJECT_FOR_PATCHED_ROM_SHA1",
                    AbiId::O32 => "n64 PATCHED_IMAGE",
                };
                let source = if self.reuse.is_some() { " --source BASE_INDEX" } else { "" };
                recommended_commands.push(format!("custom-ir index {input} --replay{source} --index-out NEW_INDEX"));
            }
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
            added_calls: added_calls.into_iter().collect(), reuse_cone_sccs, unaffected_components,
            completeness: if seeds.widening.is_empty() { "exact_under_index" } else { "conservatively_widened" },
            conservative_widening: seeds.widening.into_values().collect(),
            recommended_commands,
        })
    }
}

// Keep sorted witness sets borrowed. A cursor slices each list in a row
// at the same ordinal; shorter lists contribute [] on subsequent pages.
struct Window<'a, T>(&'a BTreeSet<T>, usize, usize);

impl<T: Serialize> Serialize for Window<'_, T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.iter().skip(self.1).take(self.2))
    }
}

#[derive(Serialize)]
#[serde(untagged)]
enum MemberRow<'a> {
    Group(&'a [Function<'a>]),
    Function {
        #[serde(flatten)]
        function: Function<'a>,
        #[serde(skip_serializing_if = "Option::is_none")]
        via: Option<Window<'a, Pc>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        witnesses: Option<Window<'a, Witness<'a>>>,
    },
    Gap {
        reason: &'static str,
        functions: Window<'a, Function<'a>>,
        edit_addrs: Window<'a, u64>,
        all_components: bool,
    },
}

#[derive(Serialize)]
struct MemberCursor {
    member_total: usize,
    member_offset: usize,
    next_member_offset: Option<usize>,
}

impl PatchImpact<'_> {
    /// Scope label describing which edges were available during impact analysis.
    pub fn scope(&self) -> &'static str { self.scope }

    /// Completeness label (`"exact_under_index"` or `"conservatively_widened"`).
    pub fn completeness(&self) -> &'static str { self.completeness }

    /// True when no widening reason was recorded under the index and probe.
    pub fn is_exact_under_index(&self) -> bool { self.conservative_widening.is_empty() }

    /// Typed conservative widening reasons (empty iff [`Self::is_exact_under_index`]).
    pub fn widening(&self) -> Vec<ImpactWidening<'_>> {
        self.conservative_widening.iter().map(|w| ImpactWidening {
            reason: w.reason,
            all_components: w.all_components,
            functions: w.functions.iter().map(|f| ImpactFunction { entry: f.entry, name: f.name }).collect(),
            edit_addrs: w.edit_addrs.iter().copied().collect(),
        }).collect()
    }

    pub fn directly_patched_count(&self) -> usize { self.directly_patched_functions.len() }
    pub fn data_readers_count(&self) -> usize { self.data_reader_functions.len() }
    pub fn evidence_dependents_count(&self) -> usize { self.evidence_dependents.len() }
    pub fn transitive_callers_count(&self) -> usize { self.transitive_callers.len() }
    pub fn added_calls_count(&self) -> usize { self.added_calls.len() }

    pub fn reuse_cone_sccs(&self) -> Vec<Vec<ImpactFunction<'_>>> {
        self.reuse_cone_sccs.iter()
            .map(|group| group.iter().map(|f| ImpactFunction { entry: f.entry, name: f.name }).collect())
            .collect()
    }

    pub fn unaffected_components(&self) -> Vec<Vec<ImpactFunction<'_>>> {
        self.unaffected_components.iter()
            .map(|group| group.iter().map(|f| ImpactFunction { entry: f.entry, name: f.name }).collect())
            .collect()
    }

    pub fn recommended_commands(&self) -> &[String] { &self.recommended_commands }

    /// Page rows, or with `(member_offset, member_limit)` page the nested
    /// lists of one row at `offset`. Return the emitted count, whether this
    /// is a single row that can be paged by member, and the borrowed page.
    pub fn page(&self, requested: Option<&str>, offset: usize, limit: usize,
        members: Option<(usize, usize)>) -> Result<(usize, bool, impl Serialize + '_), String> {
        #[derive(Serialize)]
        #[serde(untagged)]
        enum Items<'a> {
            Hits(&'a [Hit<'a>]),
            Dependencies(&'a [Dependency<'a>]),
            Calls(&'a [NewCall]),
            Groups(&'a [Vec<Function<'a>>]),
            Gaps(&'a [Widening<'a>]),
            Commands(&'a [String]),
            Partial([MemberRow<'a>; 1]),
        }
        #[derive(Serialize)]
        struct Page<'a> {
            scope: &'static str,
            completeness: &'static str,
            totals: BTreeMap<&'static str, usize>,
            section: &'static str,
            total: usize,
            offset: usize,
            next_offset: Option<usize>,
            #[serde(flatten)]
            member: Option<MemberCursor>,
            items: Items<'a>,
        }
        // Keep counts and slicing on exactly the same inventory.
        macro_rules! sections {
            ($($name:ident: $kind:ident),+ $(,)?) => {{
                let totals = BTreeMap::from([$( (stringify!($name), self.$name.len()) ),+]);
                let (&section, &total) = match requested {
                    Some(name) => totals.get_key_value(name).ok_or("unknown patch impact section")?,
                    None => totals.iter().max_by_key(|(_, n)| *n).expect("nonempty section directory"),
                };
                if offset > total || limit == 0 || members.is_some() && offset == total {
                    return Err("invalid patch impact page range".into());
                }
                let end = offset.saturating_add(if members.is_some() { 1 } else { limit }).min(total);
                let items = match section {
                    $(stringify!($name) => Items::$kind(&self.$name[offset..end]),)+
                    _ => unreachable!("section came from the directory"),
                };
                (totals, section, total, end, items)
            }};
        }
        let (totals, section, total, end, items) = sections! {
            directly_patched_functions: Hits, data_reader_functions: Hits,
            evidence_dependents: Dependencies, transitive_callers: Dependencies, added_calls: Calls,
            reuse_cone_sccs: Groups, conservative_widening: Gaps, unaffected_components: Groups,
            recommended_commands: Commands,
        };
        let (count, items, member) = if let Some((at, n)) = members {
            let (len, row) = match items {
                Items::Groups([group]) => (group.len(), MemberRow::Group(
                    &group[at.min(group.len())..at.saturating_add(n).min(group.len())])),
                Items::Gaps([gap]) => (gap.functions.len().max(gap.edit_addrs.len()), MemberRow::Gap {
                    reason: gap.reason, all_components: gap.all_components,
                    functions: Window(&gap.functions, at, n), edit_addrs: Window(&gap.edit_addrs, at, n),
                }),
                Items::Hits([hit]) => (hit.witnesses.len(), MemberRow::Function {
                    function: hit.function, via: None, witnesses: Some(Window(&hit.witnesses, at, n)),
                }),
                Items::Dependencies([dep]) => (dep.via.len().max(dep.witnesses.len()), MemberRow::Function {
                    function: dep.function, via: Some(Window(&dep.via, at, n)),
                    witnesses: (!dep.witnesses.is_empty()).then_some(Window(&dep.witnesses, at, n)),
                }),
                Items::Commands(_) | Items::Calls(_) => return Err("patch impact section has no nested members".into()),
                Items::Groups(_) | Items::Gaps(_) | Items::Hits(_) | Items::Dependencies(_) | Items::Partial(_) =>
                    unreachable!("member pages select exactly one row"),
            };
            if at > len || n == 0 { return Err("invalid patch impact member range".into()); }
            let next = at.saturating_add(n).min(len);
            (next - at, Items::Partial([row]), Some(MemberCursor {
                member_total: len, member_offset: at, next_member_offset: (next < len).then_some(next),
            }))
        } else { (end - offset, items, None) };
        let nestable = matches!(items, Items::Hits([_]) | Items::Dependencies([_]) | Items::Groups([_]) | Items::Gaps([_]));
        Ok((count, nestable, Page {
            scope: self.scope, completeness: self.completeness, totals, section, total, offset,
            next_offset: (end < total).then_some(end), member, items,
        }))
    }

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
    use crate::{CallEdge, DataRef, DelegatedAccess, FieldWriter, IndirectRecord};
    use arch_common::MachineTarget;

    fn row(at: u64) -> PublishedSummary {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, at);
        f
    }

    // These synthetic fixtures specify the entire revision's call graph.
    fn unchanged_calls<'a>(index: &'a Index, edits: &[Edit], scopes: &[Scope]) -> Result<PatchImpact<'a>, String> {
        index.patch_impact_with_probe(edits, scopes, &[], Some(ImpactProbe {
            admission: Ok(()), loader_root: None, initial_bytes: Default::default(),
            discover: &mut |pc| Ok(calls(index.functions.iter().find(|r| r.entry == pc).expect("fixture root")).collect()),
        }))
    }

    #[test]
    fn exposure_uses_stored_width_mode_and_contiguous_unaligned_windows_in_both_images() -> Result<(), String> {
        for (target, entry, word) in [
            (MachineTarget::X86_SYSV, Pc(0, 0x401234), 0x401234u64.to_be_bytes().to_vec()),
            (MachineTarget::X86_WIN64, Pc(0, 0x140001234), 0x140001234u64.to_le_bytes().to_vec()),
            (MachineTarget::GBA, Pc(1, 0x08001002), 0x08001003u32.to_le_bytes().to_vec()),
            (MachineTarget::GBA, Pc(0, 0x08002000), 0x08002000u32.to_be_bytes().to_vec()),
            (MachineTarget::MIPS_O32, Pc(0, 0xffff_ffff_8000_1000), 0x80001000u32.to_be_bytes().to_vec()),
        ] {
            let mut f = row(entry.1);
            f.edit_identity().entry = entry;
            let mut index = Index { functions: vec![f, row(90)], ..Default::default() };
            let (isa, abi) = target.identity();
            index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
            for old in [false, true] {
                for gap in [0, 1] {
                    let mut images: [Vec<(u64, &[u8])>; 2] = Default::default();
                    images[usize::from(!old)] = vec![(7, &word[..1]), (8, &word[1..2]), (9 + gap, &word[2..])];
                    let probe = ImpactProbe { admission: Ok(()), loader_root: None, initial_bytes: images, discover: &mut |_| Ok(vec![]) };
                    // One edit overlaps the unaligned word; the adjacent
                    // byte at 6 must not claim the same exposure.
                    let report = index.patch_impact_with_probe(&[(6, 7, false), (8, 9, false)], &[], &[], Some(probe))?;
                    if gap == 0 {
                        let hit = report.conservative_widening.iter().find(|w| w.reason == "patched_entry_pointer").expect("entry");
                        assert!(hit.all_components);
                        assert_eq!(hit.functions.iter().map(|f| f.entry).collect::<Vec<_>>(), [entry]);
                        assert_eq!(hit.edit_addrs, BTreeSet::from([8]));
                        assert!(report.unaffected_components.is_empty());
                    } else {
                        assert_eq!(report.completeness, "exact_under_index");
                        assert!(report.reuse_cone_sccs.is_empty());
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn coverage_requires_the_entire_edit_and_keeps_code_data_aliases() -> Result<(), String> {
        let mut reader = row(90);
        reader.edit_local().accesses.push(Access { base: 11, width: 16, address_bits: 64, ..Default::default() });
        let index = Index { functions: vec![row(10), row(14), reader], ..Default::default() };
        let scopes = [(Pc(0, 14), 14, 20), (Pc(0, 10), 10, 14), (Pc(0, 90), 90, 92)];
        let edit = [(12, 14, true)];
        let missing = index.patch_impact(&edit, &scopes)?;
        assert!(missing.unaffected_components.is_empty());
        assert!(missing.conservative_widening.iter().any(|w| w.reason == "revision_probe_unavailable" && w.all_components));
        let shared = unchanged_calls(&index, &edit, &[(Pc(0, 14), 12, 20), scopes[1], scopes[2]])?;
        assert_eq!(shared.directly_patched_functions.iter().map(|h| h.function.entry).collect::<Vec<_>>(), [Pc(0,10), Pc(0,14)]);
        let r = unchanged_calls(&index, &edit, &scopes)?;
        assert_eq!(r.directly_patched_functions.iter().map(|h| h.function.entry).collect::<Vec<_>>(), [Pc(0,10)]);
        assert_eq!(r.data_reader_functions[0].function.entry, Pc(0,90));
        assert_eq!(r.unaffected_components[0][0].entry, Pc(0,14));
        assert_eq!(unchanged_calls(&index, &[(12, 20, true)], &scopes)?.completeness, "exact_under_index");
        let gap = unchanged_calls(&index, &[(12, 21, true)], &scopes)?;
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
        let w = hit.witnesses.iter().find(|w| w.ref_kind == "table_word").expect("dispatch word witness");
        assert_eq!((w.ref_kind, w.address, w.source_pc), ("table_word", 1016, Some(Pc(0,12))));
        assert_eq!(report.evidence_dependents[0].function.entry, Pc(0,20));
        assert_eq!(report.conservative_widening[0].reason, "patched_dispatch_word");
        assert_eq!(report.conservative_widening[0].edit_addrs, BTreeSet::from([1023]));
        assert!(report.unaffected_components.is_empty());
        // Retaining one slot does not prove that the next one is absent.
        assert_dispatch(&index, 1024, "dispatch_extent_unknown")?;
        Ok(())
    }

    fn dispatch_index(origin: SiteOrigin, location: Option<u64>) -> Index {
        let mut reader = row(10);
        reader.edit_joined().indirect_sites = Some(vec![IndirectRecord {
            kind: SiteKind::ComputedCall, origin, block: Some(0), source: None, location,
            completeness: Completeness::Exhaustive, reason: None, targets: vec![Pc(0,20), Pc(0,30)], evidence: Default::default(),
        }]);
        let mut index = Index { functions: vec![reader, row(20), row(30), row(40)], ..Default::default() };
        let (isa, abi) = MachineTarget::X86_SYSV.identity();
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
        index
    }

    fn assert_dispatch(index: &Index, addr: u64, kind: &str) -> Result<(), String> {
        let report = index.patch_impact(&[(addr, addr + 1, false)], &[])?;
        assert_eq!(report.completeness, "conservatively_widened");
        assert!(report.conservative_widening.iter().any(|w| w.reason == "patched_dispatch_word"
            && w.all_components && w.edit_addrs.contains(&addr)));
        assert!(report.unaffected_components.is_empty());
        let reader = &report.data_reader_functions[0];
        assert_eq!(reader.function.entry, Pc(0, 10));
        assert!(reader.witnesses.iter().any(|w| w.ref_kind == kind));
        Ok(())
    }

    #[test]
    fn table_extents_are_not_inferred_from_word_size_target_count_or_names() -> Result<(), String> {
        for origin in [SiteOrigin::Table, SiteOrigin::TableRun] {
            let mut index = dispatch_index(origin, Some(1000));
            assert_dispatch(&index, 1007, "dispatch_load")?;
            assert_dispatch(&index, 1009, "dispatch_extent_unknown")?;
            assert!(unchanged_calls(&index, &[(999, 1000, false)], &[])?.reuse_cone_sccs.is_empty());
            for (base, size) in [(1000, 0), (1000, 1), (1000, 8), (992, 16)] {
                index.objects = vec![ObjectName { base, size, ..Default::default() }];
                for addr in [1009, 1016] {
                    assert_dispatch(&index, addr, "dispatch_extent_unknown")?;
                }
            }
            index.objects[0] = ObjectName { base: 1000, size: 24, ..Default::default() };
            assert_dispatch(&index, 1017, "dispatch_load")?;
            assert_dispatch(&index, 1024, "dispatch_extent_unknown")?;
        }
        let mut unknown = dispatch_index(SiteOrigin::Field, Some(1000));
        unknown.header = Default::default();
        assert_dispatch(&unknown, 1000, "dispatch_load")
    }

    #[test]
    fn matching_strides_widen_but_only_a_bound_producer_can_exclude_cells() -> Result<(), String> {
        let mut index = dispatch_index(SiteOrigin::Table, Some(1000));
        let source = Pc(0, 12);
        index.functions[0].edit_local().accesses.push(Access {
            base: 1000, stride: 8, width: 64, address_bits: 64, bounds: Some((0, 1)), source: Some(source), ..Default::default()
        });
        assert_dispatch(&index, 1009, "strided_read")?;
        assert_dispatch(&index, 1016, "dispatch_extent_unknown")?;
        let site = &mut index.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
        site.evidence.load_source = Some(source);
        site.source = Some(Pc(0, 13));
        index.functions[0].edit_joined().calls.push(CallEdge {
            target: Pc(0,20), source: Pc(0,13), kind: EdgeKind::IndirectTable, location: Some(1000),
            reads: None, args: Vec::new(),
        });
        assert_dispatch(&index, 1009, "strided_read")?;
        assert!(unchanged_calls(&index, &[(1016, 1017, false)], &[])?.reuse_cone_sccs.is_empty());
        // A budget interruption cannot leave the replacement target unaffected.
        let mut seeds = Seeds::default();
        seeds.data(&index, &[(1009, 1010, false)], &mut 0);
        assert!(seeds.widening["strided_budget_hit"].all_components);

        let mut ordinary = dispatch_index(SiteOrigin::Field, Some(2000));
        let access = &mut index.functions[0].edit_local().accesses[0];
        access.offset = 8;
        ordinary.functions[0].edit_local().accesses.push(access.clone());
        assert_eq!(unchanged_calls(&ordinary, &[(1017, 1018, false)], &[])?.completeness, "exact_under_index");
        ordinary.functions[0].edit_local().accesses[0].type_hint = Some(FieldType::Code);
        assert_dispatch(&ordinary, 1017, "strided_read")?;
        let mut field = dispatch_index(SiteOrigin::Field, Some(1000));
        field.functions[0].edit_local().accesses.push(access.clone());
        assert_dispatch(&field, 1017, "strided_read")?;
        // A singleton takes the material join, not visit_strided.
        field.functions[0].edit_local().accesses[0].bounds = Some((1, 1));
        assert_dispatch(&field, 1017, "dispatch_load")
    }

    #[test]
    fn shifted_singleton_is_classified_at_the_concrete_dispatch_cell() -> Result<(), String> {
        let mut index = dispatch_index(SiteOrigin::Field, Some(1016));
        let source = Pc(0, 12);
        index.functions[0].edit_local().accesses.push(Access {
            base: 1000, offset: 8, stride: 8, bounds: Some((1, 1)), width: 64, address_bits: 64,
            source: Some(source), ..Default::default()
        });
        let report = index.patch_impact(&[(1017, 1018, false)], &[])?;
        // The site's separate location witness has no load PC.
        let load = report.data_reader_functions[0].witnesses.iter()
            .find(|w| w.source_pc == Some(source)).expect("singleton read");
        assert_eq!((load.address, load.ref_kind), (1016, "dispatch_load"));
        Ok(())
    }

    #[test]
    fn writer_cell_intersections_respect_gaps_bounds_and_unbounded_counts() -> Result<(), String> {
        let mut index = dispatch_index(SiteOrigin::Field, None);
        let writer = FieldWriter {
            function: Pc(0, 30), source: None, block: 1, instruction: 0, target: Pc(0, 20),
            base: 1000, stride: 16, count: Some(2), parameter: None, conditions: Default::default(),
        };
        let set = |index: &mut Index, writer| {
            index.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].evidence.writers = vec![writer];
        };
        set(&mut index, writer);
        assert_dispatch(&index, 1023, "dispatch_load")?;
        for addr in [999, 1008, 1015, 1024, 1032] {
            assert!(unchanged_calls(&index, &[(addr, addr + 1, false)], &[])?.reuse_cone_sccs.is_empty());
        }
        set(&mut index, FieldWriter { count: None, ..writer });
        assert_dispatch(&index, 1001 + 16 * 4096, "dispatch_load")?;
        assert!(unchanged_calls(&index, &[(1008, 1016, false)], &[])?.reuse_cone_sccs.is_empty());
        set(&mut index, FieldWriter { base: u64::MAX - 20, count: Some(u64::MAX), ..writer });
        assert_dispatch(&index, u64::MAX - 1, "dispatch_load")?;
        assert!(unchanged_calls(&index, &[(0, 1, false)], &[])?.reuse_cone_sccs.is_empty());
        Ok(())
    }

    #[test]
    fn recommended_commands_select_a_valid_input_for_each_abi() -> Result<(), String> {
        for (target, input) in [
            (MachineTarget::X86_SYSV, "elf PATCHED_IMAGE"),
            (MachineTarget::X86_WIN64, "pe PATCHED_IMAGE"),
            (MachineTarget::GBA, "gba --rom PATCHED_IMAGE --project PROJECT_FOR_PATCHED_ROM_SHA1"),
            (MachineTarget::MIPS_O32, "n64 PATCHED_IMAGE"),
        ] {
            let (isa, abi) = target.identity();
            let mut index = Index::default();
            index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, Default::default());
            let commands = index.patch_impact(&[(1, 2, false)], &[])?.recommended_commands;
            assert_eq!(commands, [format!("custom-ir index {input} --replay --index-out NEW_INDEX")]);
        }
        Ok(())
    }

    #[test]
    fn relocatable_rebuilds_keep_the_indexed_base_and_replay_policy() -> Result<(), String> {
        use crate::{ElfPlacement, ImagePlacement, PeLoaderModel, PltGotModel, RelroModel};
        for (target, placement, loader) in [
            (MachineTarget::X86_SYSV, ImagePlacement::Elf64 {
                mode: ElfPlacement::PositionIndependent, load_base: 0x4000_0000,
                relro: RelroModel::ProtectedFullPages, pltgot: PltGotModel::BoundPltMutableResolverSlots,
            }, "from_elf_bytes_at"),
            (MachineTarget::X86_WIN64, ImagePlacement::Pe32Plus {
                load_base: 0x1_8000_0000, loader: PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
            }, "from_pe_bytes_at"),
        ] {
            let (isa, abi) = target.identity();
            let mut index = Index::default();
            index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), isa, abi, placement);
            for (reuse, policy) in [(None, "Replay::Record"), (Some(Default::default()), "Replay::From(\"BASE_INDEX\"")] {
                index.reuse = reuse;
                let impact = index.patch_impact(&[(1, 2, false)], &[])?;
                let [hint] = impact.recommended_commands() else { panic!("expected one rebuild recommendation") };
                assert!(!hint.contains("custom-ir index"));
                assert!(hint.contains(loader) && hint.contains(&format!("PlacementRequest::at({:#x})", placement.load_base())));
                assert!(hint.contains("std::fs::read(&source)") && hint.contains("output.sources.push(source)"));
                assert!(hint.contains(policy));
                assert_eq!(hint.contains("same executable identity"), index.reuse.is_some());
                assert_eq!(hint.contains("cold analysis"), index.reuse.is_some());
            }
        }
        Ok(())
    }

    #[test]
    fn shared_demand_crosses_proof_users_and_their_callees_without_creating_witnesses() -> Result<(), String> {
        let entries = [10, 20, 30, 40, 50, 60, 70, 80];
        let mut functions = entries.map(row);
        // 10 -> 20 <- 30, then proof user 40 of 30, then 40 <- 50 -> 60 <- 70.
        for (caller, target) in [(0, 20), (2, 20), (4, 40), (4, 60), (6, 60)] {
            functions[caller].edit_call_facts().direct.push((0, Pc(0, target), None));
        }
        functions[3].edit_local().delegated_accesses.push(DelegatedAccess {
            callee: Pc(0,30), leaf: Pc(0,30), tail: Vec::new(), block: 0, leaf_site: (0,0), leaf_source: None, leaf_field: None,
            access: Access { base: 500, width: 8, address_bits: 64, ..Default::default() },
        });
        let index = Index { functions: functions.into(), ..Default::default() };
        let scopes = entries.map(|at| (Pc(0, at), at, at + 1));
        let report = unchanged_calls(&index, &[(10,11,true)], &scopes)?;
        assert!(report.transitive_callers.is_empty() && report.evidence_dependents.is_empty());
        assert_eq!(report.unaffected_components.iter().flatten().map(|f| f.entry.1).collect::<Vec<_>>(), [80]);
        let gap = &report.conservative_widening[0];
        assert_eq!(gap.reason, "shared_callee_specialization_demand");
        assert_eq!(gap.functions.iter().map(|f| f.entry.1).collect::<Vec<_>>(), [30, 70]);
        Ok(())
    }

    #[test]
    fn forward_wave_evidence_only_dependent_records_widening() -> Result<(), String> {
        let entries = [10, 20, 30, 40];
        let mut functions = entries.map(row);
        // 10 calls 20; 30 depends only via evidence on 20 (no caller edge from 30 -> 20).
        functions[0].edit_call_facts().direct.push((0, Pc(0, 20), None));
        functions[2].edit_local().delegated_accesses.push(DelegatedAccess {
            callee: Pc(0, 20), leaf: Pc(0, 20), tail: Vec::new(), block: 0, leaf_site: (0, 0), leaf_source: None, leaf_field: None,
            access: Access { base: 500, width: 8, address_bits: 64, ..Default::default() },
        });
        let index = Index { functions: functions.into(), ..Default::default() };
        let scopes = entries.map(|at| (Pc(0, at), at, at + 1));
        let report = unchanged_calls(&index, &[(10, 11, true)], &scopes)?;
        assert!(!report.is_exact_under_index());
        let reasons = report.widening();
        assert_eq!(reasons.len(), 1);
        assert_eq!(reasons[0].reason, "shared_callee_specialization_demand");
        assert_eq!(reasons[0].functions.iter().map(|f| f.entry.1).collect::<Vec<_>>(), [30]);
        assert_eq!(report.unaffected_components().iter().flatten().map(|f| f.entry.1).collect::<Vec<_>>(), [40]);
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
        let scopes = [10, 20, 30, 40].map(|at| (Pc(0, at), at, at + 1));
        let report = unchanged_calls(&index, &[(10,11,true)], &scopes)?;
        assert!(report.evidence_dependents.iter().any(|d| d.function.entry == Pc(0,20) && d.via.contains(&Pc(0,10))));
        assert!(report.transitive_callers.iter().any(|d| d.function.entry == Pc(0,30) && d.via.contains(&Pc(0,20))));
        assert_eq!(report.reuse_cone_sccs[1].iter().map(|f| f.entry).collect::<Vec<_>>(), [Pc(0,20), Pc(0,30)]);
        assert_eq!(report.unaffected_components[0][0].entry, Pc(0,40));
        Ok(())
    }
}
