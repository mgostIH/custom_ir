use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}, ops::Range};

use ir_analysis::Pc;
use serde::Serialize;

use super::{FnName, Index, Names, NameTier, hex_address};
use crate::{CallArgValue, CallSiteArg, DataRef, EdgeKind, PublishedSummary};
use crate::display::Offset;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum XrefKind { Read, Write, Operand, CallArgument, CallArgumentValue, ImportTarget, CallTarget, StaticCallCandidate, HumanCallHint, ObservedCall, IndirectCallTarget }

use XrefKind as Kind;

impl XrefKind {
    /// Human-readable label for this cross-reference category.
    pub fn text(self) -> &'static str {
        match self {
            Self::Read => "read", Self::Write => "write", Self::Operand => "address operand",
            Self::CallArgument => "call argument (address evidence)",
            Self::CallArgumentValue => "call argument value (unproven numeric match)",
            Self::ImportTarget => "import target", Self::CallTarget => "call target",
            Self::IndirectCallTarget => "indirect call target candidate",
            Self::StaticCallCandidate => "static call candidate", Self::HumanCallHint => "human call hint",
            Self::ObservedCall => "observed call",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum XrefStrideGeometry {
    #[default]
    None,
    Singleton,
    Bounded,
    BoundedWrapping,
    Unbounded,
}

use XrefStrideGeometry as StrideGeometry;

/// Structured cross-reference report preserving witness-cap and truncation counters
/// alongside ranked [`XrefRow`] entries.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct XrefReport {
    pub address: u64,
    pub rows: Vec<XrefRow>,
    pub omitted_possible_strided: usize,
    pub omitted_non_exact: usize,
    pub truncated_functions: usize,
    pub call_args_truncated_functions: usize,
}

/// Typed cross-reference entry returned by [`Index::xref_rows`] and
/// [`WorkspaceSession::xref_rows`](crate::WorkspaceSession::xref_rows).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct XrefRow {
    pub function: Pc,
    pub function_name: String,
    pub addr: u64,
    pub source: Option<Pc>,
    pub kind: XrefKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stride: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bounds: Option<(u64, u64)>,
    #[serde(skip_serializing_if = "is_no_stride")]
    pub geometry: XrefStrideGeometry,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub block: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub confidence: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub edge_kind: Option<EdgeKind>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conditions: Option<crate::CodePtrConditions>,
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub places: u8,
    #[serde(skip_serializing_if = "crate::is_false")]
    pub guarded: bool,
    pub exact: bool,
    pub possible_strided: bool,
}

impl XrefRow {
    fn from_pair(function: &PublishedSummary, reference: Reference) -> Self {
        Self {
            function: function.entry,
            function_name: function.name.clone(),
            addr: reference.addr,
            source: reference.source,
            kind: reference.kind,
            stride: reference.stride,
            bounds: reference.bounds,
            geometry: reference.geometry,
            block: reference.block,
            confidence: reference.confidence,
            edge_kind: reference.edge_kind,
            conditions: reference.conditions,
            places: reference.places,
            guarded: reference.guarded,
            exact: reference.exact(),
            possible_strided: reference.possible_strided(),
        }
    }

    fn as_reference(&self) -> Reference {
        Reference {
            addr: self.addr,
            source: self.source,
            kind: self.kind,
            stride: self.stride,
            bounds: self.bounds,
            geometry: self.geometry,
            block: self.block,
            confidence: self.confidence,
            edge_kind: self.edge_kind,
            conditions: self.conditions,
            places: self.places,
            guarded: self.guarded,
        }
    }

    /// Format this cross-reference row as a single human-readable line.
    pub fn display_line(&self) -> String {
        format!("{} {} {}", self.function_name, self.function, self.as_reference())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Reference {
    addr: u64,
    source: Option<Pc>,
    kind: Kind,
    #[serde(skip_serializing_if = "Option::is_none")]
    stride: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bounds: Option<(u64, u64)>,
    #[serde(skip_serializing_if = "is_no_stride")]
    geometry: StrideGeometry,
    #[serde(skip_serializing_if = "Option::is_none")]
    block: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    confidence: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    edge_kind: Option<EdgeKind>,
    #[serde(skip_serializing_if = "Option::is_none")]
    conditions: Option<crate::CodePtrConditions>,
    #[serde(skip_serializing_if = "crate::is_zero")]
    places: u8,
    #[serde(skip_serializing_if = "crate::is_false")]
    guarded: bool,
}

fn is_no_stride(geometry: &StrideGeometry) -> bool {
    *geometry == StrideGeometry::None
}

impl Reference {
    fn possible_strided(self) -> bool {
        matches!(self.geometry, StrideGeometry::BoundedWrapping | StrideGeometry::Unbounded)
    }

    fn bounded_strided(self) -> bool {
        self.geometry == StrideGeometry::Bounded
    }

    fn exact(self) -> bool {
        matches!(self.geometry, StrideGeometry::None | StrideGeometry::Singleton) && match self.kind {
            Kind::Read | Kind::Write | Kind::Operand | Kind::CallArgument
            | Kind::ImportTarget | Kind::CallTarget | Kind::ObservedCall => true,
            Kind::IndirectCallTarget => self.confidence == Some("exhaustive"),
            Kind::CallArgumentValue | Kind::StaticCallCandidate | Kind::HumanCallHint => false,
        }
    }

    fn rank(self) -> u8 {
        if self.exact() { 0 } else if self.possible_strided() { 2 } else { 1 }
    }

    fn new(addr: u64, source: Option<Pc>, kind: Kind) -> Self {
        Self { addr, source, kind, stride: None, bounds: None, geometry: StrideGeometry::None, block: None, confidence: None, edge_kind: None, conditions: None, places: 0, guarded: false }
    }

    fn call(owner: &PublishedSummary, edge: &crate::CallEdge, import: bool) -> Option<Self> {
        let confidence = edge.kind.indirect_confidence();
        let kind = if edge.kind == EdgeKind::StaticCall { Kind::StaticCallCandidate }
            else if edge.kind == EdgeKind::HumanCall { Kind::HumanCallHint }
            else if confidence.is_some() { Kind::IndirectCallTarget }
            else if !edge.kind.is_call() { return None; }
            else if !edge.kind.is_direct() { Kind::ObservedCall }
            else if import { Kind::ImportTarget }
            else { Kind::CallTarget };
        let conditions = confidence.and_then(|_| {
            let mut merged = crate::CodePtrConditions { initial_data_section: edge.kind == EdgeKind::IndirectInitialData, ..Default::default() };
            for site in super::edge_sites(owner, edge) {
                let c = site.evidence.conditions;
                if matches!(edge.kind, EdgeKind::IndirectAbi | EdgeKind::IndirectLinked | EdgeKind::IndirectInitialData) {
                    merged.open_call_preservation |= c.open_call_preservation;
                    merged.stack_frame |= c.stack_frame;
                    merged.observed_vptr_stability |= c.observed_vptr_stability;
                }
                merged.linked_library |= c.linked_library;
                merged.declared_body |= c.declared_body;
                merged.proved_receipt |= c.proved_receipt;
            }
            (!merged.is_empty()).then_some(merged)
        });
        Some(Self { confidence, edge_kind: Some(edge.kind), conditions, ..Self::new(edge.target.1, Some(edge.source), kind) })
    }

    fn unsourced_call(site: &crate::IndirectRecord, addr: u64) -> Self {
        Self {
            block: site.block,
            confidence: Some(match site.completeness {
                crate::Completeness::Exhaustive => "exhaustive",
                crate::Completeness::Corroborated => "corroborated",
                crate::Completeness::Open => "open",
            }),
            conditions: (!site.evidence.conditions.is_empty()).then_some(site.evidence.conditions),
            ..Self::new(addr, None, Kind::IndirectCallTarget)
        }
    }
}

pub(super) fn exact_call(f: &PublishedSummary, matches: impl Fn(Pc) -> bool) -> bool {
    f.joined().calls.iter().any(|edge| matches(edge.target) && Reference::call(f, edge, false).is_some_and(Reference::exact))
        || super::unsourced_calls(f).any(|site| site.completeness == crate::Completeness::Exhaustive
            && site.targets.iter().copied().any(&matches))
}

impl std::fmt::Display for Reference {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(stride) = self.stride {
            write!(out, "possible strided {} (origin={:#x}, stride={stride}, index=", self.kind.text(), self.addr)?;
            match self.bounds {
                Some((lo, hi)) => write!(out, "{lo}..={hi}")?,
                None => out.write_str("unbounded")?,
            }
            out.write_str(")")?;
        } else {
            out.write_str(self.kind.text())?;
        }
        if let Some(confidence) = self.confidence { write!(out, " [{confidence}]")?; }
        match self.places {
            0 => (),
            1 => out.write_str(" [may-touch]")?,
            n => write!(out, " [may-touch: one of {n} places]")?,
        }
        if self.guarded { out.write_str(" [guarded-effects]")?; }
        write!(out, " at {}", location(self.source))?;
        if let Some(block) = self.block { write!(out, " (block {block})")?; }
        if let Some(kind) = self.edge_kind { write!(out, " [{kind}]")?; }
        if let Some(conditions) = self.conditions { write!(out, " [{conditions}]")?; }
        Ok(())
    }
}

fn classify_stride(access: &crate::Access, form: crate::globals::Form) -> StrideGeometry {
    if access.stride == 0 {
        StrideGeometry::None
    } else {
        match access.bounds {
            Some((lo, hi)) if lo == hi => StrideGeometry::Singleton,
            Some(_) if form.progression(access).is_some() => StrideGeometry::Bounded,
            Some(_) => StrideGeometry::BoundedWrapping,
            None => StrideGeometry::Unbounded,
        }
    }
}

fn call_arg_corroborated(row: &PublishedSummary, addr: u64, source: Option<Pc>) -> bool {
    row.local().data_refs.binary_search(&DataRef { addr, source }).is_ok()
        || row.local().accesses.iter().any(|a| a.source == source && a.direct_addr() == Some(addr))
}

fn accesses(row: &PublishedSummary, point: Option<u64>) -> impl Iterator<Item = Reference> + '_ {
    row.local().accesses.iter().filter_map(move |access| {
        if access.cell { return None; }
        let form = crate::globals::Form::validate(access).ok()?;
        let addr = form.coordinate(access, access.offset);
        let bytes = u64::from(access.width).div_ceil(8);
        if let Some(point) = point {
            let hit = if access.stride != 0 {
                form.strided_hits(access, point)
            } else {
                point.checked_sub(addr).is_some_and(|delta| delta < bytes)
            };
            if !hit { return None; }
        }
        let geometry = classify_stride(access, form);
        let kind = if access.write { Kind::Write } else { Kind::Read };
        Some(Reference { stride: (access.stride != 0).then_some(access.stride), bounds: access.bounds, geometry,
            places: access.places, guarded: access.guarded,
            ..Reference::new(addr, access.source, kind) })
    })
}

fn operands(row: &PublishedSummary) -> impl Iterator<Item = Reference> + '_ {
    row.local().data_refs.iter().map(|reference| Reference::new(reference.addr, reference.source, Kind::Operand))
}

fn arguments(row: &PublishedSummary, addr: u64) -> impl Iterator<Item = Reference> + '_ {
    row.joined().calls.iter().flat_map(move |edge| edge.args.iter().filter_map(move |arg| {
        let CallArgValue::Const { v } = arg.value else { return None };
        if v != addr { return None; }
        let source = Some(edge.source);
        let kind = if call_arg_corroborated(row, addr, source) { Kind::CallArgument } else { Kind::CallArgumentValue };
        Some(Reference::new(addr, source, kind))
    }))
}

fn import_targets<'a>(row: &'a PublishedSummary, imports: &'a BTreeSet<u64>) -> impl Iterator<Item = Reference> + 'a {
    row.joined().calls.iter().filter(|edge| imports.contains(&edge.target.1)).filter_map(|edge| Reference::call(row, edge, true))
        .chain(super::unsourced_calls(row).flat_map(|site| site.targets.iter().filter(|pc| imports.contains(&pc.1))
            .map(|pc| Reference::unsourced_call(site, pc.1))))
}

fn write_json(out: &mut impl Write, value: &impl Serialize) -> io::Result<()> {
    crate::display::write_address_json(&mut *out, value).map_err(io::Error::other)?;
    writeln!(out)
}

#[derive(Clone, Debug, Serialize)]
pub struct ReferencePoint {
    pub address: u64,
    /// Exclusive end address (`address + 1` for point operands/args, `address + access_bytes` for direct memory ops).
    pub end: u64,
    pub owner: Pc,
    pub owner_name: String,
    pub kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub block: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub width: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stride: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bounds: Option<(u64, u64)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub geometry: Option<&'static str>,
    pub exact: bool,
    pub possible_strided: bool,
    #[serde(skip_serializing_if = "crate::is_zero")]
    pub places: u8,
    #[serde(skip_serializing_if = "crate::is_false")]
    pub guarded: bool,
}

/// Read-only reference projection used by image-backed literal and pointer search.
/// Direct/point/singleton entries are sorted by `address` so callers perform a single-pass
/// interval/point join without invoking `--xrefs` per literal; non-singleton strided accesses
/// live in `strided` and are queried separately as possible geometric overlaps.
#[derive(Clone, Debug, Default)]
pub struct LiteralJoinIndex {
    pub references: Vec<ReferencePoint>,
    strided: Vec<(ReferencePoint, crate::Access)>,
    max_span_back: u64,
    pub table_words: BTreeMap<u64, Vec<(u64, u16, Pc)>>,
    pub function_entries: BTreeSet<Pc>,
    pub truncated_functions: usize,
    pub call_args_truncated_functions: usize,
}

impl LiteralJoinIndex {
    /// The end of an object (or a one-byte point at u64::MAX) need not fit in u64.
    pub(super) fn material_overlaps(&self, start: u64, end: u128) -> impl Iterator<Item = &ReferencePoint> {
        let floor = start.saturating_sub(self.max_span_back);
        let lo = self.references.partition_point(|r| r.address < floor);
        self.references[lo..].iter().take_while(move |r| u128::from(r.address) < end)
            .filter(move |r| r.address >= start || start - r.address < material_width(r))
    }

    /// Check whether any material (direct, singleton, operand, or corroborated call-arg)
    /// reference overlaps `[lit_start, lit_end)` without cloning witness rows.
    pub fn has_material_reference(&self, lit_start: u64, lit_end: u64) -> bool {
        self.material_overlaps(lit_start, u128::from(lit_end).max(u128::from(lit_start) + 1)).next().is_some()
    }

    /// Collect up to `cap` material references overlapping `[lit_start, lit_end)`, returning
    /// `(witnesses, total_count)`. Only clones retained rows.
    pub fn material_references(&self, lit_start: u64, lit_end: u64, cap: usize) -> (Vec<ReferencePoint>, usize) {
        let mut points = self.material_overlaps(lit_start, u128::from(lit_end).max(u128::from(lit_start) + 1));
        let kept: Vec<_> = points.by_ref().take(cap).cloned().collect();
        let total = kept.len() + points.count();
        (kept, total)
    }

    /// Collect up to `cap` non-singleton strided accesses whose geometry can overlap
    /// `[lit_start, lit_end)`, bounded by the shared query-wide `work_budget`.
    /// Returns `(witnesses, total_count, incomplete)`.
    pub fn overlapping_strided(
        &self,
        lit_start: u64,
        lit_end: u64,
        cap: usize,
        work_budget: &mut usize,
    ) -> (Vec<ReferencePoint>, usize, bool) {
        let mut total = 0usize;
        let mut kept = Vec::new();
        let incomplete = self.visit_strided(lit_start, lit_end, work_budget, |point| {
            total += 1;
            if kept.len() < cap { kept.push(point.clone()); }
        });
        (kept, total, incomplete)
    }

    pub(super) fn strided_reads(&self) -> impl Iterator<Item = &ReferencePoint> {
        self.strided.iter().filter(|(_, access)| !access.write).map(|(point, _)| point)
    }

    pub(super) fn visit_strided(
        &self, lit_start: u64, lit_end: u64, work_budget: &mut usize, mut hit: impl FnMut(&ReferencePoint),
    ) -> bool {
        let lit_end = lit_end.max(lit_start.saturating_add(1));
        let span_len = lit_end.saturating_sub(lit_start).max(1);
        let mut incomplete = false;
        for (point, access) in &self.strided {
            let Ok(form) = crate::globals::Form::validate(access) else { continue };
            let cost = if !access.cell && form.progression(access).is_some() {
                1usize
            } else {
                let width_bytes = u64::from(access.width).div_ceil(8).max(1);
                usize::try_from(span_len.saturating_mul(width_bytes)).unwrap_or(usize::MAX).max(1)
            };
            if cost > *work_budget {
                *work_budget = 0;
                incomplete = true;
                break;
            }
            *work_budget -= cost;
            match form.strided_hits_range(access, lit_start, lit_end) {
                Some(true) => hit(point),
                Some(false) => {}
                None => incomplete = true,
            }
        }
        incomplete
    }
}

// `ReferencePoint::end` saturates for display. Keep the final byte of a
// multi-byte access at the top of the address space in the interval join.
fn material_width(point: &ReferencePoint) -> u64 {
    u64::from(point.width.unwrap_or(8)).div_ceil(8).max(1)
}

struct CollectedXrefs<'a> {
    addr: u64,
    target: Option<Pc>,
    rows: Vec<(&'a PublishedSummary, Reference)>,
    omitted: usize,
    omitted_non_exact: usize,
    truncated_functions: usize,
    call_args_truncated_functions: usize,
}

impl Index {
    pub fn literal_join_index(&self) -> LiteralJoinIndex {
        self.join_references(false, |_, _, _| "read")
    }

    /// Classify reads at the emitted address: the concrete cell for a
    /// singleton, the zero-index coordinate for a non-singleton stride.
    pub(super) fn join_references(&self, delegated: bool, read_kind: impl Fn(Pc, &crate::Access, u64) -> &'static str) -> LiteralJoinIndex {
        let mut references = Vec::new();
        let mut strided = Vec::new();
        let mut function_entries = BTreeSet::new();
        let mut truncated_functions = 0usize;
        let mut call_args_truncated_functions = 0usize;
        let step = Index::slot_word_bytes(&self.header);
        for f in &self.functions {
            function_entries.insert(f.entry);
            if f.local().data_refs_truncated { truncated_functions += 1; }
            if f.local().call_args_truncated { call_args_truncated_functions += 1; }
            let local = f.local();
            let projected = delegated.then_some(&local.delegated_accesses).into_iter().flatten().map(|d| &d.access);
            for access in local.accesses.iter().chain(projected) {
                if access.cell { continue; }
                let Ok(form) = crate::globals::Form::validate(access) else { continue };
                let addr = form.coordinate(access, access.offset);
                let bytes = u64::from(access.width).div_ceil(8).max(1);
                let geometry = classify_stride(access, form);
                let possible_strided = matches!(geometry, StrideGeometry::BoundedWrapping | StrideGeometry::Unbounded);
                let exact = matches!(geometry, StrideGeometry::None | StrideGeometry::Singleton);
                let geo_label = match geometry {
                    StrideGeometry::None => None,
                    StrideGeometry::Singleton => Some("singleton"),
                    StrideGeometry::Bounded => Some("bounded"),
                    StrideGeometry::BoundedWrapping => Some("bounded_wrapping"),
                    StrideGeometry::Unbounded => Some("unbounded"),
                };
                let is_singleton = geometry == StrideGeometry::Singleton;
                let concrete_addr = if is_singleton {
                    form.singleton_address(access).unwrap_or(addr)
                } else {
                    addr
                };
                let point = ReferencePoint {
                    address: concrete_addr,
                    end: if access.stride == 0 || is_singleton {
                        concrete_addr.saturating_add(bytes)
                    } else {
                        concrete_addr.saturating_add(1)
                    },
                    owner: f.entry,
                    owner_name: f.name.clone(),
                    kind: if access.write { "write" } else { read_kind(f.entry, access, concrete_addr) },
                    source: access.source,
                    block: None,
                    width: Some(access.width),
                    stride: (access.stride != 0).then_some(access.stride),
                    bounds: access.bounds,
                    geometry: geo_label,
                    exact,
                    possible_strided,
                    places: access.places,
                    guarded: access.guarded,
                };
                if access.stride == 0 || is_singleton {
                    references.push(point);
                } else {
                    strided.push((point, access.clone()));
                }
            }
            for r in &f.local().data_refs {
                references.push(ReferencePoint {
                    address: r.addr,
                    end: r.addr.saturating_add(1),
                    owner: f.entry,
                    owner_name: f.name.clone(),
                    kind: "operand",
                    source: r.source,
                    block: None,
                    width: None,
                    stride: None,
                    bounds: None,
                    geometry: None,
                    exact: true,
                    possible_strided: false,
                    places: 0,
                    guarded: false,
                });
            }
            for edge in &f.joined().calls {
                let source = Some(edge.source);
                for arg in &edge.args {
                    let CallArgValue::Const { v } = arg.value else { continue };
                    // Omit uncorroborated numeric matches so coincidental integers cannot
                    // mark raw literal hits as "recorded references".
                    if !call_arg_corroborated(f, v, source) { continue; }
                    references.push(ReferencePoint {
                        address: v,
                        end: v.saturating_add(1),
                        owner: f.entry,
                        owner_name: f.name.clone(),
                        kind: "call_argument",
                        source,
                        block: None,
                        width: None,
                        stride: None,
                        bounds: None,
                        geometry: None,
                        exact: true,
                        possible_strided: false,
                        places: 0,
                        guarded: false,
                    });
                }
            }
        }
        references.sort_unstable_by_key(|r| (r.address, r.end, r.owner, r.source, r.kind));
        let max_span_back = references.iter().map(material_width).max().unwrap_or(1);
        let mut table_words = BTreeMap::<u64, Vec<(u64, u16, Pc)>>::new();
        for (table, slot_index, target) in self.slot_inventory() {
            if let Some(bytes) = step
                && let Some(off) = u64::from(slot_index).checked_mul(bytes)
                && let Some(word_addr) = table.checked_add(off)
            {
                table_words.entry(word_addr).or_default().push((table, slot_index, target));
            }
        }
        LiteralJoinIndex {
            references,
            strided,
            max_span_back,
            table_words,
            function_entries,
            truncated_functions,
            call_args_truncated_functions,
        }
    }

    fn import_addresses(&self, range: &Range<u128>) -> BTreeSet<u64> {
        self.objects.iter().filter(|o| o.import_entry().is_some() && range.contains(&u128::from(o.base)))
            .map(|o| o.base).collect()
    }

    pub(super) fn known_reference_address(&self, names: &Names<'_>, addr: u64) -> bool {
        self.objects.iter().any(|o| addr == o.base || addr.checked_sub(o.base).is_some_and(|off| off < o.size))
            || names.sidecar.is_some_and(|overlay| overlay.global(addr).is_some())
            || names.overlay.into_iter().chain([names.stored]).any(|a| {
                a.objects.iter().any(|o| o.base == addr) || a.structs.iter().any(|s| s.base == addr)
            })
            || names.indexed_functions().keys().any(|pc| pc.1 == addr)
            || names.function_entries().any(|pc| pc.1 == addr)
            || names.sidecar.is_some_and(|o| o.functions.keys().any(|key| crate::overlay::parse_pc(key).is_some_and(|pc| pc.1 == addr)))
            || self.exports.iter().flat_map(|table| &table.symbols).any(|s| s.entry.is_some_and(|pc| pc.1 == addr))
            || self.function_aliases.iter().any(|(_, pc)| pc.1 == addr)
            || names.indexed_functions().values().any(|f| f.local().data_refs.binary_search_by_key(&addr, |r| r.addr).is_ok()
                // Even a bounded stride is a set of possible addresses, not
                // a material identity, unless it names a single element.
                || accesses(f, Some(addr)).any(|r| r.stride.is_none() || r.bounds.is_some_and(|(lo, hi)| lo == hi))
                || exact_call(f, |pc| pc.1 == addr))
    }

    /// Resolve an `--xrefs` target selector to its canonical guest address and optional function PC.
    pub(super) fn resolve_xref_address_with_names(&self, names: &Names<'_>, value: &str) -> Result<(u64, Option<Pc>, bool), String> {
        let functions = names.callee_view();
        let named = self.resolve_named_global(names, value)?;
        let exact_function = !value.starts_with("0x") && !value.starts_with("0X")
            && !value.starts_with(|c: char| c.is_ascii_digit())
            && !self.matching_functions(names, value, NameTier::Exact).is_empty();
        if let Some(selector) = named {
            Ok((selector.start(), None, true))
        } else if let Some(raw) = hex_address(value).filter(|_| !exact_function) {
            Ok((self.reference_address(names, raw)?, None, false))
        } else {
            let target = self.select_function(names, value, functions)?;
            Ok((target.1, Some(target), true))
        }
    }

    /// Public wrapper resolving an `--xrefs` selector to `(addr, optional_function_pc)`
    /// with the same overlay, project, and hardware layers as `Index::xrefs`.
    pub fn resolve_xref_target(
        &self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&ir_analysis::project::Project>,
        hardware: Option<super::HardwareNames<'_>>,
    ) -> Result<(u64, Option<Pc>), String> {
        let mut names = self.query_names(project, hardware);
        names.sidecar = overlay;
        self.resolve_xref_address_with_names(&names, value).map(|(addr, pc, _)| (addr, pc))
    }

    /// Public wrapper resolving an `--xrefs` selector with the same overlay, project, and hardware layers.
    pub fn resolve_xref_address(
        &self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&ir_analysis::project::Project>,
        hardware: Option<super::HardwareNames<'_>>,
    ) -> Result<u64, String> {
        self.resolve_xref_target(value, overlay, project, hardware).map(|(addr, _)| addr)
    }

    /// Collect structured cross-reference rows plus omission and truncation
    /// counters using the same filtering, witness caps, and ranking as [`Self::xrefs`].
    pub fn xref_report(
        &self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&ir_analysis::project::Project>,
        hardware: Option<super::HardwareNames<'_>>,
        witnesses: super::WitnessOptions,
    ) -> Result<XrefReport, String> {
        let mut names = self.query_names(project, hardware);
        names.sidecar = overlay;
        let collected = self.collect_xref_rows(&names, value, witnesses)?;
        let mut rows = collected.rows;
        rows.sort_unstable_by_key(|(f, reference)| (reference.rank(), f.entry, *reference));
        Ok(XrefReport {
            address: collected.addr,
            rows: rows.into_iter().map(|(f, reference)| XrefRow::from_pair(f, reference)).collect(),
            omitted_possible_strided: collected.omitted,
            omitted_non_exact: collected.omitted_non_exact,
            truncated_functions: collected.truncated_functions,
            call_args_truncated_functions: collected.call_args_truncated_functions,
        })
    }

    /// Collect structured cross-reference rows for `value` using the same
    /// filtering, witness caps, and ranking as [`Self::xrefs`].
    pub fn xref_rows(
        &self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&ir_analysis::project::Project>,
        hardware: Option<super::HardwareNames<'_>>,
        witnesses: super::WitnessOptions,
    ) -> Result<Vec<XrefRow>, String> {
        self.xref_report(value, overlay, project, hardware, witnesses).map(|r| r.rows)
    }

    fn collect_xref_rows<'n>(
        &self,
        names: &'n Names<'_>,
        value: &str,
        witnesses: super::WitnessOptions,
    ) -> Result<CollectedXrefs<'n>, String> {
        let functions = names.callee_view();
        let (addr, target, is_named_or_target) = self.resolve_xref_address_with_names(names, value)?;
        let point = u128::from(addr);
        let imports = self.import_addresses(&(point..point + 1));
        let known_address = is_named_or_target || self.known_reference_address(names, addr);
        let truncated_functions = functions.values().filter(|f| f.local().data_refs_truncated).count();
        let call_args_truncated_functions = functions.values().filter(|f| f.local().call_args_truncated).count();
        let mut remaining = witnesses.cap(5);
        let mut omitted = 0usize;
        let mut omitted_non_exact = 0usize;
        let mut rows = Vec::new();
        for f in functions.values() {
            let arguments = known_address.then(|| arguments(f, addr)).into_iter().flatten();
            let targets = f.joined().calls.iter().filter_map(|edge| {
                if edge.target.1 != addr || target.is_some_and(|pc| pc != edge.target) { return None; }
                Reference::call(f, edge, imports.contains(&addr))
            });
            let unsourced = super::unsourced_calls(f).filter(|site| {
                site.targets.iter().any(|&pc| pc.1 == addr && target.is_none_or(|selected| selected == pc))
            }).map(|site| Reference::unsourced_call(site, addr));
            let exact = operands(f).filter(|r| r.addr == addr).chain(arguments).chain(targets).chain(unsourced);
            let refs: BTreeSet<_> = accesses(f, Some(addr)).chain(exact).collect();
            for reference in refs {
                if witnesses.exact_only && !reference.exact() {
                    omitted_non_exact += 1;
                    continue;
                }
                if reference.possible_strided() {
                    if remaining == 0 {
                        omitted += 1;
                        continue;
                    }
                    remaining -= 1;
                }
                rows.push((f, reference));
            }
        }
        Ok(CollectedXrefs {
            addr,
            target,
            rows,
            omitted,
            omitted_non_exact,
            truncated_functions,
            call_args_truncated_functions,
        })
    }

    pub(super) fn xrefs(&self, names: &Names<'_>, value: &str, json: bool, witnesses: super::WitnessOptions,
        image: Option<&crate::display::ImageReader<'_>>, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let CollectedXrefs {
            addr,
            target,
            rows,
            omitted,
            omitted_non_exact,
            truncated_functions,
            call_args_truncated_functions,
        } = self.collect_xref_rows(names, value, witnesses).map_err(io::Error::other)?;
        let target_preview = image.and_then(|img| img(addr, 64));
        let slot_nav = super::tables::function_slot_nav(self, names, target, addr, witnesses.cap(5), !witnesses.exact_only);
        #[derive(Serialize)]
        struct Row<'a> {
            function: Pc, function_name: &'a str,
            #[serde(flatten)] reference: Reference,
            exact: bool,
            possible_strided: bool,
            #[serde(skip_serializing_if = "Option::is_none")] overlay_function: Option<&'a crate::overlay::FunctionNote>,
            #[serde(skip_serializing_if = "Option::is_none")] overlay_site: Option<&'a crate::overlay::SiteNote>,
        }
        if json {
            let mut references: Vec<_> = rows.into_iter().map(|(f, reference)| Row { function: f.entry, function_name: &f.name, reference,
                exact: reference.exact(), possible_strided: reference.possible_strided(),
                overlay_function: names.sidecar.and_then(|o| o.function(f.entry)), overlay_site: names.site_note(f.entry, reference.source),
            }).collect();
            references.sort_unstable_by_key(|row| (row.reference.rank(), row.function, row.reference));
            let mut result = serde_json::json!({"address": addr, "references": references,
                "truncated_functions": truncated_functions, "call_args_truncated_functions": call_args_truncated_functions});
            if witnesses.exact_only { result["exact_only"] = true.into(); }
            if omitted_non_exact != 0 { result["omitted_non_exact"] = omitted_non_exact.into(); }
            if omitted != 0 { result["omitted_possible_strided"] = omitted.into(); }
            if let Some(nav) = &slot_nav {
                if !nav.table_memberships.is_empty() {
                    result["table_memberships"] = serde_json::to_value(&nav.table_memberships).unwrap_or_default();
                }
                if !nav.corroborated_placements.is_empty() {
                    result["corroborated_placements"] = serde_json::to_value(&nav.corroborated_placements).unwrap_or_default();
                }
                if !nav.compatible_open_sites.is_empty() {
                    result["compatible_open_sites"] = serde_json::to_value(&nav.compatible_open_sites).unwrap_or_default();
                }
                if nav.omitted_open_sites != 0 {
                    result["omitted_compatible_open_sites"] = nav.omitted_open_sites.into();
                }
            }
            if let Some(overlay) = names.sidecar {
                if let Some(note) = overlay.global(addr) { result["overlay_global"] = serde_json::json!(note); }
                if let Some(note) = target.and_then(|pc| overlay.function(pc)) { result["overlay_target"] = serde_json::json!(note); }
            }
            if let Some(preview) = &target_preview {
                result["image_preview"] = serde_json::to_value(preview).unwrap_or_default();
            }
            return write_json(out, &result);
        }
        write!(out, "Cross-references to {value:?} ({addr:#x})")?;
        if let Some(global) = names.sidecar.and_then(|o| o.global(addr))
            && let Some(name) = &global.name { write!(out, " [overlay:{}] {}", name.provenance, name.value)?; }
        writeln!(out, ":")?;
        if let Some(preview) = &target_preview {
            writeln!(out, "  {preview}")?;
        }
        let render = |out: &mut dyn Write, f: &PublishedSummary, reference: Reference| {
            writeln!(out, "  {} {reference}{}", FnName(names, Some(f), f.entry), names.site_label(f.entry, reference.source))
        };
        let mut bounded = Vec::new();
        let mut other = Vec::new();
        let mut possible = Vec::new();
        for (f, reference) in rows {
            match reference.rank() {
                0 => render(out, f, reference)?,
                1 if reference.bounded_strided() => bounded.push((f, reference)),
                1 => other.push((f, reference)),
                _ => possible.push((f, reference)),
            }
        }
        if !bounded.is_empty() {
            writeln!(out, "Bounded strided references (non-wrapping, non-singleton):")?;
            for (f, reference) in bounded { render(out, f, reference)?; }
        }
        for (f, reference) in other { render(out, f, reference)?; }
        if !possible.is_empty() {
            writeln!(out, "Possible strided overlaps (wrapping or unbounded):")?;
            for (f, reference) in possible { render(out, f, reference)?; }
        }
        if omitted_non_exact != 0 {
            writeln!(out, "  ({omitted_non_exact} non-exact reference(s) omitted by --exact-only; corroborated dispatch placements are listed separately)")?;
        }
        if omitted != 0 {
            writeln!(out, "  ... plus {omitted} possible wrapping/unbounded strided overlaps (pass --all-witnesses to list all)")?;
        }
        if let Some(nav) = slot_nav {
            if !nav.table_memberships.is_empty() {
                writeln!(out, "Retained dispatch-table memberships (immutable word claims, exact-base labels only):")?;
                for m in &nav.table_memberships {
                    let linked = crate::dispatch::layout(&self.linked_dispatch, m.table).is_some();
                    write!(out, "  table=")?;
                    super::tables::write_table_coord(out, names, m.table, linked, &m.labels)?;
                    write!(out, " slot[{}]", m.slot_index)?;
                    if let Some(off) = m.byte_offset { write!(out, " ({})", Offset(off.into()))?; }
                    if let Some(word) = m.word_addr { write!(out, " word={word:#x}")?; }
                    writeln!(out, " -> {}", names.pc(m.target, linked))?;
                }
            }
            if !nav.corroborated_placements.is_empty() {
                writeln!(out, "Corroborated dispatch placements (site witnesses, not exhaustive):")?;
                for p in &nav.corroborated_placements {
                    let owner = FnName(names, functions.get(p.owner), p.owner);
                    let src = p.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
                    write!(out, "  {owner} at {src}")?;
                    if let Some(bb) = p.block { write!(out, " bb{bb}")?; }
                    write!(out, " -> {} via table={}", names.pc(p.target, p.linked), names.address(p.table, p.linked))?;
                    if let Some(idx) = p.slot_index { write!(out, " slot[{idx}]")?; }
                    write!(out, " ({}) ({})", Offset(p.slot_offset.into()),
                        if p.linked { "linked table" } else { "writer" })?;
                    if !p.writer_conditions.is_empty() { write!(out, " [writer: {}]", p.writer_conditions)?; }
                    if !p.site_conditions.is_empty() { write!(out, " [site: {}]", p.site_conditions)?; }
                    if let Some(boot) = p.boot_memory { write!(out, " [boot_memory={boot:?}]")?; }
                    writeln!(out)?;
                }
            }
            if !nav.compatible_open_sites.is_empty() {
                writeln!(out, "Compatible open dispatch sites (matching slot geometry ONLY; NOT proof of a call to this function):")?;
                for s in &nav.compatible_open_sites {
                    let owner = FnName(names, functions.get(s.owner), s.owner);
                    let src = s.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
                    write!(out, "  {owner} at {src}")?;
                    if let Some(bb) = s.block { write!(out, " bb{bb}")?; }
                    write!(out, " slot={}", Offset(s.slot_offset.into()))?;
                    if let Some(vptr) = s.vptr_offset { write!(out, " vptr={}", Offset(vptr.into()))?; }
                    if let Some(reason) = &s.reason { write!(out, " reason={reason}")?; }
                    writeln!(out)?;
                }
            }
            if nav.omitted_open_sites != 0 {
                let heading = if nav.compatible_open_sites.is_empty() {
                    "Compatible open dispatch sites (matching slot geometry ONLY; NOT proof of a call to this function): "
                } else {
                    "  ... plus "
                };
                writeln!(out, "{heading}{} compatible open site(s) (pass --all-witnesses to list all)", nav.omitted_open_sites)?;
            }
        }
        if truncated_functions != 0 { writeln!(out, "  Incomplete: {truncated_functions} functions omitted additional address operands.")?; }
        if call_args_truncated_functions != 0 {
            writeln!(out, "  Incomplete: {call_args_truncated_functions} functions omitted call arguments.")?;
        }
        Ok(())
    }

    pub(super) fn refs_from(
        &self,
        names: &Names<'_>,
        value: &str,
        json: bool,
        preview: bool,
        image: Option<&crate::display::ImageReader<'_>>,
        out: &mut impl Write,
    ) -> io::Result<()> {
        if preview && image.is_none() {
            return Err(io::Error::other(
                "--preview requires a matching guest image bound to the active index (--pe/--elf/--real/--n64 on CLI, or matching startup image in MCP)",
            ));
        }
        let functions = names.callee_view();
        let pc = self.select_function(names, value, functions).map_err(io::Error::other)?;
        let f = functions.get(pc).ok_or_else(|| io::Error::other(format!("no indexed body for {pc}")))?;
        let mut refs = BTreeMap::<u64, BTreeSet<Reference>>::new();
        for access in &f.local().accesses {
            if access.cell { continue; }
            let Ok(form) = crate::globals::Form::validate(access) else { continue };
            let origin = form.coordinate(access, access.offset);
            let geometry = classify_stride(access, form);
            let row_addr = if geometry == StrideGeometry::Singleton {
                form.singleton_address(access).unwrap_or(origin)
            } else {
                origin
            };
            let kind = if access.write { Kind::Write } else { Kind::Read };
            let reference = Reference {
                stride: (access.stride != 0).then_some(access.stride),
                bounds: access.bounds,
                geometry,
                places: access.places,
                guarded: access.guarded,
                ..Reference::new(origin, access.source, kind)
            };
            refs.entry(row_addr).or_default().insert(reference);
        }
        for reference in operands(f) {
            refs.entry(reference.addr).or_default().insert(reference);
        }
        let concrete_preview = |set: &BTreeSet<Reference>| {
            preview && set.iter().any(|r| r.stride.is_none() || r.geometry == StrideGeometry::Singleton)
        };
        #[derive(Serialize)]
        struct Row<'a> {
            address: u64, label: String, references: BTreeSet<Reference>,
            #[serde(skip_serializing_if = "Option::is_none")] image_preview: Option<crate::display::ImagePreview>,
            #[serde(skip_serializing_if = "Vec::is_empty")] overlay_sites: Vec<(Pc, &'a crate::overlay::SiteNote)>,
        }
        let label = |addr| names.object_at(addr).to_string();
        if json {
            let references: Vec<_> = refs.into_iter().map(|(address, references)| {
                let image_preview = if concrete_preview(&references) { image.and_then(|img| img(address, 64)) } else { None };
                let overlay_sites = references.iter().filter_map(|r| {
                    let pc = r.source?;
                    Some((pc, names.site_note(f.entry, Some(pc))?))
                }).collect();
                Row { address, label: label(address), references, image_preview, overlay_sites }
            }).collect();
            let mut result = serde_json::json!({"function": pc, "function_name": f.name,
                "data_refs_truncated": f.local().data_refs_truncated, "references": references});
            if let Some(note) = names.sidecar.and_then(|o| o.function(f.entry)) {
                result["overlay_function"] = serde_json::json!(note);
            }
            return write_json(out, &result);
        }
        writeln!(out, "Data references from {}:", FnName(names, Some(f), pc))?;
        for (addr, references) in refs {
            writeln!(out, "  {}", label(addr))?;
            if concrete_preview(&references) && let Some(p) = image.and_then(|img| img(addr, 64)) {
                writeln!(out, "    {p}")?;
            }
            for reference in references {
                writeln!(out, "    {reference}{}", names.site_label(f.entry, reference.source))?;
            }
        }
        if f.local().data_refs_truncated { writeln!(out, "  additional address operands omitted")?; }
        Ok(())
    }

    pub(super) fn call_sites(&self, names: &Names<'_>, value: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let target = self.select_function(names, value, functions).map_err(io::Error::other)?;
        #[derive(Serialize)]
        struct Row<'a> {
            caller: Pc, caller_name: &'a str, call_pc: Pc, kind: EdgeKind, args: &'a [CallSiteArg],
            #[serde(skip_serializing_if = "crate::is_false")]
            call_args_truncated: bool,
            #[serde(skip_serializing_if = "Option::is_none")]
            overlay_caller: Option<&'a crate::overlay::FunctionNote>,
            #[serde(skip_serializing_if = "Option::is_none")]
            overlay_site: Option<&'a crate::overlay::SiteNote>,
        }
        let rows = functions.values().flat_map(|f| {
            let mut selected: Vec<_> = f.joined().calls.iter().filter(|edge| edge.target == target && edge.kind.is_direct()).collect();
            selected.sort_unstable_by_key(|edge| (edge.source, edge.kind));
            selected.into_iter().map(move |edge| Row { caller: f.entry, caller_name: &f.name, call_pc: edge.source,
                kind: edge.kind, args: &edge.args, call_args_truncated: f.local().call_args_truncated,
                overlay_caller: names.sidecar.and_then(|o| o.function(f.entry)), overlay_site: names.site_note(f.entry, Some(edge.source)) })
        });
        if json {
            let call_sites: Vec<_> = rows.collect();
            let call_args_truncated = call_sites.iter().any(|r| r.call_args_truncated);
            let mut result = serde_json::json!({"target": target, "call_sites": call_sites, "call_args_truncated": call_args_truncated});
            if let Some(note) = names.sidecar.and_then(|o| o.function(target)) {
                result["overlay_target"] = serde_json::to_value(note).map_err(io::Error::other)?;
            }
            return write_json(out, &result);
        }
        writeln!(out, "Known direct call sites of {}:", FnName(names, functions.get(target), target))?;
        for row in rows {
            write!(out, "  {} at {} [{}]", FnName(names, functions.get(row.caller), row.caller), row.call_pc, row.kind)?;
            for arg in row.args {
                write!(out, " {}=", names.register(arg.register))?;
                match arg.value {
                    CallArgValue::Const { v } => write!(out, "{}", names.object_at(v))?,
                    CallArgValue::Frame { off } => write!(out, "entry_sp{}", Offset(i128::from(off)))?,
                    CallArgValue::GlobalWord { base, off } => write!(out, "*[{}]{}", names.object_at(base), Offset(i128::from(off)))?,
                    CallArgValue::Param { reg, off, arithmetic } => {
                        write!(out, "entry_{}{}", names.register(reg), Offset(i128::from(off)))?;
                        if let ir_analysis::stride::AddressArithmetic::SignExtended { word, outer_offset } = arithmetic {
                            write!(out, " (sext{} then {outer_offset:+#x})", word.bits())?;
                        }
                    }
                }
            }
            if row.call_args_truncated { write!(out, " [call arguments truncated in caller]")?; }
            writeln!(out, "{}", names.site_label(row.caller, Some(row.call_pc)))?;
        }
        Ok(())
    }

    pub(super) fn render_address_witnesses(&self, names: &Names<'_>, range: Range<u128>, limit: usize, out: &mut impl Write) -> io::Result<()> {
        let imports = self.import_addresses(&range);
        let mut count = 0;
        for &f in names.indexed_functions().values() {
            for reference in operands(f).chain(import_targets(f, &imports)).filter(|r| range.contains(&u128::from(r.addr))) {
                if count == 0 { writeln!(out, "  Address references (not reads or writes):")?; }
                if count < limit {
                    writeln!(out, "    {} {reference}", FnName(names, Some(f), f.entry))?;
                }
                count += 1;
            }
        }
        if count > limit { writeln!(out, "    {} more address references omitted", count - limit)?; }
        Ok(())
    }
}

fn location(source: Option<Pc>) -> impl std::fmt::Display {
    std::fmt::from_fn(move |out| match source { Some(pc) => write!(out, "{pc}"), None => out.write_str("unknown PC") })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallEdge, Completeness, Header, IndirectRecord, ObjectName, ObjectProvenance, SiteKind, SiteOrigin};

    fn xrefs(index: &Index, target: &str) -> serde_json::Value {
        let names = index.query_names(None, None);
        let mut bytes = Vec::new();
        index.xrefs(&names, target, true, Default::default(), None, &mut bytes).expect("xrefs query");
        serde_json::from_slice(&bytes).expect("xrefs JSON")
    }

    fn call(target: u64, source: u64, kind: EdgeKind) -> CallEdge {
        CallEdge { target: Pc(0, target), source: Pc(0, source), kind, reads: None, location: None, args: Vec::new() }
    }

    #[test]
    fn xrefs_scope_abi_conditions_by_edge_kind() {
        let generic = 0x2000;
        let conditional = 0x3000;
        let linked = 0x4000;
        let initialized = 0x5000;
        let entry = Pc(0, 0x1000);
        let conditions = crate::CodePtrConditions { open_call_preservation: true, stack_frame: true, ..Default::default() };
        let site = |source, targets, evidence| IndirectRecord {
            block: None, source: Some(Pc(0, source)), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
            completeness: Completeness::Corroborated, location: None, reason: None, targets, evidence,
        };
        let writer = |target, instruction, conditions| crate::FieldWriter {
            function: entry, source: None, block: 1, instruction, target: Pc(0, target),
            base: 0x8000, stride: 0, count: Some(1), parameter: None, conditions,
        };
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_joined().calls = vec![
                call(generic, 0x1010, EdgeKind::IndirectTableRun),
                call(conditional, 0x1010, EdgeKind::IndirectAbi),
                call(linked, 0x1020, EdgeKind::IndirectLinked),
                call(initialized, 0x1030, EdgeKind::IndirectInitialData),
            ];
            fixture.edit_joined().indirect_sites = Some(vec![
                site(0x1010, vec![Pc(0, generic), Pc(0, conditional)], crate::IndirectEvidence {
                    conditions, writers: vec![writer(generic, 0, Default::default()), writer(generic, 1, conditions)],
                    ..Default::default()
                }),
                site(0x1020, vec![Pc(0, linked)], crate::IndirectEvidence {
                    conditions: crate::CodePtrConditions { linked_library: true, ..conditions },
                    linked_table: Some(0x6000), ..Default::default()
                }),
                site(0x1030, vec![Pc(0, initialized)], crate::IndirectEvidence {
                    conditions: crate::CodePtrConditions { initial_data_section: true, ..conditions },
                    writers: vec![writer(initialized, 2, Default::default())], ..Default::default()
                }),
            ]);
            fixture
        }], ..Default::default() };
        for (target, abi) in [(generic, false), (conditional, true), (linked, true), (initialized, true)] {
            let result = xrefs(&index, &format!("{target:#x}"));
            let conditions = &result["references"][0]["conditions"];
            assert_eq!(conditions["open_call_preservation"] == true, abi, "{result}");
            assert_eq!(conditions["stack_frame"] == true, abi, "{result}");
        }
    }

    #[test]
    fn mips_unbounded_overlap_does_not_shadow_a_canonical_address() {
        let raw = 0x8000_0100;
        let signed = 0xffff_ffff_8000_0100;
        let mut index = Index { header: Header { semantic_contract: crate::SemanticContract {
            isa: "mips".into(), abi: arch_common::abi::O32.name.into(), ..Default::default()
        }, ..Default::default() }, functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_local().accesses = vec![crate::Access {
                base: 0x100, stride: 4, width: 32, address_bits: 64, ..Default::default()
            }];
            fixture.edit_local().data_refs = vec![DataRef { addr: signed, source: Some(Pc(0, 0x1004)) }];
            fixture
        }], ..Default::default() };
        let canonical = xrefs(&index, "ffffffff80000100");
        assert_eq!(canonical["address"], format!("{signed:#x}"));
        assert!(canonical["references"].as_array().expect("references").iter().any(|r| r["possible_strided"] == true));
        assert_eq!(xrefs(&index, "80000100"), canonical);
        let point = |index: &Index, text: &str| {
            let value = &xrefs(index, text)["address"];
            let address = value.as_u64()
                .or_else(|| value.as_str().and_then(|s| u64::from_str_radix(s.strip_prefix("0x")?, 16).ok()))
                .expect("resolved reference");
            for option in ["--who-touches", "--global-struct"] {
                let mut out = Vec::new();
                index.query(option, Some(text), &mut out).expect("data query");
                let report = String::from_utf8(out).expect("report");
                assert!(report.lines().next().is_some_and(|s| s.contains(&format!("for {address:#x}:"))), "{report}");
            }
            address
        };
        assert_eq!(point(&index, "80000100"), signed);
        index.functions[0].edit_local().accesses[0].base = raw - 4;
        index.functions[0].edit_local().accesses[0].bounds = Some((0,2));
        assert_eq!(xrefs(&index, "80000100"), xrefs(&index, "ffffffff80000100"));
        assert_eq!(point(&index, "80000100"), signed);
        index.functions[0].edit_local().accesses[0].bounds = Some((1,1));
        assert_eq!(xrefs(&index, "80000100")["address"], raw);
        assert_eq!(point(&index, "80000100"), raw);
        index.functions[0].edit_local().accesses[0].bounds = None;
        index.functions[0].edit_local().accesses[0].base = 0x1_0000_0000;
        index.functions[0].edit_local().accesses[0].stride = 0;
        assert_eq!(xrefs(&index, "100000000")["address"], 0x1_0000_0000u64);
        assert_eq!(point(&index, "100000000"), 0x1_0000_0000);
        index.functions[0].edit_local().accesses[0].base = raw;
        assert_eq!(point(&index, "80000100"), raw);
        assert_eq!(xrefs(&index, "80000100")["address"], raw);
        index.functions[0].edit_local().accesses.clear();
        index.functions[0].edit_local().data_refs.insert(0, DataRef { addr: raw, source: None });
        assert_eq!(xrefs(&index, "80000100")["address"], raw);
    }

    #[test]
    fn speculative_raw_target_does_not_hide_an_indexed_body() {
        let short = 0x8000_0100;
        let body = Pc(0, 0xffff_ffff_8000_0100);
        let index = Index { header: Header { semantic_contract: crate::SemanticContract {
            isa: "mips".into(), abi: arch_common::abi::O32.name.into(), ..Default::default()
        }, ..Default::default() }, functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = body;
            fixture.edit_identity().name = "body".into();
            fixture.edit_joined().calls = vec![call(short, body.1, EdgeKind::IndirectTableRun)];
            fixture.edit_local().data_refs = vec![DataRef { addr: 0x1234, source: Some(body) }];
            fixture
        }], ..Default::default() };
        let names = index.query_names(None, None);
        let (selectors, _) = crate::query::workspace::Selectors::build(&index);
        for spelling in ["0x80000100", "0xffffffff80000100"] {
            assert_eq!(selectors.select(&index, spelling), Ok(body));
            assert_eq!(index.select_entry_for_presentation(spelling, None), Ok(body));
            let mut out = Vec::new();
            index.refs_from(&names, spelling, true, false, None, &mut out).expect("body evidence");
            let json: serde_json::Value = serde_json::from_slice(&out).expect("refs from");
            assert_eq!(json["references"][0]["address"], 0x1234);
        }
    }

    #[test]
    fn raw_direct_call_remains_selectable_beside_a_canonical_body() -> Result<(), Box<dyn std::error::Error>> {
        let raw = Pc(0, 0x8000_0100);
        let body = Pc(0, 0xffff_ffff_8000_0100);
        let index = Index { header: Header { semantic_contract: crate::SemanticContract::new(
            &"a".repeat(40), "mips", arch_common::abi::O32.name, Default::default()), ..Default::default()
        }, functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = body;
            fixture.edit_identity().name = "body".into();
            fixture.edit_joined().calls = vec![call(raw.1, body.1, EdgeKind::Direct)];
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            fixture
        }], ..Default::default() };
        let spelling = "0x80000100";
        assert_eq!(index.select_entry_for_presentation(spelling, None)?, raw);
        assert_eq!(xrefs(&index, spelling)["address"], raw.1);
        let dir = tempfile::tempdir()?;
        let (source, cache) = (dir.path().join("archive"), dir.path().join("query"));
        index.write(std::fs::File::create(&source)?)?;
        crate::WorkspaceSession::write_query_cache(&source, &cache)?;
        for mut session in [crate::WorkspaceSession::open(&source)?, crate::WorkspaceSession::open_with_cache(&source, &cache)?] {
            let mut out = Vec::new();
            session.query("--function", Some(spelling), &mut out)?;
            assert!(String::from_utf8(out)?.contains("referenced as a call target, no indexed body"));
            let mut out = Vec::new();
            session.query_json("--call-sites", Some(spelling), &mut out)?;
            let report: serde_json::Value = serde_json::from_slice(&out)?;
            assert_eq!(report["target"], serde_json::json!(raw));
            assert_eq!(report["call_sites"][0]["call_pc"], serde_json::json!([0, format!("{:#x}", body.1)]));
        }
        Ok(())
    }

    #[test]
    fn xrefs_prefers_exact_function_names_and_raw_mips_addresses() {
        let raw = 0x8000_0100;
        let signed = 0xffff_ffff_8000_0100;
        let function = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().name = "add".into();
            fixture.edit_joined().calls = vec![call(raw, 0x1004, EdgeKind::Direct), call(signed, 0x1008, EdgeKind::Direct)];
            fixture
        };
        let index = Index { header: Header { semantic_contract: crate::SemanticContract { isa: "mips".into(), ..Default::default() }, ..Default::default() }, functions: vec![function], ..Default::default() };
        assert_eq!(xrefs(&index, "add")["address"], 0x1000);
        let raw_refs = xrefs(&index, "80000100");
        assert_eq!(raw_refs["address"], raw);
        assert_eq!(raw_refs["references"][0]["source"], serde_json::json!([0, 0x1004]));
        assert_eq!(xrefs(&index, "ffffffff80000100")["references"][0]["source"], serde_json::json!([0, 0x1008]));
    }

    #[test]
    fn mips_raw_export_and_sidecar_addresses_precede_sign_extension() {
        let (export, alias) = (0x8000_0200, 0x8000_0300u64);
        let index = Index {
            header: Header { semantic_contract: crate::SemanticContract { isa: "mips".into(), ..Default::default() }, ..Default::default() },
            exports: Some(crate::ExportTable { symbols: vec![crate::Export {
                entry: Some(Pc(0, export)), name: Some("exported".into()), ordinal: None, forward: None, summary: None,
            }], ..Default::default() }),
            ..Default::default()
        };
        assert_eq!(xrefs(&index, "80000200")["address"], export);
        let mut overlay = crate::overlay::Overlay::new(&"0".repeat(40)).expect("digest");
        overlay.functions.insert(format!("{alias:#x}"), crate::overlay::FunctionNote {
            name: Some(crate::overlay::Stamped::new("alias".into(), crate::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
        });
        let mut names = index.query_names(None, None);
        names.sidecar = Some(&overlay);
        let mut bytes = Vec::new();
        index.xrefs(&names, "80000300", true, Default::default(), None, &mut bytes).expect("xrefs query");
        assert_eq!(serde_json::from_slice::<serde_json::Value>(&bytes).expect("xrefs JSON")["address"], alias);
    }

    #[test]
    fn mips_object_and_struct_annotations_admit_numeric_argument_witnesses() {
        use ir_analysis::project::{ObjectAnnotation, ObjectKind, StructAnnotation};
        let object = 0x8000_0400;
        let shape = 0x8000_0500;
        let mut edge = call(0x2000, 0x1004, EdgeKind::Direct);
        for (reg, addr) in [(1, object), (2, shape)] {
            edge.args.push(CallSiteArg { register: reg, value: CallArgValue::Const { v: addr } });
        }
        let mut index = Index { header: Header { semantic_contract: crate::SemanticContract { isa: "mips".into(), ..Default::default() }, ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000);
                fixture.edit_joined().calls = vec![edge];
                fixture
            }],
            ..Default::default() };
        index.annotations.objects.push(ObjectAnnotation { base: object, kind: ObjectKind::Global, name: "object".into() });
        index.annotations.structs.push(StructAnnotation { base: shape, kind: ObjectKind::Global, name: "shape".into() });
        for (selector, addr) in [("80000400", object), ("80000500", shape), ("object", object), ("shape", shape)] {
            let result = xrefs(&index, selector);
            assert_eq!(result["address"], addr);
            assert_eq!(result["references"][0]["kind"], "call_argument_value");
        }
    }

    #[test]
    fn non_strided_references_retain_place_multiplicity_and_guards() {
        let f = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().name = "reader".into();
            fixture.edit_local().accesses = vec![crate::Access {
                base: 0x2000, width: 32, address_bits: 32, source: Some(Pc(0, 0x1004)),
            places: 2, guarded: true, ..Default::default()
        }];
            fixture
        };
        let index = Index { functions: vec![f], ..Default::default() };
        let names = index.query_names(None, None);
        for from in [false, true] {
            let render = |json, out: &mut Vec<u8>| {
                if from { index.refs_from(&names, "reader", json, false, None, out) }
                else { index.xrefs(&names, "0x2001", json, Default::default(), None, out) }
            };
            let mut out = Vec::new();
            render(true, &mut out).expect("JSON references");
            let value: serde_json::Value = serde_json::from_slice(&out).expect("JSON");
            let row = &value["references"][0];
            let detail = if from { &row["references"][0] } else { row };
            assert_eq!(detail["places"], 2);
            assert_eq!(detail["guarded"], true);
            out.clear();
            render(false, &mut out).expect("text references");
            let text = std::str::from_utf8(&out).expect("text");
            assert!(text.contains("one of 2 places") && text.contains("guarded-effects"), "{text}");
        }
    }

    #[test]
    fn xrefs_separate_exact_bounded_and_capped_wrapping_or_unbounded_overlaps() -> Result<(), String> {
        let access = |pc, stride, bounds| crate::Access {
            base: 0x2000, width: 32, address_bits: 32,
            source: Some(Pc(0, pc)), stride, bounds, ..Default::default()
        };
        let early = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().name = "noise".into();
            fixture.edit_local().accesses = (0..7).map(|i| access(0x1000 + i * 4, 4, None)).collect();
            fixture
        };
        let late = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1800);
            fixture.edit_identity().name = "caller".into();
            fixture.edit_joined().calls = vec![call(0x2000, 0x1804, EdgeKind::Direct)];
            fixture.edit_local().accesses = vec![
                access(0x1808, 4, Some((0, 2))),
                access(0x180c, 4, Some((0, 0))),
            ];
            fixture
        };
        let index = Index { functions: vec![early, late], ..Default::default() };
        for (limit, all, kept) in [(None, false, 5), (Some(0), false, 0), (Some(2), false, 2), (None, true, 7)] {
            let render = |json, exact_only| {
                let mut out = Vec::new();
                let options = super::super::QueryOptions { json,
                    witnesses: super::super::WitnessOptions { all, limit, exact_only, ..Default::default() }, ..Default::default()
                };
                index.query_with_options("--xrefs", Some("0x2000"), &mut out, None, None, options)?;
                String::from_utf8(out).map_err(|e| e.to_string())
            };
            let text = render(false, false)?;
            let before_bounded = text.split("Bounded strided references").next().expect("prefix");
            assert!(before_bounded.contains("call target") && before_bounded.contains("index=0..=0"), "{text}");
            let before_possible = text.split("Possible strided overlaps").next().expect("prefix");
            assert!(before_possible.contains("index=0..=2"), "{text}");
            assert_eq!(text.matches("index=unbounded").count(), kept);
            assert_eq!(text.contains(&format!("plus {} possible wrapping/unbounded strided overlaps", 7 - kept)), !all);
            let json: serde_json::Value = serde_json::from_str(&render(true, false)?).expect("xref report");
            let rows = json["references"].as_array().expect("references");
            assert_eq!(rows.len(), 3 + kept);
            assert!(rows[..2].iter().all(|row| row["exact"] == true && row["possible_strided"] == false));
            assert!(rows[2]["exact"] == false && rows[2]["possible_strided"] == false && rows[2]["geometry"] == "bounded");
            assert!(rows[3..].iter().all(|row| row["exact"] == false && row["possible_strided"] == true));
            assert_eq!(json["omitted_possible_strided"].as_u64().unwrap_or_default(), (7 - kept) as u64);

            let exact_json: serde_json::Value = serde_json::from_str(&render(true, true)?).expect("exact xref report");
            let exact_rows = exact_json["references"].as_array().expect("exact references");
            assert_eq!(exact_rows.len(), 2);
            assert_eq!(exact_json["omitted_non_exact"].as_u64(), Some(8));
        }
        Ok(())
    }

    #[test]
    fn xrefs_classify_wrapping_large_and_negative_strides() -> Result<(), String> {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0, 0x1000);
        fixture.edit_identity().name = "strider".into();
        fixture.edit_local().accesses = vec![
            crate::Access { base: 0xffff_ff00, width: 32, address_bits: 32, source: Some(Pc(0, 0x1000)), stride: 4, bounds: Some((0, 0x1000)), ..Default::default() },
            crate::Access { base: 0x1000, width: 32, address_bits: 32, source: Some(Pc(0, 0x1004)), stride: 4, bounds: Some((0, 0x10000)), ..Default::default() },
            crate::Access { base: 0x2008, width: 32, address_bits: 32, source: Some(Pc(0, 0x1008)), stride: -4, bounds: Some((0, 4)), ..Default::default() },
            crate::Access { base: 0x2004, width: 32, address_bits: 32, source: Some(Pc(0, 0x100c)), stride: -4, bounds: Some((1, 1)), ..Default::default() },
        ];
        let index = Index { functions: vec![fixture], ..Default::default() };
        let mut out = Vec::new();
        index.query_with_options("--xrefs", Some("0x2000"), &mut out, None, None,
            super::super::QueryOptions { json: true, ..Default::default() })?;
        let json: serde_json::Value = serde_json::from_slice(&out).expect("json");
        let rows = json["references"].as_array().expect("rows");
        assert_eq!(rows.len(), 4, "{json}");
        assert_eq!(rows[0]["geometry"], "singleton");
        assert_eq!(rows[0]["exact"], true);
        assert_eq!(rows[1]["geometry"], "bounded");
        assert_eq!(rows[2]["geometry"], "bounded");
        assert_eq!(rows[3]["geometry"], "bounded_wrapping");
        assert_eq!(rows[3]["possible_strided"], true);
        Ok(())
    }

    #[test]
    fn xrefs_keeps_unindexed_target_arguments_and_distinct_unsourced_sites() {
        let target = 0x2000;
        let mut edge = call(target, 0x1104, EdgeKind::Direct);
        edge.args.push(CallSiteArg { register: 1, value: CallArgValue::Const { v: target } });
        let site = |block, completeness| IndirectRecord {
            block: Some(block), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Constant, completeness,
            location: None, reason: None, targets: vec![Pc(0, 0x3000)], evidence: Default::default(),
        };
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1100);
            fixture.edit_joined().calls = vec![edge];
            fixture.edit_joined().indirect_sites = Some(vec![site(2, Completeness::Exhaustive), site(3, Completeness::Corroborated)]);
            fixture
        }], ..Default::default() };
        let result = xrefs(&index, "0x2000");
        let refs = result["references"].as_array().expect("references");
        assert!(refs.iter().any(|r| r["kind"] == "call_argument_value"));
        let sites = xrefs(&index, "0x3000");
        let indirect = sites["references"].as_array().expect("indirect site references");
        assert_eq!(indirect.len(), 2);
        assert_eq!(indirect[0]["block"], 2);
        assert_eq!(indirect[0]["confidence"], "exhaustive");
        assert_eq!(indirect[1]["block"], 3);
        assert_eq!(indirect[1]["confidence"], "corroborated");
    }

    #[test]
    fn import_witnesses_keep_confidence() {
        let site = |block, source| IndirectRecord { block: Some(block), source,
            kind: SiteKind::ComputedCall, origin: SiteOrigin::Field, completeness: Completeness::Corroborated,
            targets: vec![Pc(0, 0x2000)], location: Some(0x3000), reason: None,
            evidence: crate::IndirectEvidence { conditions: crate::CodePtrConditions {
                initial_data_section: true, open_call_preservation: true, ..Default::default()
            }, ..Default::default() }
        };
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1100);
            fixture.edit_joined().calls = vec![
            call(0x2000, 0x1104, EdgeKind::DirectExternal), call(0x2000, 0x1108, EdgeKind::StaticCall),
            call(0x2000, 0x110c, EdgeKind::HumanCall), call(0x2000, 0x1110, EdgeKind::IndirectField),
            call(0x2000, 0x1114, EdgeKind::IndirectInitialData),
        ];
            fixture.edit_joined().indirect_sites = Some(vec![site(0, Some(Pc(0, 0x1114))), site(1, None)]);
            fixture
        }], objects: vec![ObjectName { base: 0x2000, size: 0, name: "external".into(),
            provenance: Some(ObjectProvenance::PeImport) }], ..Default::default() };
        let mut out = Vec::new();
        let options = super::super::QueryOptions {
            witnesses: super::super::WitnessOptions { all: true, ..Default::default() }, ..Default::default()
        };
        index.query_with_options("--who-touches", Some("external"), &mut out, None, None, options).expect("witness query");
        let text = std::str::from_utf8(&out).expect("witness text");
        for label in ["import target at 0x1104", "static call candidate at 0x1108", "human call hint at 0x110c",
            "indirect call target candidate [corroborated] at 0x1110"] {
            assert!(text.contains(label), "{text}");
        }
        for at in ["at 0x1114", "at unknown PC (block 1)"] {
            assert!(text.lines().any(|line| line.contains(at) && line.contains("open-call preservation")
                && line.contains("initial_data_section_not_exhaustive")), "{text}");
        }
        let json = xrefs(&index, "external");
        let rows = json["references"].as_array().expect("references");
        let sourced = rows.iter().find(|row| row["source"] == serde_json::json!([0, 0x1114])).expect("sourced initializer");
        assert_eq!(sourced["edge_kind"], serde_json::json!(EdgeKind::IndirectInitialData));
        assert_eq!(sourced["conditions"]["initial_data_section"], true);
        assert_eq!(rows.iter().find(|row| row["block"] == 1).expect("unsourced initializer")["conditions"]["open_call_preservation"], true);

        out.clear();
        index.query_with_options("--function", Some("0x1100"), &mut out, None, None, options).expect("function query");
        let text = std::str::from_utf8(&out).expect("function text");
        assert!(text.lines().any(|line| line.contains("indirect:initial_data")
            && line.contains("at 0x1114") && line.contains("[ABI-conditional (open-call preservation)]")), "{text}");
    }

    #[test]
    fn literal_join_index_matches_strided_interior_and_wrapping_overlaps() {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, 0x1100);
        f.edit_identity().name = "scanner".into();
        f.edit_local().accesses = vec![
            // Bounded non-wrapping stride touching 0x2000, 0x2004, 0x2008, 0x200c, 0x2010.
            crate::Access {
                base: 0x2000, offset: 0, width: 16, write: false, stride: 4,
                bounds: Some((0, 4)), address_bits: 64, source: Some(Pc(0, 0x1104)),
                ..Default::default()
            },
            // Unbounded stride hitting even offsets starting at 0x3000.
            crate::Access {
                base: 0x3000, offset: 0, width: 8, write: true, stride: 8,
                bounds: None, address_bits: 64, source: Some(Pc(0, 0x1108)),
                ..Default::default()
            },
            // Direct 4-byte access starting before a literal and overlapping its first byte.
            crate::Access {
                base: 0x4000, offset: 0, width: 32, write: false, stride: 0,
                bounds: None, address_bits: 64, source: Some(Pc(0, 0x110c)),
                ..Default::default()
            },
        ];
        let index = Index { functions: vec![f], ..Default::default() };
        let join = index.literal_join_index();
        assert_eq!(join.references.len(), 1, "direct access only in sorted references");
        assert_eq!(join.references[0].end, 0x4004);
        let mut budget = 100_000usize;
        let (hit_interior, _, inc1) = join.overlapping_strided(0x2009, 0x200f, 5, &mut budget);
        assert!(!inc1);
        assert_eq!(hit_interior.len(), 1);
        assert_eq!(hit_interior[0].source, Some(Pc(0, 0x1104)));
        assert_eq!(hit_interior[0].geometry, Some("bounded"));
        assert!(join.overlapping_strided(0x200a, 0x200c, 5, &mut budget).0.is_empty());
        let (hit_unbounded, _, inc2) = join.overlapping_strided(0x3010, 0x3014, 5, &mut budget);
        assert!(!inc2);
        assert_eq!(hit_unbounded.len(), 1);
        assert_eq!(hit_unbounded[0].source, Some(Pc(0, 0x1108)));
        assert!(hit_unbounded[0].possible_strided);
        assert!(join.overlapping_strided(0x3011, 0x3017, 5, &mut budget).0.is_empty());
        let (oversized, total_over, inc3) = join.overlapping_strided(0x3000, 0x5000, 5, &mut budget);
        assert!(oversized.is_empty() && total_over == 0 && inc3, "unbounded span > 4096 must report incomplete");
        assert!(!join.has_material_reference(0x3000, 0x3010), "unbounded stride must not count as material ref");
        let mut zero_budget = 0usize;
        assert!(join.overlapping_strided(0x3010, 0x3014, 5, &mut zero_budget).2, "exhausted budget must report incomplete");

        // Singleton nonzero bound projects to concrete element address, not origin.
        let mut s = PublishedSummary::fixture();
        s.edit_identity().entry = Pc(0, 0x1200);
        s.edit_identity().name = "singleton".into();
        s.edit_local().accesses = vec![crate::Access {
            base: 0x2000, offset: 0, width: 32, write: false, stride: 4,
            bounds: Some((2, 2)), address_bits: 64, source: Some(Pc(0, 0x1204)),
            ..Default::default()
        }];
        let sjoin = Index { functions: vec![s], ..Default::default() }.literal_join_index();
        assert!(sjoin.has_material_reference(0x2008, 0x200c));
        assert!(!sjoin.has_material_reference(0x2000, 0x2004), "origin must not match singleton [2,2]");
        let (srefs, stotal) = sjoin.material_references(0x2008, 0x200c, 5);
        assert_eq!(stotal, 1);
        assert_eq!((srefs[0].address, srefs[0].end, srefs[0].geometry), (0x2008, 0x200c, Some("singleton")));
    }
}
