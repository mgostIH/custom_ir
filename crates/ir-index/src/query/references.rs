use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}, ops::Range};

use ir_analysis::Pc;
use serde::Serialize;

use super::{FnName, Index, Names, NameTier, hex_address};
use crate::{CallArgValue, CallSiteArg, DataRef, EdgeKind, PublishedSummary};
use crate::display::Offset;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
enum Kind { Read, Write, Operand, CallArgument, CallArgumentValue, ImportTarget, CallTarget, StaticCallCandidate, HumanCallHint, ObservedCall, IndirectCallTarget }

impl Kind {
    fn text(self) -> &'static str {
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
enum StrideGeometry {
    #[default]
    None,
    Singleton,
    Bounded,
    BoundedWrapping,
    Unbounded,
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
        let geometry = if access.stride == 0 {
            StrideGeometry::None
        } else {
            match access.bounds {
                Some((lo, hi)) if lo == hi => StrideGeometry::Singleton,
                Some(_) if form.progression(access).is_some() => StrideGeometry::Bounded,
                Some(_) => StrideGeometry::BoundedWrapping,
                None => StrideGeometry::Unbounded,
            }
        };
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
        let corroborated = row.local().data_refs.binary_search(&DataRef { addr, source }).is_ok()
            || row.local().accesses.iter().any(|a| a.source == source && a.direct_addr() == Some(addr));
        let kind = if corroborated { Kind::CallArgument } else { Kind::CallArgumentValue };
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

impl Index {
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

    pub(super) fn xrefs(&self, names: &Names<'_>, value: &str, json: bool, witnesses: super::WitnessOptions, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let named = self.resolve_named_global(names, value).map_err(io::Error::other)?;
        let exact_function = !value.starts_with("0x") && !value.starts_with("0X")
            && !value.starts_with(|c: char| c.is_ascii_digit())
            && !self.matching_functions(names, value, NameTier::Exact).is_empty();
        let (addr, target) = if let Some(selector) = named {
            (selector.start(), None)
        } else if let Some(raw) = hex_address(value).filter(|_| !exact_function) {
            (self.reference_address(names, raw).map_err(io::Error::other)?, None)
        } else {
            let target = self.select_function(names, value, functions).map_err(io::Error::other)?;
            (target.1, Some(target))
        };
        let point = u128::from(addr);
        let imports = self.import_addresses(&(point..point + 1));
        let known_address = named.is_some() || target.is_some() || self.known_reference_address(names, addr);
        let truncated_functions = functions.values().filter(|f| f.local().data_refs_truncated).count();
        let call_args_truncated_functions = functions.values().filter(|f| f.local().call_args_truncated).count();
        let rows = functions.values().flat_map(|f| {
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
            refs.into_iter().map(move |reference| (f, reference))
        });
        // Both renderers enumerate functions by PC and references by key.
        // Limit before attaching presentation metadata or sorting by rank.
        let mut remaining = witnesses.cap(5);
        let mut omitted = 0usize;
        let mut omitted_non_exact = 0usize;
        let rows = rows.filter(|(_, reference)| {
            if witnesses.exact_only && !reference.exact() {
                omitted_non_exact += 1;
                return false;
            }
            if !reference.possible_strided() { return true; }
            if remaining == 0 { omitted += 1; return false; }
            remaining -= 1;
            true
        });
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
            let mut references: Vec<_> = rows.map(|(f, reference)| Row { function: f.entry, function_name: &f.name, reference,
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
            return write_json(out, &result);
        }
        write!(out, "Cross-references to {value:?} ({addr:#x})")?;
        if let Some(global) = names.sidecar.and_then(|o| o.global(addr))
            && let Some(name) = &global.name { write!(out, " [overlay:{}] {}", name.provenance, name.value)?; }
        writeln!(out, ":")?;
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
            writeln!(out, "  ({omitted_non_exact} non-exact reference(s) omitted by --exact-only)")?;
        }
        if omitted != 0 {
            writeln!(out, "  ... plus {omitted} possible wrapping/unbounded strided overlaps (pass --all-witnesses to list all)")?;
        }
        if let Some(nav) = slot_nav {
            if !nav.table_memberships.is_empty() {
                writeln!(out, "Retained dispatch-table memberships (immutable word claims, exact-base labels only):")?;
                for m in &nav.table_memberships {
                    let linked = crate::dispatch::layout(&self.linked_dispatch, m.table).is_some();
                    write!(out, "  table={} slot[{}]", names.address(m.table, linked), m.slot_index)?;
                    if let Some(off) = m.byte_offset { write!(out, " ({})", Offset(off.into()))?; }
                    if let Some(word) = m.word_addr { write!(out, " word={word:#x}")?; }
                    write!(out, " -> {}", names.pc(m.target, linked))?;
                    for label in &m.labels {
                        write!(out, " {} [{}]", crate::display::text_token(&label.name), label.provenance)?;
                    }
                    writeln!(out)?;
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

    pub(super) fn refs_from(&self, names: &Names<'_>, value: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let pc = self.select_function(names, value, functions).map_err(io::Error::other)?;
        let f = functions.get(pc).ok_or_else(|| io::Error::other(format!("no indexed body for {pc}")))?;
        let mut refs = BTreeMap::<u64, BTreeSet<Reference>>::new();
        for reference in accesses(f, None).chain(operands(f)) {
            refs.entry(reference.addr).or_default().insert(reference);
        }
        #[derive(Serialize)]
        struct Row<'a> {
            address: u64, label: String, references: BTreeSet<Reference>,
            #[serde(skip_serializing_if = "Vec::is_empty")] overlay_sites: Vec<(Pc, &'a crate::overlay::SiteNote)>,
        }
        let label = |addr| names.object_at(addr).to_string();
        if json {
            let references: Vec<_> = refs.into_iter().map(|(address, references)| {
                let overlay_sites = references.iter().filter_map(|r| {
                    let pc = r.source?;
                    Some((pc, names.site_note(f.entry, Some(pc))?))
                }).collect();
                Row { address, label: label(address), references, overlay_sites }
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
        index.xrefs(&names, target, true, Default::default(), &mut bytes).expect("xrefs query");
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
            index.refs_from(&names, spelling, true, &mut out).expect("body evidence");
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
        index.xrefs(&names, "80000300", true, Default::default(), &mut bytes).expect("xrefs query");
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
                if from { index.refs_from(&names, "reader", json, out) }
                else { index.xrefs(&names, "0x2001", json, Default::default(), out) }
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
}
