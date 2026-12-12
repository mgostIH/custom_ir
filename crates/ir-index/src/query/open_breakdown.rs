//! V20 evidence, not a reconstruction of the missing receiver def-use graph.
//! Precedence: site-linked table, site cap, recognized return/import; then known
//! arguments, matched stores, indexed paths, import arguments, mutable
//! callbacks, body-level blockers, and opaque/unattributed. No negative label
//! proves unsolvability. An unlisted chain, a slot offset, or a transitive
//! `linked_library` bit alone cannot identify its receiver or writer.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

use ir_analysis::Pc;
use ir_core::ast::RegId;
use serde::Serialize;

use crate::{CallArgValue, CallEdge, Completeness, FunctionSummary, Index, IndirectRecord, OriginKind,
    OutWrite, PlaceRoot, SiteKind, SiteOrigin, UnknownCause};

#[derive(Clone, Copy)]
#[repr(usize)]
enum Bucket {
    Caller, Parent, Container, CrossDll, Mutable, Local, Opaque,
}

const BUCKETS: [&str; 7] = ["caller_known_entry_param", "parent_field_stamped", "container_or_strided_path",
    "cross_dll_boundary", "mutable_global_or_heap_callback", "local_blocker", "opaque_external_or_non_vtable"];

#[derive(Default, Serialize)]
struct Evidence<'a> {
    signal: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    function: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pc: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    register: Option<u16>,
    #[serde(skip_serializing_if = "Option::is_none")]
    offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    address: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stride: Option<i64>,
}

fn evidence(signal: &str) -> Evidence<'_> { Evidence { signal, ..Evidence::default() } }

#[derive(Serialize)]
struct Example<'a> {
    #[serde(skip)]
    ordinal: usize,
    function_entry: Pc,
    function_name: &'a str,
    site_pc: Option<Pc>,
    block: Option<u32>,
    kind: SiteKind,
    origin: SiteOrigin,
    reason: Option<&'a str>,
    evidence: Evidence<'a>,
}

type AddressOrder = (u64, u32);
type ExampleOrder = (AddressOrder, AddressOrder, Option<u32>, usize);

impl Example<'_> {
    fn order(&self) -> ExampleOrder {
        let address_order = |Pc(ctx, pc)| (pc, ctx);
        (address_order(self.function_entry), self.site_pc.map_or((u64::MAX, u32::MAX), address_order), self.block, self.ordinal)
    }
}

#[derive(Serialize)]
struct Row<'a> {
    bucket: &'static str,
    count: usize,
    percent: f64,
    examples: Vec<Example<'a>>,
}

#[derive(Serialize)]
struct Report<'a> {
    open_sites: usize,
    buckets: [Row<'a>; BUCKETS.len()],
}

#[derive(Clone, Copy)]
struct ShapePath {
    register: u16,
    /// First load off the parent, or the target field for a one-load callback.
    field: i64,
    depth: u8,
    stride: Option<i64>,
    written: bool,
}

fn shape_id(ty: &str) -> Option<usize> {
    let (_, id) = ty.rsplit_once(" -> S")?;
    id.trim_end_matches(" [native]").parse().ok()
}

fn at_site(ty: &str, Pc(ctx, pc): Pc) -> bool {
    ty.split("(guest 0x").skip(1).any(|rest| {
        let Some((addr, rest)) = rest.split_once("/ctx") else { return false };
        let Some((context, _)) = rest.split_once(')') else { return false };
        u64::from_str_radix(addr, 16) == Ok(pc) && context.parse::<u32>() == Ok(ctx)
    })
}

/// Retypd's V20 shape projection retains the tagged transfer use at some
/// precise read types. Walk only local read fields, bounded to three loads;
/// `S<n>` identifiers are row-local and are never compared across functions.
fn shape_path(f: &FunctionSummary, s: &IndirectRecord) -> Option<ShapePath> {
    let site = s.source?;
    let mut found = None;
    let mut budget = 128;
    for (&register, ty) in &f.input_types {
        let Some(root) = shape_id(ty) else { continue };
        walk_shape(&f.shapes, root, site, ShapePath {
            register, field: 0, depth: 0, stride: None, written: false,
        }, &mut found, &mut budget).ok()?;
    }
    found
}

fn walk_shape(shapes: &[String], root: usize, site: Pc, path: ShapePath, found: &mut Option<ShapePath>,
    budget: &mut usize) -> Result<(), ()> {
    let Some((_, fields)) = shapes.get(root).and_then(|row| row.split_once(" {")) else { return Ok(()) };
    for field in fields.split(';') {
        *budget = budget.checked_sub(1).ok_or(())?;
        let field = field.trim_start_matches([' ', '}']);
        let Some((offset_width, ty)) = field.split_once(" R:") else { continue };
        let mut words = offset_width.split_whitespace().rev();
        let Some(width) = words.next() else { continue };
        let Some(offset) = words.next().and_then(|s| s.parse::<i64>().ok()) else { continue };
        let indexed = words.next().and_then(|s| s.split_once('*')).and_then(|(step, _)| step.parse::<i64>().ok());
        let next = ShapePath {
            field: if path.depth == 0 { offset } else { path.field }, depth: path.depth + 1,
            stride: path.stride.or(indexed), ..path
        };
        if ty.starts_with("code") && at_site(ty, site) {
            if found.is_some() { return Err(()); }
            let written = fields.split(';').any(|other| other.rsplit_once(" W:").is_some_and(|(prefix, _)| {
                let mut words = prefix.split_whitespace().rev();
                words.next() == Some(width) && words.next().and_then(|s| s.parse::<i64>().ok()) == Some(offset)
            }));
            *found = Some(ShapePath { written, ..next });
        } else if next.depth < 3 && ty.starts_with("ptr") && let Some(child) = shape_id(ty) {
            walk_shape(shapes, child, site, next, found, budget)?;
        }
    }
    Ok(())
}

fn has_callback_shape(path: Option<ShapePath>, s: &IndirectRecord) -> bool {
    path.is_some_and(|p| p.written || p.depth == 1 || (p.depth == 2 && p.field != 0
        && s.evidence.slot.is_some_and(|slot| slot.vptr == Some(p.field))))
}

struct Facts<'a> {
    index: &'a Index,
    rows: BTreeMap<Pc, &'a FunctionSummary>,
    callers: BTreeMap<Pc, Vec<(Pc, &'a CallEdge)>>,
    imports: BTreeSet<u64>,
    exact_writes: BTreeMap<u64, (Pc, Option<Pc>)>,
    abi: Option<&'static arch_common::Abi<'static>>,
}

impl<'a> Facts<'a> {
    fn new(index: &'a Index) -> Self {
        let mut callers = BTreeMap::<_, Vec<_>>::new();
        let mut exact_writes = BTreeMap::new();
        for f in &index.functions {
            for call in &f.calls {
                if call.kind.is_direct() { callers.entry(call.target).or_default().push((f.entry, call)); }
            }
            for a in &f.accesses {
                if a.write && let Some(addr) = a.direct_addr() {
                    let witness = (f.entry, a.source);
                    let old = exact_writes.entry(addr).or_insert(witness);
                    *old = (*old).min(witness);
                }
            }
        }
        for incoming in callers.values_mut() {
            incoming.sort_unstable_by_key(|(entry, call)| (*entry, call.source));
        }
        Self { index, rows: index.functions.iter().map(|f| (f.entry, f)).collect(), callers,
            imports: index.objects.iter().filter_map(|o| o.import_entry().map(|pc| pc.1)).collect(), exact_writes,
            abi: super::register_model(&index.header).map(|(_, abi)| abi) }
    }

    fn receiver(&self, f: &FunctionSummary, s: &IndirectRecord, shape: Option<ShapePath>) -> Option<u16> {
        if let Some(table) = s.evidence.parameter_table { return Some(table.register); }
        if let Some(path) = shape { return Some(path.register); }
        if s.origin != SiteOrigin::Param { return None; }
        // A bare Param drops its register; prefer a unique at-site code input,
        // otherwise only a single ABI argument input can disambiguate it.
        if let Some(pc) = s.source {
            let mut coded = f.input_types.iter().filter(|(_, ty)| ty.starts_with("code") && at_site(ty, pc));
            if let Some((&r, _)) = coded.next() { return coded.next().is_none().then_some(r); }
        }
        let mut regs = f.inputs.iter().copied().filter(|&r| self.abi.is_none_or(|abi| abi.is_arg_register(RegId(r))));
        let r = regs.next()?;
        regs.next().is_none().then_some(r)
    }

    fn is_address(&self, address: u64) -> bool {
        address != 0 && (self.rows.contains_key(&Pc(0, address))
            || self.index.objects.iter().any(|o| o.base == address && o.import_entry().is_none()))
    }

    fn stamp(&self, ow: &OutWrite) -> bool {
        ow.dispatch_table.is_some() || ow.places.iter().any(|p| p.root == PlaceRoot::Constant && p.stride == 0 && p.base != 0)
            || ow.value.as_ref().is_some_and(|v| v.unsigned.0 == v.unsigned.1 && self.is_address(v.unsigned.0))
    }

    fn external(&self, edge: &CallEdge) -> bool {
        edge.kind.is_direct() && (self.imports.contains(&edge.target.1)
            || self.index.header.semantic_contract.linked_exports.iter().any(|lib| {
                let p = lib.placement;
                edge.target.1.checked_sub(p.window).is_some_and(|off| off < p.end - p.start)
            }))
    }

    fn classify(&self, f: &'a FunctionSummary, s: &'a IndirectRecord) -> (Bucket, Evidence<'a>) {
        let reason = s.reason.as_deref().unwrap_or_default();
        if let Some(base) = s.evidence.linked_table {
            return (Bucket::CrossDll, Evidence { address: Some(base), ..evidence("linked_table") });
        }
        if reason == "linked_dispatch_slot_unavailable" {
            return (Bucket::CrossDll, evidence(reason));
        }
        if blocked(reason) || s.evidence.writers_truncated {
            return (Bucket::Local, evidence(if blocked(reason) { reason } else { "site_writer_evidence_truncated" }));
        }
        if s.source.is_some_and(|pc| f.machine_return_sites.contains(&pc)) {
            return (Bucket::Opaque, evidence("machine_return_at_site"));
        }
        if s.location.is_some_and(|addr| self.imports.contains(&addr)) {
            return (Bucket::Opaque, Evidence { address: s.location, ..evidence("import_coordinate_at_site") });
        }
        let shape = shape_path(f, s);
        let reg = self.receiver(f, s, shape);
        let argument = reg.and_then(|r| f.caller_arguments.iter().find(|a| a.register == r && a.sites != 0));
        if !has_callback_shape(shape, s) && shape.is_none_or(|p| p.depth < 3)
            && let Some(a) = argument && let Some(&v) = a.constants.iter().find(|&&c| c != 0 && c != u64::MAX)
        {
            return (Bucket::Caller, Evidence { address: Some(v), register: reg, ..evidence("known_direct_argument_constant") });
        }
        let incoming = self.callers.get(&f.entry).into_iter().flatten();
        let field = shape.map(|p| p.field).or_else(|| s.evidence.slot.and_then(|slot| slot.vptr))
            .or_else(|| s.evidence.parameter_table.map(|t| t.offset));
        let calls = f.calls.iter().filter(|c| c.kind.is_direct() && before(c, s.source));
        if let Some(w) = s.evidence.writers.iter().filter(|w| w.function != f.entry).min_by_key(|w| (w.function, w.source)) {
            return (Bucket::Parent, Evidence { function: Some(w.function), pc: w.source, address: s.location,
                offset: field, ..evidence("site_field_writer") });
        }
        for call in calls.clone() {
            if let Some(provider) = self.rows.get(&call.target)
                && let Some(ow) = provider.out_writes.iter().find(|ow| ow.return_min_bytes.is_none() && self.stamp(ow)
                    && call.args.iter().any(|arg| arg.register == ow.register && match arg.value {
                        CallArgValue::Param { reg: r, off } => reg == Some(r) && off.checked_add(ow.offset) == field,
                        CallArgValue::Const { v } => s.location == Some(v.wrapping_add_signed(ow.offset)),
                        CallArgValue::GlobalWord { .. } | CallArgValue::Frame { .. } => false,
                    }))
            {
                return (Bucket::Parent, Evidence { function: Some(provider.entry), pc: Some(call.source), register: reg,
                    offset: Some(ow.offset), ..evidence("direct_callee_stamps_matching_field") });
            }
        }
        for &(caller, edge) in incoming.clone() {
            let Some(r) = reg else { break };
            let Some(arg) = edge.args.iter().find(|a| a.register == r) else { continue };
            let Some(provider) = self.rows.get(&caller) else { continue };
            for ctor in provider.calls.iter().filter(|c| c.kind.is_direct() && c.source.1 < edge.source.1) {
                if let Some(row) = self.rows.get(&ctor.target)
                    && row.out_writes.iter().any(|ow| ow.return_min_bytes.is_none() && Some(ow.offset) == field
                        && self.stamp(ow) && ctor.args.iter().any(|a| a.register == ow.register && a.value == arg.value))
                {
                    let bucket = if shape.is_some_and(|p| p.depth == 2 && s.evidence.slot.is_some_and(|slot| slot.vptr == field)) {
                        Bucket::Caller
                    } else { Bucket::Parent };
                    return (bucket, Evidence { function: Some(row.entry), pc: Some(ctor.source), register: reg,
                        offset: field, ..evidence("direct_caller_passes_object_stamped_by_earlier_call") });
                }
            }
        }
        if let Some(a) = argument && let Some(o) = a.origins.iter().find(|o| matches!(o.kind, OriginKind::GlobalElement | OriginKind::CellElement)) {
            return (Bucket::Container, Evidence { register: reg, address: Some(o.base), stride: Some(o.stride),
                ..evidence("known_direct_argument_strided_element") });
        }
        if let Some(t) = s.evidence.parameter_table.filter(|t| t.stride != 0) {
            return (Bucket::Container, Evidence { register: reg, offset: Some(t.offset), stride: Some(t.stride),
                ..evidence("indexed_parameter_table_at_site") });
        }
        if let Some(path) = shape.filter(|p| p.stride.is_some()) {
            return (Bucket::Container, Evidence { register: reg, offset: Some(path.field), stride: path.stride,
                ..evidence("strided_shape_path_to_transfer") });
        }
        for a in f.regular_accesses.iter().filter(|a| !a.write) {
            let p = &a.place;
            let root = p.cells().next();
            let tied = match root.map_or(p.root, |c| c.root) {
                PlaceRoot::EntryRegister => reg == Some(root.map_or(p.register, |c| c.register))
                    && field == Some(root.map_or(p.offset, |c| c.offset)),
                PlaceRoot::Constant | PlaceRoot::LoadedWord => s.location == Some(root.map_or(p.base, |c| c.base)),
                PlaceRoot::LoadedThrough => false,
            };
            if tied && (p.stride != 0 || p.cells().any(|c| c.step != 0 || c.repeated)) {
                return (Bucket::Container, Evidence { register: reg, address: s.location, offset: Some(p.offset),
                    stride: (p.stride != 0).then_some(p.stride), ..evidence("regular_read_with_matching_root") });
            }
        }
        if reg.is_some() && let Some(init) = f.linked_initializers.iter().find(|i| Some(i.register) == reg && Some(i.offset) == field
            && s.block.is_some_and(|b| i.block < b))
        {
            return (Bucket::CrossDll, Evidence { register: reg, offset: Some(init.offset), address: Some(init.table),
                ..evidence("linked_initializer_matching_register_and_offset") });
        }
        if shape.is_some_and(|p| p.depth == 2 && s.evidence.slot.is_some_and(|slot| slot.vptr == field))
            && let Some(r) = reg && let Some(call) = calls.clone().find(|call| self.external(call)
                && call.args.iter().any(|a| matches!(a.value, CallArgValue::Param { reg, off: 0 } if reg == r)))
        {
            return (Bucket::CrossDll, Evidence { function: Some(call.target), pc: Some(call.source), register: reg,
                ..evidence("entry_receiver_passed_to_import") });
        }
        if let Some(addr) = s.location
            && matches!(s.origin, SiteOrigin::Field | SiteOrigin::Table | SiteOrigin::TableRun)
        {
            if let Some(&(writer, pc)) = self.exact_writes.get(&addr) {
                return (Bucket::Mutable, Evidence { function: Some(writer), pc, address: Some(addr), ..evidence("write_to_target_cell") });
            }
            if s.evidence.conditions.initial_data_section {
                return (Bucket::Mutable, Evidence { address: Some(addr), ..evidence("writable_initial_data_cell") });
            }
        }
        if has_callback_shape(shape, s) {
            return (Bucket::Mutable, Evidence { register: reg, offset: field, ..evidence("callback_field_in_site_shape") });
        }
        if let Some(table) = s.evidence.parameter_table {
            return (Bucket::Mutable, Evidence { register: reg, offset: Some(table.offset),
                ..evidence("callback_read_through_parameter_without_admitted_writer") });
        }
        if s.origin == SiteOrigin::Field && s.location.is_none() && s.evidence.slot.is_none() {
            return (Bucket::Mutable, evidence("object_relative_callback_without_admitted_writer"));
        }
        if s.kind == SiteKind::IndirectJump && matches!(s.origin, SiteOrigin::Unclassified | SiteOrigin::Table)
            && shape.is_none()
        {
            return (Bucket::Opaque, evidence("residual_jump_without_receiver_evidence"));
        }
        // Site-local diagnostics are stronger than body-wide flags: the
        // unresolved transfer itself may set local_unresolved, and an
        // unrelated incomplete callee can set delegation_truncated.
        if f.unmodeled_here { return (Bucket::Local, evidence("unmodeled_here")); }
        if let Some(&(caller, call)) = incoming.clone().find(|(caller, _)| self.rows.get(caller).is_some_and(|f| f.unmodeled_here)) {
            return (Bucket::Local, Evidence { function: Some(caller), pc: Some(call.source), ..evidence("unmodeled_here_in_direct_caller") });
        }
        if let Some(call) = calls.clone().find(|c| self.rows.get(&c.target).is_some_and(|f| f.unmodeled_here)) {
            return (Bucket::Local, Evidence { function: Some(call.target), pc: Some(call.source), ..evidence("unmodeled_here_in_direct_callee") });
        }
        if let Some(d) = f.diagnostics.iter().map(String::as_str).chain(f.failure.as_deref())
            .find(|d| !d.starts_with(crate::VIA_CALL_TRUNCATED)
                && !d.starts_with("type analysis is partial: callee type constraints") && blocked(d))
        {
            return (Bucket::Local, evidence(d));
        }
        if let Some(cause) = f.unknown_sites.read.iter().chain(&f.unknown_sites.write)
            .find(|c| c.source.is_some() && c.source == s.source && matches!(c.cause,
                UnknownCause::LoadDepthLimit | UnknownCause::OriginSetLimit | UnknownCause::RegionLimit | UnknownCause::ExportTruncation))
        {
            return (Bucket::Local, evidence(cause.cause.as_str()));
        }
        if s.source.is_none() && f.delegation_truncated { return (Bucket::Local, evidence("delegation_truncated_at_unsourced_site")); }
        if s.source.is_none() && f.local_unresolved && s.kind != SiteKind::IndirectJump {
            return (Bucket::Local, evidence("local_unresolved_at_unsourced_site"));
        }
        if s.kind == SiteKind::TrampolineCall { return (Bucket::Local, evidence("unresolved_trampoline")); }
        if let Some(slot) = s.evidence.slot {
            return (Bucket::Opaque, Evidence { register: reg, offset: field, address: s.location,
                ..evidence(if slot.vptr.is_some() { "dispatch_slot_without_attributable_provider" } else { "dispatch_slot_without_vptr_origin" }) });
        }
        (Bucket::Opaque, evidence(if s.kind == SiteKind::IndirectJump { "residual_jump_without_receiver_evidence" }
            else { "no_attributable_v20_receiver_evidence" }))
    }
}

fn before(edge: &CallEdge, pc: Option<Pc>) -> bool {
    pc.is_none_or(|pc| edge.source.0 == pc.0 && edge.source.1 < pc.1)
}

fn blocked(reason: &str) -> bool {
    ["budget", "truncat", "capped", "incomplete_scan", "BlockLimit", "IndirectLimit", "Retypd", "retypd"]
        .into_iter().any(|marker| reason.contains(marker))
}

fn report(index: &Index, limit: usize) -> Report<'_> {
    let mut buckets = BUCKETS.map(|bucket| Row { bucket, count: 0, percent: 0.0, examples: Vec::new() });
    let facts = Facts::new(index);
    let mut open_sites = 0;
    for f in &index.functions {
        for (ordinal, s) in f.indirect_sites.iter().flatten().enumerate().filter(|(_, s)| s.completeness == Completeness::Open) {
            let (bucket, evidence) = facts.classify(f, s);
            let row = &mut buckets[bucket as usize];
            row.count += 1;
            open_sites += 1;
            if limit != 0 {
                let example = Example { ordinal, function_entry: f.entry, function_name: &f.name, site_pc: s.source,
                    block: s.block, kind: s.kind, origin: s.origin, reason: s.reason.as_deref(), evidence };
                if limit == usize::MAX {
                    row.examples.push(example);
                } else {
                    let at = row.examples.partition_point(|e| e.order() < example.order());
                    if at < limit {
                        if row.examples.len() == limit { row.examples.pop(); }
                        row.examples.insert(at, example);
                    }
                }
            }
        }
    }
    for row in &mut buckets {
        if limit == usize::MAX { row.examples.sort_unstable_by_key(Example::order); }
        if open_sites != 0 { row.percent = 100.0 * row.count as f64 / open_sites as f64; }
    }
    Report { open_sites, buckets }
}

pub(super) fn write(index: &Index, limit: usize, json: bool, out: &mut impl Write) -> io::Result<()> {
    let report = report(index, limit);
    if json { serde_json::to_writer(&mut *out, &report)?; return writeln!(out); }
    writeln!(out, "Open indirect sites: {}", report.open_sites)?;
    for row in report.buckets {
        writeln!(out, "{}: {} ({:.2}%)", row.bucket, row.count, row.percent)?;
        for e in row.examples {
            write!(out, "  {} {} site=", e.function_entry, e.function_name)?;
            if let Some(pc) = e.site_pc { write!(out, "{pc}")?; } else { write!(out, "unknown")?; }
            write!(out, " {:?} {:?} {}", e.kind, e.origin, e.evidence.signal)?;
            if let Some(block) = e.block { write!(out, " block={block}")?; }
            if let Some(r) = e.reason { write!(out, " reason={r}")?; }
            if let Some(function) = e.evidence.function { write!(out, " witness={function}")?; }
            if let Some(pc) = e.evidence.pc { write!(out, " witness_pc={pc}")?; }
            if let Some(r) = e.evidence.register { write!(out, " register={r}")?; }
            if let Some(offset) = e.evidence.offset { write!(out, " offset={offset:+}")?; }
            if let Some(addr) = e.evidence.address { write!(out, " address={addr:#x}")?; }
            if let Some(stride) = e.evidence.stride { write!(out, " stride={stride:+}")?; }
            writeln!(out)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Access, CallerArgument, DispatchSlot, EdgeKind, FieldWriter, IndirectEvidence, ParameterTable, scorecard::Scorecard};

    fn site(origin: SiteOrigin) -> IndirectRecord {
        IndirectRecord { block: Some(0), source: None, kind: SiteKind::ComputedCall, origin, completeness: Completeness::Open,
            location: None, reason: None, targets: Vec::new(), evidence: IndirectEvidence::default() }
    }

    #[test]
    fn partitions_open_sites_and_keeps_address_order_in_limited_examples() {
        let table = |stride| ParameterTable { register: 1, offset: 16, stride, base_conversion: None, sign_extended_sum: None };
        let mut caller = site(SiteOrigin::Param);
        caller.evidence.parameter_table = Some(table(8)); // Caller evidence is stronger than the index alone.
        let arg = CallerArgument { register: 1, sites: 1, value: None, constants: vec![0x3000], constants_truncated: false,
            nonconstant_sites: 0, origins: Vec::new(), origins_truncated: false };
        let mut parent = site(SiteOrigin::TableRun);
        parent.evidence.slot = Some(DispatchSlot { offset: 16, vptr: Some(0) });
        parent.evidence.writers.push(FieldWriter { function: Pc(0, 0x3000), source: Some(Pc(0, 0x3008)),
            block: 1, instruction: 0, target: Pc(0, 0x3020), base: 0, stride: 0, count: None, parameter: None,
            conditions: Default::default() });
        let mut container = site(SiteOrigin::Param);
        container.evidence.parameter_table = Some(table(-8));
        let mut cross = site(SiteOrigin::TableRun);
        cross.evidence.linked_table = Some(0x7000);
        let mut mutable = site(SiteOrigin::Field);
        mutable.location = Some(0x8000);
        let mut local = site(SiteOrigin::Param);
        local.evidence.parameter_table = Some(table(8));
        local.reason = Some("join_budget_capped".into()); // An explicit cap takes precedence.
        let mut opaque = site(SiteOrigin::Unclassified);
        opaque.kind = SiteKind::IndirectJump;
        let mk = |entry, s| FunctionSummary { entry, indirect_sites: Some(vec![s]), ..Default::default() };
        let mut index = Index { functions: vec![
            mk(Pc(0, 0x2000), opaque.clone()), mk(Pc(1, 0x1000), caller),
            mk(Pc(0, 0x1010), parent), mk(Pc(0, 0x1020), container), mk(Pc(0, 0x1030), cross),
            mk(Pc(0, 0x1040), mutable), mk(Pc(0, 0x1050), local), mk(Pc(2, 0x1060), opaque),
        ], ..Default::default() };
        index.functions[1].caller_arguments.push(arg);
        index.functions[7].local_unresolved = true;
        index.functions.push(FunctionSummary { entry: Pc(0, 0x3000), accesses: vec![Access {
            base: 0x8000, width: 64, address_bits: 64, arithmetic: "native".into(), write: true, ..Default::default()
        }], calls: vec![CallEdge { kind: EdgeKind::HumanCall, target: Pc(2, 0x1060), source: Pc(0, 0x3020),
            reads: None, location: None, args: Vec::new() }], unmodeled: true, unmodeled_here: true, ..Default::default() });
        let mut partial = site(SiteOrigin::Field);
        partial.completeness = Completeness::Corroborated;
        index.functions[4].indirect_sites.as_mut().expect("inventory").push(partial);
        let report = report(&index, 1);
        assert_eq!(report.open_sites, Scorecard::from_index(&index, false).totals.open_indirect);
        assert_eq!(report.open_sites, 8);
        assert_eq!(report.buckets.each_ref().map(|b| b.count), [1, 1, 1, 1, 1, 1, 2]);
        assert_eq!(report.buckets.each_ref().map(|b| b.examples[0].function_entry.1),
            [0x1000, 0x1010, 0x1020, 0x1030, 0x1040, 0x1050, 0x1060]);
        assert_eq!(report.buckets[2].examples[0].evidence.stride, Some(-8));
        assert_eq!(report.buckets[4].examples[0].evidence.function, Some(Pc(0, 0x3000)));
        assert_eq!(report.buckets[6].percent, 25.0);
    }

    #[test]
    fn indexed_shape_must_end_in_the_queried_transfer_not_a_nearby_callback() {
        let mut indexed = site(SiteOrigin::TableRun);
        indexed.source = Some(Pc(0, 0x1030));
        let mut adjacent = indexed.clone();
        adjacent.source = Some(Pc(0, 0x1040));
        let row = FunctionSummary {
            entry: Pc(0, 0x1000), input_types: BTreeMap::from([(1, "ptr -> S0".into())]),
            shapes: vec!["S0 { stride -8*value +16 bv64 R:ptr -> S1 [native]; }".into(),
                "S1 { +0 bv64 R:code [observed call (guest 0x1030/ctx0)]; }".into()],
            indirect_sites: Some(vec![indexed, adjacent]), delegation_truncated: true,
            diagnostics: vec!["via_call evidence truncated: cap".into(),
                "type analysis is partial: callee type constraints were withheld or reduced for a budget".into()],
            ..Default::default()
        };
        let index = Index { functions: vec![row], ..Default::default() };
        let report = report(&index, 5);
        assert_eq!(report.buckets[2].examples[0].site_pc, Some(Pc(0, 0x1030)));
        assert_eq!(report.buckets[2].examples[0].evidence.stride, Some(-8));
        assert_eq!(report.buckets[6].examples[0].site_pc, Some(Pc(0, 0x1040)));
    }
}
