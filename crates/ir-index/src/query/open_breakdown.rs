//! V20 evidence, not a reconstruction of the missing receiver def-use graph.
//! Site-linked tables and exact blockers take precedence. Then come recognized
//! returns/imports, known arguments, site-linked stores, indexed paths, mutable
//! callbacks, body-level blockers, and opaque/unattributed. No negative label
//! proves unsolvability. Call adjacency, raw ABI registers and unlisted chains
//! cannot identify a site's receiver or writer.
use crate::IndirectReason;
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

use ir_analysis::Pc;
use serde::Serialize;

pub(super) mod by_loss;

use crate::{Completeness, PublishedSummary, Index, IndirectRecord, OriginKind, ShapeRef, SiteKind, SiteOrigin, UnknownCause};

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
    reason: Option<IndirectReason>,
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

/// Retypd's shape projection retains the tagged transfer use at some
/// precise read types. Walk only local read fields, bounded to three loads;
/// `S<n>` identifiers are row-local and are never compared across functions.
fn shape_path(f: &PublishedSummary, s: &IndirectRecord) -> Option<ShapePath> {
    let source = s.source?;
    let mut found = None;
    let mut budget = 128;
    for (&register, ty) in &f.local().input_types {
        let Some(root) = ty.plain_shape_ref() else { continue };
        walk_shape(&f.local().shapes, root, source, ShapePath {
            register, field: 0, depth: 0, stride: None, written: false,
        }, &mut found, &mut budget).ok()?;
    }
    found
}

fn walk_shape(
    shapes: &[crate::Shape],
    root: ShapeRef,
    source: Pc,
    path: ShapePath,
    found: &mut Option<ShapePath>,
    budget: &mut usize,
) -> Result<(), ()> {
    let Some(shape) = shapes.get(root.0 as usize) else { return Ok(()); };
    let mut visit_read = |offset: i64, stride: Option<i64>, written: bool, ty: &crate::PortType| -> Result<(), ()> {
        if !ty.local_transfers.is_empty() {
            *budget = budget.checked_sub(1).ok_or(())?;
            if ty.local_transfers.binary_search(&source).is_ok() {
                if found.is_some() { return Err(()); }
                let next = ShapePath {
                    field: if path.depth == 0 { offset } else { path.field },
                    depth: path.depth + 1,
                    stride: path.stride.or(stride),
                    written,
                    ..path
                };
                *found = Some(next);
            }
            return Ok(());
        }
        if let Some(child) = ty.plain_shape_ref().filter(|_| ty.is_pointer()) {
            *budget = budget.checked_sub(1).ok_or(())?;
            let next = ShapePath {
                field: if path.depth == 0 { offset } else { path.field },
                depth: path.depth + 1,
                stride: path.stride.or(stride),
                written: false,
                ..path
            };
            if next.depth < 3 {
                walk_shape(shapes, child, source, next, found, budget)?;
            }
        }
        Ok(())
    };
    for group in &shape.fields {
        match group {
            crate::ShapeFieldGroup::Field(field) => {
                let written = !field.writes.is_empty();
                for ty in &field.reads {
                    visit_read(field.offset, None, written, ty)?;
                }
            }
            crate::ShapeFieldGroup::Overlap { fields } => {
                for field in fields {
                    let written = !field.writes.is_empty();
                    for ty in &field.reads {
                        visit_read(field.offset, None, written, ty)?;
                    }
                }
            }
        }
    }
    for region in &shape.regions {
        if !region.write {
            visit_read(region.offset, Some(region.stride), false, &region.ty)?;
        }
    }
    Ok(())
}

fn has_callback_shape(path: Option<ShapePath>) -> bool {
    // A nonzero vptr displacement can be an ordinary secondary vtable.
    path.is_some_and(|p| p.written || p.depth == 1)
}

struct Facts {
    unmodeled: BTreeSet<Pc>,
    unmodeled_callers: BTreeMap<Pc, (Pc, Pc)>,
    imports: BTreeSet<u64>,
    exact_writes: BTreeMap<u64, (Pc, Option<Pc>)>,
}

impl Facts {
    fn new(index: &Index) -> Self {
        let mut unmodeled = BTreeSet::new();
        let mut unmodeled_callers = BTreeMap::new();
        let mut exact_writes = BTreeMap::new();
        for f in &index.functions {
            if f.local().unmodeled_here {
                unmodeled.insert(f.entry);
                for call in f.joined().calls.iter().filter(|call| call.kind.is_direct()) {
                    let witness = (f.entry, call.source);
                    let old = unmodeled_callers.entry(call.target).or_insert(witness);
                    *old = (*old).min(witness);
                }
            }
            for a in &f.local().accesses {
                if a.write && let Some(addr) = a.direct_addr() {
                    let witness = (f.entry, a.source);
                    let old = exact_writes.entry(addr).or_insert(witness);
                    *old = (*old).min(witness);
                }
            }
        }
        Self { unmodeled, unmodeled_callers,
            imports: index.objects.iter().filter_map(|o| o.import_entry().map(|pc| pc.1)).collect(), exact_writes }
    }

    fn receiver(f: &PublishedSummary, s: &IndirectRecord, shape: Option<ShapePath>) -> Option<u16> {
        if let Some(table) = s.evidence.parameter_table { return Some(table.register); }
        if let Some(path) = shape { return Some(path.register); }
        if s.origin != SiteOrigin::Param { return None; }
        // A bare Param can be any live-in register, including a non-ABI
        // input. Only a unique local code witness can recover the register.
        let source = s.source?;
        let mut coded = f.local().input_types.iter().filter(|(_, ty)| ty.is_code() && ty.local_transfers.binary_search(&source).is_ok());
        let (&r, _) = coded.next()?;
        coded.next().is_none().then_some(r)
    }

    fn classify<'a>(&self, f: &'a PublishedSummary, s: &'a IndirectRecord) -> (Bucket, Evidence<'a>) {
        if let Some(base) = s.evidence.linked_table {
            return (Bucket::CrossDll, Evidence { address: Some(base), ..evidence("linked_table") });
        }
        match s.reason {
            Some(reason @ IndirectReason::LinkedDispatchSlotUnavailable) => return (Bucket::CrossDll, evidence(reason.as_str())),
            Some(reason @ (IndirectReason::JoinBudgetCapped | IndirectReason::TargetBudgetCapped
                | IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan)) => return (Bucket::Local, evidence(reason.as_str())),
            _ => {}
        }
        if s.evidence.target_set_incomplete { return (Bucket::Local, evidence("target_set_incomplete")); }
        if s.evidence.scan_incomplete { return (Bucket::Local, evidence("scan_incomplete")); }
        if s.evidence.placement_witnesses_omitted != 0 { return (Bucket::Local, evidence("placement_witnesses_omitted")); }
        if let Some(cause) = f.local().unknown_sites.read.iter().chain(&f.local().unknown_sites.write)
            .filter(|c| c.source.is_some() && c.source == s.source && matches!(c.cause,
                UnknownCause::LoadDepthLimit | UnknownCause::OriginSetLimit | UnknownCause::RegionLimit | UnknownCause::ExportTruncation))
            .min_by_key(|c| c.cause.as_str())
        {
            return (Bucket::Local, evidence(cause.cause.as_str()));
        }
        if s.kind == SiteKind::IndirectJump && let Some(pc) = s.source
            && f.machine().indirect_analysis_limits.binary_search(&pc).is_ok()
        {
            return (Bucket::Local, evidence("IndirectAnalysisLimit"));
        }
        if s.source.is_some_and(|pc| f.local().machine_return_sites.contains(&pc)) {
            return (Bucket::Opaque, evidence("machine_return_at_site"));
        }
        if s.location.is_some_and(|addr| self.imports.contains(&addr)) {
            return (Bucket::Opaque, Evidence { address: s.location, ..evidence("import_coordinate_at_site") });
        }
        let shape = shape_path(f, s);
        let reg = Self::receiver(f, s, shape);
        let argument = reg.and_then(|r| f.joined().caller_arguments.iter().find(|a| a.register == r && a.sites != 0));
        if !has_callback_shape(shape) && shape.is_none_or(|p| p.depth < 3)
            && let Some(a) = argument && let Some(&v) = a.constants.iter().find(|&&c| c != 0 && c != u64::MAX)
        {
            return (Bucket::Caller, Evidence { address: Some(v), register: reg, ..evidence("known_direct_argument_constant") });
        }
        let field = shape.map(|p| p.field).or_else(|| s.evidence.slot.and_then(|slot| slot.vptr))
            .or_else(|| s.evidence.parameter_table.map(|t| t.offset));
        // A site writer carries the receiver binding. A call edge plus an
        // OutWrite does not: PC order gives neither dominance nor liveness.
        if let Some(w) = s.evidence.writers.iter().filter(|w| w.function != f.entry).min_by_key(|w| (w.function, w.source)) {
            return (Bucket::Parent, Evidence { function: Some(w.function), pc: w.source, address: s.location,
                offset: field, ..evidence("site_field_writer") });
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
        if has_callback_shape(shape) {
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
        if f.local().unmodeled_here { return (Bucket::Local, evidence("unmodeled_here")); }
        if let Some(&(caller, pc)) = self.unmodeled_callers.get(&f.entry) {
            return (Bucket::Local, Evidence { function: Some(caller), pc: Some(pc), ..evidence("unmodeled_here_in_direct_caller") });
        }
        // PC order only rules out later evidence; it does not prove dominance.
        if let Some(call) = f.joined().calls.iter().filter(|c| c.kind.is_direct() && self.unmodeled.contains(&c.target)
            && s.source.is_some_and(|pc| c.source.0 == pc.0 && c.source.1 <= pc.1))
            .min_by_key(|c| (c.target, c.source))
        {
            return (Bucket::Local, Evidence { function: Some(call.target), pc: Some(call.source), ..evidence("unmodeled_here_in_direct_callee") });
        }
        if let Some(d) = f.diagnostics().iter().map(String::as_str).chain(f.failure())
            .filter(|d| !d.starts_with(crate::VIA_CALL_TRUNCATED)
                && !crate::compact::diagnostics::reserved(d)
                && !d.starts_with("type analysis is partial: callee type constraints") && blocked(d))
            .min()
        {
            return (Bucket::Local, evidence(d));
        }
        if s.source.is_none() && f.delegation_truncated() { return (Bucket::Local, evidence("delegation_truncated_at_unsourced_site")); }
        if s.source.is_none() && f.machine().local_unresolved && s.kind != SiteKind::IndirectJump {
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

fn blocked(reason: &str) -> bool {
    ["budget", "truncat", "capped", "incomplete_scan", "BlockLimit", "IndirectLimit", "Retypd", "retypd"]
        .into_iter().any(|marker| reason.contains(marker))
}

fn report(index: &Index, limit: usize) -> Report<'_> {
    let mut buckets = BUCKETS.map(|bucket| Row { bucket, count: 0, percent: 0.0, examples: Vec::new() });
    let facts = Facts::new(index);
    let mut open_sites = 0;
    for f in &index.functions {
        for (ordinal, s) in f.joined().indirect_sites.iter().flatten().enumerate().filter(|(_, s)| s.completeness == Completeness::Open) {
            let (bucket, evidence) = facts.classify(f, s);
            let row = &mut buckets[bucket as usize];
            row.count += 1;
            open_sites += 1;
            if limit != 0 {
                let example = Example { ordinal, function_entry: f.entry, function_name: &f.name, site_pc: s.source,
                    block: s.block, kind: s.kind, origin: s.origin, reason: s.reason, evidence };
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
    use crate::{Access, CallArgValue, CallEdge, CallSiteArg, CallerArgument, CauseSite, DispatchSlot, EdgeKind,
        FieldWriter, Header, IndirectEvidence, OutWrite, ParameterTable, PlaceCell, PlaceRoot, RegularAccess,
        ReturnPlace, SemanticContract, UnknownSites, scorecard::Scorecard};

    fn site(origin: SiteOrigin) -> IndirectRecord {
        IndirectRecord { block: Some(0), source: None, kind: SiteKind::ComputedCall, origin, completeness: Completeness::Open,
            location: None, reason: None, targets: Vec::new(), evidence: IndirectEvidence::default() }
    }

    fn call(target: u64, source: u64, args: Vec<CallSiteArg>) -> CallEdge {
        CallEdge { target: Pc(0, target), source: Pc(0, source), kind: EdgeKind::Direct, location: None, reads: None, args }
    }

    fn argument(register: u16) -> CallerArgument {
        CallerArgument { register, sites: 1, value: None, constants: vec![0x3000], constants_truncated: false,
            nonconstant_sites: 0, origins: Vec::new(), origins_truncated: false }
    }

    fn table(register: u16, offset: i64, stride: i64) -> ParameterTable {
        ParameterTable { register, offset, stride, base_conversion: None, sign_extended_sum: None }
    }

    fn dispatch(vptr: i64) -> IndirectRecord {
        let mut row = site(SiteOrigin::TableRun);
        row.source = Some(Pc(0, 0x1030));
        row.evidence.slot = Some(DispatchSlot { offset: 16, vptr: Some(vptr) });
        row
    }

    const LOCAL_TRANSFER: Pc = Pc(0, 0x1030);

    fn ptr_shape(shape: u32) -> crate::PortType {
        crate::PortType { scalar: crate::PortScalar::Pointer, shape: Some(ShapeRef(shape)), ..Default::default() }
    }

    fn code_transfer(pc: Pc) -> crate::PortType {
        crate::PortType { scalar: crate::PortScalar::CodePointer, local_transfers: vec![pc], ..Default::default() }
    }

    fn shape_field(offset: i64, width: u16, reads: Vec<crate::PortType>, writes: Vec<crate::PortType>) -> crate::ShapeFieldGroup {
        crate::ShapeFieldGroup::Field(crate::ShapeField { offset, width, reads, writes })
    }

    fn dispatch_owner(s: IndirectRecord, offset: i64, stride: Option<i64>) -> PublishedSummary {
        let s0 = match stride {
            Some(stride) => crate::Shape {
                regions: vec![crate::ShapeRegion {
                    stride,
                    index_kind: crate::AccessIndexKind::Value,
                    offset,
                    width: 64,
                    write: false,
                    arithmetic: crate::AddressArithmetic::Native,
                    index_bound: None,
                    ty: ptr_shape(1),
                }],
                ..Default::default()
            },
            None => crate::Shape {
                fields: vec![shape_field(offset, 64, vec![ptr_shape(1)], Vec::new())],
                ..Default::default()
            },
        };
        let s1 = crate::Shape {
            fields: vec![shape_field(16, 64, vec![code_transfer(LOCAL_TRANSFER)], Vec::new())],
            ..Default::default()
        };
        {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_local().input_types = BTreeMap::from([(1, ptr_shape(0))]);
            fixture.edit_local().shapes = vec![s0, s1];
            fixture.edit_joined().indirect_sites = Some(vec![s]);
            fixture
        }
    }

    #[test]
    fn loss_keys_do_not_coalesce_owners_receivers_or_exact_budget_tags() -> io::Result<()> {
        let entry = Pc(0, 0x1000);
        let mut f = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture
        };
        let mut rows = Vec::new();
        for (i, (owner, receiver, tag)) in [(entry, "entry:r1", crate::BudgetKind::Work), (entry, "entry:r2", crate::BudgetKind::Work),
            (entry, "result:bb1:r0", crate::BudgetKind::Work), (entry, "entry:r1", crate::BudgetKind::StackSearch), (Pc(0, 0x2000), "entry:r1", crate::BudgetKind::Work)].into_iter().enumerate() {
            let mut s = dispatch(0);
            s.source = Some(Pc(0, 0x1050-i as u64));
            let mut loss = crate::FlowLoss::limited(&s, owner, tag);
            loss.receiver = Some(receiver.into());
            if i == 1 {
                loss.coordinate = Some(0x4300);
                loss.publications = 3;
            }
            f.edit_joined().flow_losses.push(loss);
            // Duplicate diagnostic keys must keep the original first frontier.
            f.edit_joined().flow_losses.push(crate::FlowLoss::limited(&s, owner, crate::BudgetKind::Providers));
            rows.push(s);
        }
        rows.push(site(SiteOrigin::Unclassified));
        f.edit_joined().indirect_sites = Some(rows);
        let index = Index { functions: vec![f], ..Default::default() };
        let mut bytes = Vec::new();
        by_loss::write(&index, 1, true, &mut bytes)?;
        let result: serde_json::Value = serde_json::from_slice(&bytes)?;
        let groups = result["groups"].as_array().expect("groups");
        assert_eq!(groups.len(), 5);
        let two = groups.iter().find(|g| g["count"] == 2).expect("entry register family");
        assert_eq!(two["examples"][0]["site_pc"], serde_json::json!([0, 0x104f]));
        assert_eq!(two["transfer_shape"], "vptr_slot");
        assert_eq!(two["owner_relation"], "consumer");
        assert!(groups.iter().any(|g| g["owner_relation"] == "frontier"));
        assert!(groups.iter().any(|g| g["receiver_kind"] == "result"));
        assert!(groups.iter().any(|g| g["budget"] == "stack_search"));
        assert!(groups.iter().any(|g| g["blocker"] == "no_diagnostic" && g.get("budget").is_none()));
        let frontier = &two["examples"][0]["frontier"];
        assert_eq!(frontier["coordinate"], 0x4300);
        assert_eq!(frontier["publications"], 3);
        bytes.clear();
        by_loss::write(&index, 1, false, &mut bytes)?;
        let text = std::str::from_utf8(&bytes).expect("text");
        assert!(text.contains("receiver=entry:r2 coordinate=0x4300 publications=3"), "{text}");
        assert!(!text.contains("publications=0"));
        Ok(())
    }

    #[test]
    fn site_budget_does_not_make_another_transfer_locally_incomplete() {
        let first = site(SiteOrigin::Unclassified);
        let mut second = first.clone();
        second.block = Some(1);
        second.source = Some(Pc(0, 0x1030));
        let loss = crate::FlowLoss::limited(&first, Pc(0, 0x1000), crate::BudgetKind::Work);
        let f = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().indirect_sites = Some(vec![first, second.clone()]);
            fixture.edit_joined().flow_losses = vec![loss];
            fixture
        };
        let index = Index { functions: vec![f], ..Default::default() };
        let facts = Facts::new(&index);
        assert!(matches!(facts.classify(&index.functions[0], &second).0, Bucket::Opaque));
    }

    #[test]
    fn linked_initializer_register_does_not_name_the_saved_entry_object() {
        let mut s = dispatch(0);
        s.block = Some(2);
        let mut owner = dispatch_owner(s, 0, None);
        // The function keeps entry r1, but passes a different object in r1.
        owner.edit_joined().calls.push(CallEdge { kind: EdgeKind::DirectExternal,
            ..call(0x7000, 0x1010, vec![CallSiteArg { register: 1, value: CallArgValue::Const { v: 0x8000 } }]) });
        owner.edit_local().linked_initializers.push(ir_analysis::effects::LinkedInitializer {
            block: 1, register: 1, offset: 0, table: 0x9000, placed: true,
        });
        let index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::CrossDll as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
    }

    #[test]
    fn a_call_edge_cannot_attach_a_stamp_to_a_transfer() {
        let mut sourced = dispatch(0);
        sourced.evidence.parameter_table = Some(table(1, 0, 0));
        let mut unsourced = sourced.clone();
        unsourced.source = None;
        let mut overflow = site(SiteOrigin::Param);
        overflow.source = Some(Pc(0, 0x1030)); // Retained register, but no field coordinate.
        let mut forwarded = site(SiteOrigin::Param);
        forwarded.evidence.parameter_table = Some(table(1, 1, 0));
        let index = Index { functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000);
                fixture.edit_local().input_types = BTreeMap::from([(1, code_transfer(LOCAL_TRANSFER))]);
                fixture.edit_joined().calls = vec![
                    // This call can be on a different branch; PC order is not dominance.
                    call(0x2000, 0x1010, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: -1, arithmetic: Default::default() } }]),
                    call(0x2000, 0x1020, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: i64::MAX, arithmetic: Default::default() } }]),
                    call(0x3000, 0x1040, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: -1, arithmetic: Default::default() } }]),
                ];
                fixture.edit_joined().indirect_sites = Some(vec![sourced, unsourced, overflow]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x2000);
                *fixture.edit_out_writes() = vec![OutWrite { register: 1, return_min_bytes: None,
                offset: 1, bits: 64, big_endian: false, value: None, places: Vec::new(), dispatch_table: Some(0x8000) }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x3000);
                fixture.edit_joined().indirect_sites = Some(vec![forwarded]);
                fixture
            },
        ], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.open_sites, 4);
        assert_eq!(result.buckets[Bucket::Parent as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
    }

    #[test]
    fn sole_abi_input_does_not_identify_bare_param_transfer() {
        let header = Header { semantic_contract: SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
            ..Default::default() };
        let mut s = site(SiteOrigin::Param);
        s.source = Some(Pc(0, 0x1030));
        // RAX and RCX are both live, but only RCX (1) is an ABI argument.
        let index = Index { header, functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_local().inputs = vec![0, 1];
            fixture.edit_joined().caller_arguments = vec![argument(1)];
            fixture.edit_joined().indirect_sites = Some(vec![s]);
            fixture
        }], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Caller as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
    }

    #[test]
    fn indexed_shape_ignores_interior_roots() {
        let mut owner = dispatch_owner(dispatch(0), 0, Some(8));
        let port = owner.edit_local().input_types.get_mut(&1).expect("receiver port");
        port.offset = Some(-8);
        let mut index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Container as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);

        let port = index.functions[0].edit_local().input_types.get_mut(&1).expect("receiver port");
        port.offset = None;
        assert_eq!(report(&index, 5).buckets[Bucket::Container as usize].count, 1);
    }

    #[test]
    fn read_type_union_walks_the_strided_first_shape() {
        let mut owner = dispatch_owner(dispatch(0), 0, None);
        owner.edit_local().shapes.push(crate::Shape::default());
        owner.edit_local().shapes[0].regions.push(crate::ShapeRegion {
            stride: 8,
            index_kind: crate::AccessIndexKind::Value,
            offset: 0,
            width: 64,
            write: false,
            arithmetic: crate::AddressArithmetic::Native,
            index_bound: None,
            ty: ptr_shape(2),
        });
        let s1 = &mut owner.edit_local().shapes[1];
        if let crate::ShapeFieldGroup::Field(field) = &mut s1.fields[0] {
            let offset = field.offset;
            let width = field.width;
            let ty = field.reads.pop().expect("transfer type");
            s1.fields.clear();
            s1.regions.push(crate::ShapeRegion {
                stride: 8,
                index_kind: crate::AccessIndexKind::Value,
                offset,
                width,
                write: false,
                arithmetic: crate::AddressArithmetic::Native,
                index_bound: None,
                ty,
            });
        }
        let index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        let bucket = &result.buckets[Bucket::Container as usize];
        assert_eq!(bucket.count, 1);
        let e = &bucket.examples[0].evidence;
        assert_eq!((e.signal, e.stride), ("strided_shape_path_to_transfer", Some(8)));
    }

    #[test]
    fn secondary_vtable_is_not_a_mutable_callback_without_a_write() {
        let owner = dispatch_owner(dispatch(24), 24, None);
        let index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Mutable as usize].count, 0);
        let e = &result.buckets[Bucket::Opaque as usize].examples[0].evidence;
        assert_eq!((e.register, e.offset), (Some(1), Some(24)));
    }

    #[test]
    fn summary_chain_at_a_different_offset_does_not_hide_exact_cell_write() {
        let mut s = site(SiteOrigin::Field);
        s.location = Some(0x4000);
        let owner = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().indirect_sites = Some(vec![s]);
            fixture.edit_local().regular_accesses = vec![RegularAccess { write: false, bits: 64, place: ReturnPlace {
                root: PlaceRoot::LoadedThrough, base: 0, register: 0, offset: 0, stride: 0, word: 0, loaded_bits: 0,
                through: Some(PlaceCell { root: PlaceRoot::Constant, base: 0x4000, register: 0, offset: 8,
                    step: 0, word: 0, bits: 64, loaded_bits: 0, repeated: true }), inner: Vec::new(), bounds: None,
            } }];
            fixture
        };
        let writer = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x2000);
            fixture.edit_local().accesses = vec![Access {
            base: 0x4000, width: 64, address_bits: 64, write: true, ..Default::default()
        }];
            fixture
        };
        let index = Index { functions: vec![owner, writer], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Container as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Mutable as usize].examples[0].evidence.function, Some(Pc(0, 0x2000)));
    }

    #[test]
    fn residual_jump_uses_only_its_exact_blocker_not_another_sites_cause() {
        let mut blocked = site(SiteOrigin::Unclassified);
        blocked.source = Some(Pc(0, 0x1030));
        blocked.kind = SiteKind::IndirectJump;
        let mut unrelated = blocked.clone();
        unrelated.source = Some(Pc(0, 0x1040));
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().indirect_sites = Some(vec![blocked, unrelated]);
            fixture.edit_local().unknown_sites = UnknownSites { read: vec![
                CauseSite { block: 0, op: None, cause: UnknownCause::LoadDepthLimit, source: Some(Pc(0, 0x1030)) },
            ], ..Default::default() };
            fixture
        }], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Local as usize].examples[0].evidence.signal, "load_depth_limit");
        assert_eq!(result.buckets[Bucket::Opaque as usize].examples[0].site_pc, Some(Pc(0, 0x1040)));
    }

    #[test]
    fn indirect_analysis_limit_blocks_only_the_jump_at_its_exact_pc() {
        let jump = |source| IndirectRecord { source: Some(source), kind: SiteKind::IndirectJump,
            ..site(SiteOrigin::Unclassified) };
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(1, 0x1000);
            fixture.edit_joined().indirect_sites = Some(vec![jump(Pc(1, 0x1030)), jump(Pc(1, 0x10300)), jump(Pc(0, 0x1030))]);
            fixture.edit_machine().indirect_analysis_limits = vec![Pc(1, 0x1030)];
            fixture
        }], ..Default::default() };
        let result = report(&index, 5);
        let local = &result.buckets[Bucket::Local as usize];
        assert_eq!(local.count, 1);
        assert_eq!(local.examples[0].site_pc, Some(Pc(1, 0x1030)));
        assert_eq!(local.examples[0].evidence.signal, "IndirectAnalysisLimit");
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 2);
    }

    #[test]
    fn displayed_callee_blocker_is_independent_of_call_order() {
        let marked = |entry| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, entry);
            fixture.edit_local().unmodeled = true;
            fixture.edit_local().unmodeled_here = true;
            fixture
        };
        let mut index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().calls = vec![call(0x3000, 0x1010, Vec::new()), call(0x2000, 0x1020, Vec::new())];
            fixture.edit_joined().indirect_sites = Some(vec![dispatch(0)]);
            fixture
        }, marked(0x2000), marked(0x3000)],
            ..Default::default() };
        for _ in 0..2 {
            let result = report(&index, 5);
            let e = &result.buckets[Bucket::Local as usize].examples[0].evidence;
            assert_eq!((e.function, e.pc), (Some(Pc(0, 0x2000)), Some(Pc(0, 0x1020))));
            index.functions[0].edit_joined().calls.reverse();
        }
    }

    #[test]
    fn later_unmodeled_callee_does_not_block_an_earlier_open_call() {
        let early = dispatch(0);
        let mut late = early.clone();
        late.source = Some(Pc(0, 0x1050));
        let index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().calls = vec![call(0x2000, 0x1040, Vec::new())];
            fixture.edit_joined().indirect_sites = Some(vec![early, late]);
            fixture
        }, {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x2000);
            fixture.edit_local().unmodeled = true;
            fixture.edit_local().unmodeled_here = true;
            fixture
        }],
            ..Default::default() };
        let result = report(&index, 5);
        let local = &result.buckets[Bucket::Local as usize].examples;
        assert_eq!(local.len(), 1);
        assert_eq!((local[0].site_pc, local[0].evidence.pc), (Some(Pc(0, 0x1050)), Some(Pc(0, 0x1040))));
        assert_eq!(result.buckets[Bucket::Opaque as usize].examples[0].site_pc, Some(Pc(0, 0x1030)));
    }

    #[test]
    fn strided_write_template_does_not_match_fixed_dispatch_cell() {
        let mut owner = dispatch_owner(dispatch(0), 0, None);
        owner.edit_local().shapes[1].regions.push(crate::ShapeRegion {
            stride: 8,
            index_kind: crate::AccessIndexKind::Value,
            offset: 16,
            width: 64,
            write: true,
            arithmetic: crate::AddressArithmetic::Native,
            index_bound: Some((1, 3)),
            ty: crate::PortType { scalar: crate::PortScalar::CodePointer, ..Default::default() },
        });
        let mut index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Mutable as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
        if let crate::ShapeFieldGroup::Field(field) = &mut index.functions[0].edit_local().shapes[1].fields[0] {
            field.writes.push(crate::PortType { scalar: crate::PortScalar::CodePointer, ..Default::default() });
        }
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Mutable as usize].examples[0].evidence.signal, "callback_field_in_site_shape");
    }

    #[test]
    fn permuting_body_diagnostics_keeps_the_same_rendered_blocker() -> io::Result<()> {
        let mut index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_joined().indirect_sites = Some(vec![dispatch(0)]);
            *fixture.edit_diagnostics() = vec!["IndirectLimit at 0x1008".into(), "BlockLimit at 0x1010".into()];
            fixture
        }], ..Default::default() };
        for json in [false, true] {
            let mut first = Vec::new();
            let mut second = Vec::new();
            write(&index, 5, json, &mut first)?;
            index.functions[0].edit_diagnostics().reverse();
            write(&index, 5, json, &mut second)?;
            assert_eq!(first, second);
            assert!(String::from_utf8_lossy(&first).contains("BlockLimit at 0x1010"));
        }
        Ok(())
    }

    #[test]
    fn partitions_open_sites_and_keeps_address_order_in_limited_examples() {
        let mut caller = site(SiteOrigin::Param);
        caller.evidence.parameter_table = Some(table(1, 16, 8)); // Caller evidence is stronger than the index alone.
        let mut parent = site(SiteOrigin::TableRun);
        parent.evidence.slot = Some(DispatchSlot { offset: 16, vptr: Some(0) });
        parent.evidence.writers.push(FieldWriter { function: Pc(0, 0x3000), source: Some(Pc(0, 0x3008)),
            block: 1, instruction: 0, target: Pc(0, 0x3020), base: 0, stride: 0, count: None, parameter: None,
            conditions: Default::default() });
        let mut container = site(SiteOrigin::Param);
        container.evidence.parameter_table = Some(table(1, 16, -8));
        let mut cross = site(SiteOrigin::TableRun);
        cross.evidence.linked_table = Some(0x7000);
        let mut mutable = site(SiteOrigin::Field);
        mutable.location = Some(0x8000);
        let mut local = site(SiteOrigin::Param);
        local.evidence.parameter_table = Some(table(1, 16, 8));
        local.reason = Some(IndirectReason::JoinBudgetCapped); // An explicit cap takes precedence.
        let mut opaque = site(SiteOrigin::Unclassified);
        opaque.kind = SiteKind::IndirectJump;
        let mk = |entry, s| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_joined().indirect_sites = Some(vec![s]);
            fixture
        };
        let mut index = Index { functions: vec![
            mk(Pc(0, 0x2000), opaque.clone()), mk(Pc(1, 0x1000), caller),
            mk(Pc(0, 0x1010), parent), mk(Pc(0, 0x1020), container), mk(Pc(0, 0x1030), cross),
            mk(Pc(0, 0x1040), mutable), mk(Pc(0, 0x1050), local), mk(Pc(2, 0x1060), opaque),
        ], ..Default::default() };
        index.functions[1].edit_joined().caller_arguments.push(argument(1));
        index.functions[7].edit_machine().local_unresolved = true;
        index.functions.push({
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x3000);
            fixture.edit_local().accesses = vec![Access {
            base: 0x8000, width: 64, address_bits: 64, write: true, ..Default::default()
        }];
            fixture.edit_joined().calls = vec![CallEdge { kind: EdgeKind::HumanCall, target: Pc(2, 0x1060), source: Pc(0, 0x3020),
            reads: None, location: None, args: Vec::new() }];
            fixture.edit_local().unmodeled = true;
            fixture.edit_local().unmodeled_here = true;
            fixture
        });
        let mut partial = site(SiteOrigin::Field);
        partial.completeness = Completeness::Corroborated;
        index.functions[4].edit_joined().indirect_sites.as_mut().expect("inventory").push(partial);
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
    fn bounded_indexed_shape_must_end_in_the_queried_transfer_not_a_nearby_callback() {
        let mut indexed = site(SiteOrigin::TableRun);
        indexed.source = Some(Pc(0, 0x1030));
        let mut adjacent = indexed.clone();
        adjacent.source = Some(Pc(0, 0x1040));
        let mut row = dispatch_owner(indexed, 16, Some(-8));
        if let crate::ShapeFieldGroup::Field(field) = &mut row.edit_local().shapes[1].fields[0] {
            field.offset = 0;
        }
        row.edit_joined().indirect_sites.as_mut().expect("inventory").push(adjacent);
        *row.edit_delegation_truncated() = true;
        *row.edit_diagnostics() = vec!["via_call evidence truncated: cap".into(),
            "type analysis is partial: callee type constraints were withheld or reduced for a budget".into()];
        let index = Index { functions: vec![row], ..Default::default() };
        let report = report(&index, 5);
        assert_eq!(report.buckets[2].examples[0].site_pc, Some(Pc(0, 0x1030)));
        assert_eq!(report.buckets[2].examples[0].evidence.stride, Some(-8));
        assert_eq!(report.buckets[6].examples[0].site_pc, Some(Pc(0, 0x1040)));
    }
}
