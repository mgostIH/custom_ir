//! V20 evidence, not a reconstruction of the missing receiver def-use graph.
//! Site-linked tables and exact blockers take precedence. Then come recognized
//! returns/imports, known arguments, site-linked stores, indexed paths, mutable
//! callbacks, body-level blockers, and opaque/unattributed. No negative label
//! proves unsolvability. Call adjacency, raw ABI registers and unlisted chains
//! cannot identify a site's receiver or writer.
use crate::IndirectReason;
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

use ir_analysis::Pc;
use crate::compact::diagnostics::parse_pc;
use serde::Serialize;

pub(super) mod by_loss;

use crate::{Completeness, FunctionSummary, Index, IndirectRecord, OriginKind, SiteKind, SiteOrigin, UnknownCause};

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

fn shape_id(ty: &str) -> Option<usize> {
    let (_, id) = ty.rsplit_once(" -> S")?;
    // Indexed fields append arithmetic and optional inclusive bounds after
    // the shape ID. An interior view (`S1+8`) is not a plain shape edge.
    id.split_whitespace().next()?.parse().ok()
}

#[derive(Clone, Copy)]
struct TransferSite {
    owner: Pc,
    source: Pc,
}

impl TransferSite {
    fn matches(self, ty: &str) -> bool {
        ty.split(" [observed ").skip(1).any(|witness| {
            let Some((witness, _)) = witness.split_once(']') else { return false };
            let Some((description, location)) = witness.rsplit_once(" @ ") else { return false };
            // `layout::write_site` marks every imported origin. Its owner
            // and guest addresses stay in the exporting image's coordinates.
            if description.contains(" linked(") { return false; }
            let Some((owner, site)) = location.split_once("/b") else { return false };
            let Some((_, guest)) = site.split_once(" (guest ") else { return false };
            parse_pc(owner) == Some(self.owner) && guest.strip_suffix(')').and_then(parse_pc) == Some(self.source)
        })
    }
}

/// Retypd's V20 shape projection retains the tagged transfer use at some
/// precise read types. Walk only local read fields, bounded to three loads;
/// `S<n>` identifiers are row-local and are never compared across functions.
fn shape_path(f: &FunctionSummary, s: &IndirectRecord) -> Option<ShapePath> {
    let site = TransferSite { owner: f.entry, source: s.source? };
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

fn walk_shape(shapes: &[String], root: usize, site: TransferSite, path: ShapePath, found: &mut Option<ShapePath>,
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
        for alternative in ty.split('|') {
            if alternative.starts_with("code") && site.matches(alternative) {
                if found.is_some() { return Err(()); }
                // Same offset and width identify the same bytes only for fixed
                // fields. A strided write need not touch its template offset.
                let written = indexed.is_none() && fields.split(';').any(|other| other.split_once(" W:").is_some_and(|(prefix, _)| {
                    let fixed = prefix.rsplit_once('{').map_or(prefix, |(_, field)| field);
                    let mut words = fixed.trim_start_matches([' ', '}']).split_whitespace().rev();
                    words.next() == Some(width) && words.next().and_then(|s| s.parse::<i64>().ok()) == Some(offset)
                        && words.next().is_none()
                }));
                *found = Some(ShapePath { written, ..next });
            } else if next.depth < 3 && alternative.starts_with("ptr") && let Some(child) = shape_id(alternative) {
                walk_shape(shapes, child, site, next, found, budget)?;
            }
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
            if f.unmodeled_here {
                unmodeled.insert(f.entry);
                for call in f.calls.iter().filter(|call| call.kind.is_direct()) {
                    let witness = (f.entry, call.source);
                    let old = unmodeled_callers.entry(call.target).or_insert(witness);
                    *old = (*old).min(witness);
                }
            }
            for a in &f.accesses {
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

    fn receiver(f: &FunctionSummary, s: &IndirectRecord, shape: Option<ShapePath>) -> Option<u16> {
        if let Some(table) = s.evidence.parameter_table { return Some(table.register); }
        if let Some(path) = shape { return Some(path.register); }
        if s.origin != SiteOrigin::Param { return None; }
        // A bare Param can be any live-in register, including a non-ABI
        // input. Only a unique local code witness can recover the register.
        let transfer = TransferSite { owner: f.entry, source: s.source? };
        let mut coded = f.input_types.iter().filter(|(_, ty)| ty.starts_with("code") && transfer.matches(ty));
        let (&r, _) = coded.next()?;
        coded.next().is_none().then_some(r)
    }

    fn classify<'a>(&self, f: &'a FunctionSummary, s: &'a IndirectRecord) -> (Bucket, Evidence<'a>) {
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
        if let Some(cause) = f.unknown_sites.read.iter().chain(&f.unknown_sites.write)
            .filter(|c| c.source.is_some() && c.source == s.source && matches!(c.cause,
                UnknownCause::LoadDepthLimit | UnknownCause::OriginSetLimit | UnknownCause::RegionLimit | UnknownCause::ExportTruncation))
            .min_by_key(|c| c.cause.as_str())
        {
            return (Bucket::Local, evidence(cause.cause.as_str()));
        }
        if s.kind == SiteKind::IndirectJump && let Some(pc) = s.source
            && let Some(note) = f.diagnostics.iter().map(String::as_str).find(|note| {
                let Some((context, address)) = note.strip_prefix("IndirectAnalysisLimit at ")
                    .and_then(|location| location.split_once(":0x")) else { return false };
                context.parse().ok() == Some(pc.0) && u64::from_str_radix(address, 16).ok() == Some(pc.1)
            })
        {
            return (Bucket::Local, evidence(note));
        }
        if s.source.is_some_and(|pc| f.machine_return_sites.contains(&pc)) {
            return (Bucket::Opaque, evidence("machine_return_at_site"));
        }
        if s.location.is_some_and(|addr| self.imports.contains(&addr)) {
            return (Bucket::Opaque, Evidence { address: s.location, ..evidence("import_coordinate_at_site") });
        }
        let shape = shape_path(f, s);
        let reg = Self::receiver(f, s, shape);
        let argument = reg.and_then(|r| f.caller_arguments.iter().find(|a| a.register == r && a.sites != 0));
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
        if f.unmodeled_here { return (Bucket::Local, evidence("unmodeled_here")); }
        if let Some(&(caller, pc)) = self.unmodeled_callers.get(&f.entry) {
            return (Bucket::Local, Evidence { function: Some(caller), pc: Some(pc), ..evidence("unmodeled_here_in_direct_caller") });
        }
        // PC order only rules out later evidence; it does not prove dominance.
        if let Some(call) = f.calls.iter().filter(|c| c.kind.is_direct() && self.unmodeled.contains(&c.target)
            && s.source.is_some_and(|pc| c.source.0 == pc.0 && c.source.1 <= pc.1))
            .min_by_key(|c| (c.target, c.source))
        {
            return (Bucket::Local, Evidence { function: Some(call.target), pc: Some(call.source), ..evidence("unmodeled_here_in_direct_callee") });
        }
        if let Some(d) = f.diagnostics.iter().map(String::as_str).chain(f.failure.as_deref())
            .filter(|d| !d.starts_with(crate::VIA_CALL_TRUNCATED)
                && !crate::compact::diagnostics::reserved(d)
                && !d.starts_with("type analysis is partial: callee type constraints") && blocked(d))
            .min()
        {
            return (Bucket::Local, evidence(d));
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

    fn dispatch_owner(s: IndirectRecord, root: &str, witness: &str) -> FunctionSummary {
        FunctionSummary { entry: Pc(0, 0x1000), input_types: BTreeMap::from([(1, "ptr -> S0".into())]),
            shapes: vec![format!("S0 {{ {root}; }}"), format!("S1 {{ +16 bv64 R:code {witness}; }}")],
            indirect_sites: Some(vec![s]), ..Default::default() }
    }

    const LOCAL_TRANSFER: &str = "[observed call abi prepared=() read-after=() @ 0x1000/ctx0/b0.term (guest 0x1030/ctx0)]";

    #[test]
    fn loss_keys_do_not_coalesce_owners_receivers_or_exact_budget_tags() -> io::Result<()> {
        let entry = Pc(0, 0x1000);
        let mut f = FunctionSummary { entry, ..Default::default() };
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
            f.flow_losses.push(loss);
            // Duplicate diagnostic keys must keep the original first frontier.
            f.flow_losses.push(crate::FlowLoss::limited(&s, owner, crate::BudgetKind::Providers));
            rows.push(s);
        }
        rows.push(site(SiteOrigin::Unclassified));
        f.indirect_sites = Some(rows);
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
        let f = FunctionSummary { entry: Pc(0, 0x1000), indirect_sites: Some(vec![first, second.clone()]),
            flow_losses: vec![loss], ..Default::default() };
        let index = Index { functions: vec![f], ..Default::default() };
        let facts = Facts::new(&index);
        assert!(matches!(facts.classify(&index.functions[0], &second).0, Bucket::Opaque));
    }

    #[test]
    fn linked_initializer_register_does_not_name_the_saved_entry_object() {
        let mut s = dispatch(0);
        s.block = Some(2);
        let mut owner = dispatch_owner(s, "+0 bv64 R:ptr -> S1", LOCAL_TRANSFER);
        // The function keeps entry r1, but passes a different object in r1.
        owner.calls.push(CallEdge { kind: EdgeKind::DirectExternal,
            ..call(0x7000, 0x1010, vec![CallSiteArg { register: 1, value: CallArgValue::Const { v: 0x8000 } }]) });
        owner.linked_initializers.push(ir_analysis::effects::LinkedInitializer {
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
            FunctionSummary { entry: Pc(0, 0x1000), input_types: BTreeMap::from([(1, format!("code {LOCAL_TRANSFER}"))]),
                calls: vec![
                    // This call can be on a different branch; PC order is not dominance.
                    call(0x2000, 0x1010, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: -1, arithmetic: Default::default() } }]),
                    call(0x2000, 0x1020, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: i64::MAX, arithmetic: Default::default() } }]),
                    call(0x3000, 0x1040, vec![CallSiteArg { register: 1, value: CallArgValue::Param { reg: 1, off: -1, arithmetic: Default::default() } }]),
                ],
                indirect_sites: Some(vec![sourced, unsourced, overflow]), ..Default::default() },
            FunctionSummary { entry: Pc(0, 0x2000), out_writes: vec![OutWrite { register: 1, return_min_bytes: None,
                offset: 1, bits: 64, big_endian: false, value: None, places: Vec::new(), dispatch_table: Some(0x8000) }],
                ..Default::default() },
            FunctionSummary { entry: Pc(0, 0x3000), indirect_sites: Some(vec![forwarded]), ..Default::default() },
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
        let index = Index { header, functions: vec![FunctionSummary { entry: Pc(0, 0x1000), inputs: vec![0, 1],
            caller_arguments: vec![argument(1)], indirect_sites: Some(vec![s]), ..Default::default() }], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Caller as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
    }

    #[test]
    fn indexed_shape_rejects_foreign_image_owner_and_source_coordinates() {
        for location in [
            " linked(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa) @ 0x1000/ctx0/b0.term (guest 0x1030/ctx0)",
            " @ 0x2000/ctx0/b0.term (guest 0x1030/ctx0)",
            " @ 0x1000/ctx1/b0.term (guest 0x1030/ctx0)",
            " @ 0x1000/ctx0/b0.term (guest 0x1030/ctx1)",
        ] {
            let owner = dispatch_owner(dispatch(0), "stride +8*value +0 bv64 R:ptr -> S1 [native]",
                &format!("[observed call abi prepared=() read-after=(){location}]"));
            let index = Index { functions: vec![owner], ..Default::default() };
            let result = report(&index, 5);
            assert_eq!(result.buckets[Bucket::Container as usize].count, 0, "{location}");
            assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1, "{location}");
        }
    }

    #[test]
    fn read_type_union_walks_the_strided_first_shape() {
        let mut owner = dispatch_owner(dispatch(0), "+0 bv64 R:ptr -> S1|ptr -> S2", LOCAL_TRANSFER);
        owner.shapes[1] = format!("S1 {{ stride +8*value +16 bv64 R:code {LOCAL_TRANSFER}; }}");
        owner.shapes.push("S2 { +16 bv64 R:data; }".into());
        let index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        let bucket = &result.buckets[Bucket::Container as usize];
        assert_eq!(bucket.count, 1);
        let e = &bucket.examples[0].evidence;
        assert_eq!((e.signal, e.stride), ("strided_shape_path_to_transfer", Some(8)));
    }

    #[test]
    fn secondary_vtable_is_not_a_mutable_callback_without_a_write() {
        let owner = dispatch_owner(dispatch(24), "+24 bv64 R:ptr -> S1", LOCAL_TRANSFER);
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
        let owner = FunctionSummary { entry: Pc(0, 0x1000), indirect_sites: Some(vec![s]),
            regular_accesses: vec![RegularAccess { write: false, bits: 64, place: ReturnPlace {
                root: PlaceRoot::LoadedThrough, base: 0, register: 0, offset: 0, stride: 0, word: 0, loaded_bits: 0,
                through: Some(PlaceCell { root: PlaceRoot::Constant, base: 0x4000, register: 0, offset: 8,
                    step: 0, word: 0, bits: 64, loaded_bits: 0, repeated: true }), inner: Vec::new(), bounds: None,
            } }], ..Default::default() };
        let writer = FunctionSummary { entry: Pc(0, 0x2000), accesses: vec![Access {
            base: 0x4000, width: 64, address_bits: 64, arithmetic: "native".into(), write: true, ..Default::default()
        }], ..Default::default() };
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
        let index = Index { functions: vec![FunctionSummary { entry: Pc(0, 0x1000),
            indirect_sites: Some(vec![blocked, unrelated]), unknown_sites: UnknownSites { read: vec![
                CauseSite { block: 0, op: None, cause: UnknownCause::LoadDepthLimit, source: Some(Pc(0, 0x1030)) },
            ], ..Default::default() }, ..Default::default() }], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Local as usize].examples[0].evidence.signal, "load_depth_limit");
        assert_eq!(result.buckets[Bucket::Opaque as usize].examples[0].site_pc, Some(Pc(0, 0x1040)));
    }

    #[test]
    fn indirect_analysis_limit_blocks_only_the_jump_at_its_exact_pc() {
        let jump = |source| IndirectRecord { source: Some(source), kind: SiteKind::IndirectJump,
            ..site(SiteOrigin::Unclassified) };
        let note = "IndirectAnalysisLimit at 1:0x1030";
        let index = Index { functions: vec![FunctionSummary { entry: Pc(1, 0x1000),
            indirect_sites: Some(vec![jump(Pc(1, 0x1030)), jump(Pc(1, 0x10300)), jump(Pc(0, 0x1030))]),
            diagnostics: vec![note.into()], ..Default::default() }], ..Default::default() };
        let result = report(&index, 5);
        let local = &result.buckets[Bucket::Local as usize];
        assert_eq!(local.count, 1);
        assert_eq!(local.examples[0].site_pc, Some(Pc(1, 0x1030)));
        assert_eq!(local.examples[0].evidence.signal, note);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 2);
    }

    #[test]
    fn displayed_callee_blocker_is_independent_of_call_order() {
        let marked = |entry| FunctionSummary { entry: Pc(0, entry), unmodeled: true, unmodeled_here: true, ..Default::default() };
        let mut index = Index { functions: vec![FunctionSummary { entry: Pc(0, 0x1000),
            calls: vec![call(0x3000, 0x1010, Vec::new()), call(0x2000, 0x1020, Vec::new())],
            indirect_sites: Some(vec![dispatch(0)]), ..Default::default() }, marked(0x2000), marked(0x3000)],
            ..Default::default() };
        for _ in 0..2 {
            let result = report(&index, 5);
            let e = &result.buckets[Bucket::Local as usize].examples[0].evidence;
            assert_eq!((e.function, e.pc), (Some(Pc(0, 0x2000)), Some(Pc(0, 0x1020))));
            index.functions[0].calls.reverse();
        }
    }

    #[test]
    fn later_unmodeled_callee_does_not_block_an_earlier_open_call() {
        let early = dispatch(0);
        let mut late = early.clone();
        late.source = Some(Pc(0, 0x1050));
        let index = Index { functions: vec![FunctionSummary { entry: Pc(0, 0x1000),
            calls: vec![call(0x2000, 0x1040, Vec::new())], indirect_sites: Some(vec![early, late]), ..Default::default()
        }, FunctionSummary { entry: Pc(0, 0x2000), unmodeled: true, unmodeled_here: true, ..Default::default() }],
            ..Default::default() };
        let result = report(&index, 5);
        let local = &result.buckets[Bucket::Local as usize].examples;
        assert_eq!(local.len(), 1);
        assert_eq!((local[0].site_pc, local[0].evidence.pc), (Some(Pc(0, 0x1050)), Some(Pc(0, 0x1040))));
        assert_eq!(result.buckets[Bucket::Opaque as usize].examples[0].site_pc, Some(Pc(0, 0x1030)));
    }

    #[test]
    fn strided_write_template_does_not_match_fixed_dispatch_cell() {
        let mut owner = dispatch_owner(dispatch(0), "+0 bv64 R:ptr -> S1", LOCAL_TRANSFER);
        let shape = |write| format!("S1 {{ +16 bv64 R:code {LOCAL_TRANSFER}; {write}; }}");
        owner.shapes[1] = shape("stride +8*value +16 bv64 W:code [native] [1..3]");
        let mut index = Index { functions: vec![owner], ..Default::default() };
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Mutable as usize].count, 0);
        assert_eq!(result.buckets[Bucket::Opaque as usize].count, 1);
        index.functions[0].shapes[1] = shape("+16 bv64 W:code");
        let result = report(&index, 5);
        assert_eq!(result.buckets[Bucket::Mutable as usize].examples[0].evidence.signal, "callback_field_in_site_shape");
    }

    #[test]
    fn permuting_body_diagnostics_keeps_the_same_rendered_blocker() -> io::Result<()> {
        let mut index = Index { functions: vec![FunctionSummary { entry: Pc(0, 0x1000),
            indirect_sites: Some(vec![dispatch(0)]),
            diagnostics: vec!["IndirectLimit at 0x1008".into(), "BlockLimit at 0x1010".into()], ..Default::default()
        }], ..Default::default() };
        for json in [false, true] {
            let mut first = Vec::new();
            let mut second = Vec::new();
            write(&index, 5, json, &mut first)?;
            index.functions[0].diagnostics.reverse();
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
        let mk = |entry, s| FunctionSummary { entry, indirect_sites: Some(vec![s]), ..Default::default() };
        let mut index = Index { functions: vec![
            mk(Pc(0, 0x2000), opaque.clone()), mk(Pc(1, 0x1000), caller),
            mk(Pc(0, 0x1010), parent), mk(Pc(0, 0x1020), container), mk(Pc(0, 0x1030), cross),
            mk(Pc(0, 0x1040), mutable), mk(Pc(0, 0x1050), local), mk(Pc(2, 0x1060), opaque),
        ], ..Default::default() };
        index.functions[1].caller_arguments.push(argument(1));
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
    fn bounded_indexed_shape_must_end_in_the_queried_transfer_not_a_nearby_callback() {
        let mut indexed = site(SiteOrigin::TableRun);
        indexed.source = Some(Pc(0, 0x1030));
        let mut adjacent = indexed.clone();
        adjacent.source = Some(Pc(0, 0x1040));
        let row = FunctionSummary {
            entry: Pc(0, 0x1000), input_types: BTreeMap::from([(1, "ptr -> S0".into())]),
            shapes: vec!["S0 { stride -8*value +16 bv64 R:ptr -> S1 [native] [0..3]; }".into(),
                format!("S1 {{ +0 bv64 R:code {LOCAL_TRANSFER}; }}")],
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
