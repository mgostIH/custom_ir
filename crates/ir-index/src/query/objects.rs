//! Secondary indexes over validated rows. No image, lifter, or query-supplied
//! files are needed. Ordinals refer to this immutable session's own snapshot.
use super::{Direction, FnName, Names, QueryOptions, Selector, field_offset, globals};
use crate::{CallArgValue, CallEdge, FieldGuard, FieldType, PublishedSummary, Index, ParamField, Pc, display::Offset};
use ir_analysis::codeptr::flow::Stamp;
use serde::Serialize;
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

mod live;
mod touches;
#[cfg(test)]
mod tests;

const SCOPE: &str = "Observed static sites, not exhaustive. Table membership and parameter bindings are conditional, not object identity. A matching selector witnesses a route, not execution. Retypd shapes are capabilities, not C declarations.";
const MAX_JOIN: usize = 1 << 20;

#[derive(Default)]
pub(crate) struct Atlas {
    rows: BTreeMap<Pc, usize>,
    incoming: BTreeMap<Pc, Vec<(usize, CallRef)>>,
    methods: BTreeMap<u64, Vec<(u16, Pc)>>,
    tails: Vec<Vec<(Pc, Option<Pc>)>>,
    truncated: bool,
    stamps: BTreeMap<u64, BTreeSet<Installation>>,
    installed: BTreeMap<Pc, BTreeSet<Installation>>,
    globals: Vec<Global>,
    groups: BTreeMap<u64, Vec<usize>>,
    spans: Vec<(u64, u128, usize)>,
    touches: BTreeMap<u64, Vec<(Pc, Option<Pc>, u16)>>,
}

#[derive(Clone, Copy)]
enum CallRef { Edge(usize), Indirect(usize) }

#[derive(Clone, Copy, PartialEq)]
enum Subject { Function(Pc), Object(Selector) }

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Installation {
    owner: Pc,
    evidence: &'static str,
    stamp: Stamp,
}

#[derive(Default)]
struct Global {
    base: u64,
    cell: bool,
    fields: BTreeMap<i128, Vec<Hit>>,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct CellStorage { address: u64, width: u16 }

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Hit {
    offset: i128,
    root: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    cell: Option<CellStorage>,
    width: u16,
    write: bool,
    function: Pc,
    source: Option<Pc>,
    provenance: &'static str,
    register: Option<u16>,
    site: Option<(u32, u32)>,
    type_hint: Option<FieldType>,
    guarded: bool,
    stride: i64,
    #[serde(skip_serializing_if = "crate::native")]
    arithmetic: crate::AddressArithmetic,
    #[serde(skip)]
    input: Option<(Pc, u16)>,
    #[serde(skip)]
    address: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dispatcher: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    binding: Option<(Pc, Option<Pc>)>,
    // Ordinals retain the exact observation and call, even when multiple
    // observations share a PC. They are internal to the retained snapshot.
    #[serde(skip)]
    field: Option<usize>,
    #[serde(skip)]
    route: Option<usize>,
    #[serde(skip)]
    tail: Option<usize>,
}

impl Atlas {
    fn stamp(&mut self, owner: Pc, evidence: &'static str, stamp: Stamp) {
        let installation = Installation { owner, evidence, stamp };
        self.installed.entry(owner).or_default().insert(installation);
        self.stamps.entry(stamp.table).or_default().insert(installation);
    }

    pub(crate) fn build(index: &Index) -> Result<Self, String> {
        let mut a = Self::default();
        let mut calls = BTreeMap::new();
        for (link, _) in &index.header.semantic_contract.linked_factories {
            a.stamp(link.binding, "linked-factory", link.stamp);
        }
        for (i, f) in index.functions.iter().enumerate() {
            a.rows.insert(f.entry, i);
            a.truncated |= f.local().param_fields_truncated || f.joined().method_slots_truncated || f.delegation_truncated() || f.local().field_deps_truncated;
            for (j, edge) in f.joined().calls.iter().enumerate().filter(|(_, e)| e.kind.is_call()) {
                a.incoming.entry(edge.target).or_default().push((i, CallRef::Edge(j)));
                if edge.kind.is_direct() {
                    // A delegated placement has a PC, not an edge ordinal.
                    // Conflicting tuples at that identity cannot certify it.
                    calls.entry((f.entry, edge.source, edge.target)).and_modify(|prior: &mut Option<usize>| {
                        if prior.is_some_and(|k| f.joined().calls[k].args != edge.args) { *prior = None; }
                    }).or_insert(Some(j));
                }
            }
            for &stamp in &f.joined().receiver_stamps { a.stamp(f.entry, "receiver-store", stamp); }
            for (j, site) in f.joined().indirect_sites.iter().flatten().enumerate() {
                for link in &site.evidence.linked_exports { a.stamp(link.binding, "linked-export", link.stamp); }
                if matches!(site.kind, crate::SiteKind::ComputedCall | crate::SiteKind::TrampolineCall) {
                    for &target in &site.targets {
                        a.incoming.entry(target).or_default().push((i, CallRef::Indirect(j)));
                    }
                }
            }
            for access in &f.local().accesses {
                if let Some(at) = access.direct_addr() {
                    a.touches.entry(at).or_default().push((f.entry, access.source, access.width));
                }
            }
        }
        let slots = index.slot_inventory();
        Index::validate_slots(&slots, Index::slot_word_bytes(&index.header))?;
        for (base, slot, target) in slots {
            a.methods.entry(base).or_default().push((slot, target));
        }
        for flow in index.exports.iter().flat_map(|e| &e.symbols).filter_map(|s| s.summary.as_ref()?.flow.as_ref()) {
            for &stamp in &flow.stamps { a.stamp(flow.entry, "export-flow", stamp); }
        }
        for layout in globals::synthesize(index)? {
            if layout.fields.is_empty() || layout.cell_coverage != globals::Coverage::Mapped { continue; }
            let id = a.globals.len();
            let mut group = Global { base: layout.base, cell: layout.cell.is_some(), fields: BTreeMap::new() };
            let storage = layout.cell.map(|cell| CellStorage { address: cell.0, width: cell.1 });
            if let Some(cell) = layout.cell {
                let bytes = cell.storage();
                a.groups.entry(bytes.start as u64).or_default().push(id);
                a.spans.push((bytes.start as u64, bytes.end, id));
            } else {
                for &anchor in &layout.anchors { a.groups.entry(anchor).or_default().push(id); }
                for range in layout.direct_bytes.iter().cloned().chain(layout.extent.map(|e| e.bytes())) {
                    a.spans.push((range.start as u64, range.end, id));
                }
            }
            for (&field, observations) in &layout.fields {
                let offset = field_offset(&layout, field, layout.base);
                for site in observations {
                    let access = site.access;
                    let mut hit = Hit { offset, root: if access.cell { "pointee" } else { "global" },
                        cell: storage,
                        width: field.width, write: access.write, function: site.function.entry, source: access.source,
                        provenance: "direct", register: None, site: access.site, type_hint: access.type_hint, guarded: access.guarded,
                        stride: field.stride, arithmetic: site.field_coordinate().arithmetic(), input: None, address: access.direct_addr(),
                        dispatcher: None, binding: None, field: None, route: None, tail: None };
                    if let Some(via) = site.via_call {
                        // A placement alone never makes the caller a reader or
                        // writer. Keep the actual operation and its binding.
                        hit.function = via.leaf;
                        hit.source = via.leaf_source;
                        hit.site = Some(via.leaf_site);
                        hit.binding = Some((site.function.entry, access.source));
                        if !via.tail.is_empty() {
                            hit.tail = Some(a.tails.len());
                            let mut path = Vec::with_capacity(via.tail.len() + 1);
                            path.push((via.callee, access.source));
                            path.extend(via.tail.iter().map(|&(target, _, source)| (target, source)));
                            a.tails.push(path);
                        }
                        if let Some((register, _)) = via.leaf_field {
                            let Some(leaf) = a.row(index,via.leaf) else { continue };
                            let Some(n) = leaf.leaf_certificate(via) else { continue };
                            let p = &leaf.local().param_fields[n];
                            hit.register = Some(register);
                            hit.field = Some(n);
                            hit.type_hint = p.type_hint.or(hit.type_hint);
                            let (owner, source) = via.tail.last().map_or((site.function.entry, access.source), |&(_, _, source)| {
                                let owner = via.tail.iter().rev().nth(1).map_or(via.callee, |h| h.0);
                                (owner, source)
                            });
                            if let Some(source) = source && let Some(&Some(j)) = calls.get(&(owner, source, via.leaf))
                                && let Some(caller) = a.row(index, owner) {
                                match route(p, &caller.joined().calls[j]) {
                                    Route::Excluded => continue,
                                    Route::Matched => group.fields.entry(offset).or_default().push(hit.routed(owner, source, j)),
                                    Route::Unknown => {}
                                }
                            }
                        }
                    }
                    group.fields.entry(offset).or_default().push(hit);
                }
            }
            a.globals.push(group);
        }
        a.spans.sort_unstable();
        a.spans.dedup();
        Ok(a)
    }

    fn row<'a>(&self, index: &'a Index, entry: Pc) -> Option<&'a PublishedSummary> {
        Some(&index.functions[*self.rows.get(&entry)?])
    }
}

fn argument(edge: &CallEdge, reg: u16) -> Option<CallArgValue> {
    edge.args.iter().find(|a| a.register == reg).map(|a| a.value)
}

enum Route { Matched, Excluded, Unknown }

fn route(p: &ParamField, edge: &CallEdge) -> Route {
    if !edge.kind.is_direct() || p.guards.is_empty() { return Route::Unknown; }
    let mut result = Route::Matched;
    for test in &p.guards {
        let Some(CallArgValue::Const { v }) = argument(edge, test.register) else { result = Route::Unknown; continue };
        let mask = u64::MAX >> (64 - test.width);
        if (v & mask == test.value) != test.equal { return Route::Excluded; }
    }
    result
}

impl Hit {
    fn routed(self, caller: Pc, source: Pc, edge: usize) -> Self {
        Self { function: caller, source: Some(source), dispatcher: Some(self.function),
            provenance: "via-dispatcher", route: Some(edge), ..self }
    }
}

#[derive(Default)]
struct View {
    global_base: Option<u64>,
    fields: BTreeSet<Hit>,
    stamps: BTreeSet<Installation>,
    inputs: BTreeSet<(Pc, u16)>,
    methods: BTreeSet<(u64, u16, Pc)>,
    selected_table: Option<u64>,
    probe_bindings: BTreeMap<(u64, i64), BTreeSet<live::Binding>>,
    work: usize,
}

impl View {
    fn bind(&mut self, input: (Pc, u16), table: u64, offset: i64, installation: Option<(Pc, Pc)>) {
        self.probe_bindings.entry((table, offset)).or_default().insert(live::Binding {
            input, table, vptr_offset: offset, installation,
        });
    }

    fn charge(&mut self) -> Result<(), String> {
        self.work += 1;
        if self.work > MAX_JOIN { Err("field join exceeds witness budget; narrow the selector".into()) } else { Ok(()) }
    }
}

struct Lookup<'a, 'b> {
    index: &'a Index,
    names: &'b Names<'a>,
    atlas: &'b Atlas,
}

impl<'a> Lookup<'a, '_> {
    fn label(&self, pc: Pc) -> String { FnName(self.names, self.atlas.row(self.index, pc), pc).to_string() }

    fn function(&self, value: &str) -> Result<Pc, String> {
        // A qualifier or :rN selects the function namespace, even for
        // digit-leading symbols that look like an address or coordinate.
        let exact = self.index.matching_functions(self.names, value, super::NameTier::Exact);
        if exact.len() == 1 { return Ok(*exact.first().expect("unique match")); }
        if !exact.is_empty() { return Err(format!("ambiguous function {value:?}: qualify with @PC/context")); }
        self.index.select_function(self.names, value, self.names.callee_view())
    }

    fn resolve(&self, name: &str) -> Result<Subject, String> {
        if let Some(name) = name.strip_prefix("fn:") { return self.function(name).map(Subject::Function); }
        if let Some(name) = name.strip_prefix("global:") {
            return self.index.select_global_point(self.names, name).map(Subject::Object);
        }
        let named = self.index.resolve_named_global(self.names, name)?;
        if !name.starts_with("0x") && !name.starts_with("0X") {
            let exact = self.index.matching_functions(self.names, name, super::NameTier::Exact);
            if !exact.is_empty() {
                if named.is_some() { return Err(format!("ambiguous {name:?}: use fn:{name} or global:{name}")); }
                if exact.len() == 1 { return Ok(Subject::Function(*exact.first().expect("single match"))); }
                return Err(format!("ambiguous function {name:?}: qualify with @PC/context"));
            }
        }
        if let Some(selector) = named { return Ok(Subject::Object(selector)); }
        if let Some(raw) = super::hex_address(name)
            && let at = self.index.reference_address(self.names, raw)?
            && !self.atlas.rows.keys().chain(self.atlas.incoming.keys()).any(|pc| pc.1 == at) {
            return Ok(Subject::Object(Selector::Address(at)));
        }
        self.index.select_function(self.names, name, self.names.callee_view()).map(Subject::Function)
    }

    fn subject(&self, value: &str, offset: Option<i128>, direction: Direction) -> Result<View, String> {
        let mut view = View::default();
        let mut tables = BTreeSet::new();
        let mut inputs = BTreeSet::new();
        let (name, register) = if let Some((name, r)) = value.rsplit_once(":r") && !r.is_empty() && r.bytes().all(|c| c.is_ascii_digit()) {
            (name, Some(r.parse::<u16>().map_err(|_| "invalid parameter register")?))
        } else { (value, None) };
        let subject = if register.is_some() {
            Subject::Function(self.function(name.strip_prefix("fn:").unwrap_or(name))?)
        } else { self.resolve(name)? };
        if let Subject::Function(entry) = subject {
            let f = self.atlas.row(self.index, entry).ok_or_else(|| format!("no indexed body for {entry}"))?;
            if let Some(reg) = register {
                if !f.local().inputs.contains(&reg) { return Err(format!("no input r{reg} at {entry}")); }
                inputs.insert((entry, reg));
                if self.names.abi.and_then(|a| a.args.first()).is_some_and(|r| r.0 == reg) {
                    for &(table, _) in &f.joined().method_slots { view.bind((entry, reg), table, 0, None); }
                }
                for s in &f.joined().receiver_stamps {
                    if !s.returned && s.register == reg { view.bind((entry, reg), s.table, s.offset, Some((s.writer, s.store))); }
                }
            } else {
                let stamps = self.atlas.installed.get(&entry);
                for s in stamps.into_iter().flatten() {
                    tables.insert(s.stamp.table);
                    view.stamps.insert(*s);
                }
                for &(table, _) in &f.joined().method_slots { tables.insert(table); }
                let mut receivers = BTreeSet::new();
                for p in &f.local().param_fields { receivers.insert(p.register); }
                for s in stamps.into_iter().flatten().filter(|s| !s.stamp.returned) { receivers.insert(s.stamp.register); }
                if receivers.is_empty() {
                    for edge in &f.joined().calls {
                        view.charge()?;
                        if !edge.kind.is_direct() { continue; }
                        let Some(callee) = self.atlas.row(self.index, edge.target) else { continue };
                        for arg in &edge.args {
                            if let CallArgValue::Param { reg, .. } = arg.value && f.local().inputs.contains(&reg) {
                                for p in &callee.local().param_fields {
                                    view.charge()?;
                                    if p.register == arg.register { receivers.insert(reg); break; }
                                }
                            }
                        }
                    }
                }
                if let Some(reg) = self.names.abi.and_then(|abi| abi.args.iter().find(|r| receivers.contains(&r.0)))
                    .map(|r| r.0).or_else(|| receivers.first().copied()) {
                    inputs.insert((entry, reg));
                }
            }
        } else if let Subject::Object(selector) = subject {
            let base = selector.start();
            if self.atlas.methods.contains_key(&base) || self.atlas.stamps.contains_key(&base) {
                tables.insert(base);
                view.selected_table = Some(base);
            } else {
                view.global_base = Some(base);
                self.global(selector, offset, &mut view)?;
            }
        }
        for table in tables {
            for s in self.atlas.stamps.get(&table).into_iter().flatten() {
                view.charge()?;
                view.stamps.insert(*s);
                if !s.stamp.returned && (view.selected_table == Some(table) || s.stamp.offset == 0 || subject == Subject::Function(s.owner)) {
                    let input = (s.owner, s.stamp.register);
                    if inputs.insert(input) {
                        // Sibling installations describe static layout, not
                        // additional receiver bindings for the live selector.
                        view.stamps.extend(self.atlas.installed.get(&s.owner).into_iter().flatten().copied());
                    }
                    view.bind(input, table, s.stamp.offset, Some((s.stamp.writer, s.stamp.store)));
                }
            }
            if let Some(reg) = self.names.abi.and_then(|abi| abi.args.first()) {
                for &(slot, method) in self.atlas.methods.get(&table).into_iter().flatten() {
                    view.charge()?;
                    // Storage of a vptr does not adjust the call receiver.
                    inputs.insert((method, reg.0));
                    view.methods.insert((table, slot, method));
                    view.bind((method, reg.0), table, 0, None);
                }
            }
        }
        for (owner, reg) in inputs {
            let Some(f) = self.atlas.row(self.index, owner) else { continue };
            view.inputs.insert((owner, reg));
            for (n, p) in f.local().param_fields.iter().enumerate() {
                view.charge()?;
                if p.register != reg { continue; }
                let relative = i128::from(p.offset);
                if offset.is_some_and(|o| o != relative) || !direction.accepts(p.write) { continue; }
                let hit = parameter(owner, p, n, relative);
                view.fields.insert(hit);
                if p.guards.is_empty() { continue; }
                for &(i, call) in self.atlas.incoming.get(&owner).into_iter().flatten() {
                    view.charge()?;
                    let CallRef::Edge(j) = call else { continue };
                    let caller = &self.index.functions[i];
                    let e = &caller.joined().calls[j];
                    if matches!(route(p, e), Route::Matched) { view.fields.insert(hit.routed(caller.entry, e.source, j)); }
                }
            }
            // A method can pass its receiver to an out-of-line accessor.
            // Restrict attribution to this exact caller and argument tuple.
            let Some(abi) = self.names.abi else { continue };
            for (j, edge) in f.joined().calls.iter().enumerate() {
                view.charge()?;
                if !edge.kind.is_direct() { continue; }
                let Some(callee) = self.atlas.row(self.index, edge.target) else { continue };
                for arg in &edge.args {
                    let CallArgValue::Param { reg: source, off, arithmetic } = arg.value else { continue };
                    if source != reg { continue; }
                    let base = ir_analysis::effects::Place { base: ir_analysis::effects::RegionBase::Register(ir_core::ast::RegId(source)),
                        offset: off, arithmetic, width: abi.pointer_width, stride: None };
                    for (n, p) in callee.local().param_fields.iter().enumerate() {
                        view.charge()?;
                        if p.register != arg.register { continue; }
                        let route = route(p, edge);
                        if matches!(route, Route::Excluded) { continue; }
                        let Some((relative, form)) = base.project_field_form(p.arithmetic, p.offset) else { continue };
                        let mut hit = parameter(callee.entry, p, n, relative.into());
                        hit.input = Some((owner, reg));
                        hit.arithmetic = form;
                        hit.binding = Some((owner, Some(edge.source)));
                        view.fields.insert(hit);
                        if matches!(route, Route::Matched) { view.fields.insert(hit.routed(owner, edge.source, j)); }
                    }
                }
            }
        }
        if let Some(abi) = self.names.abi && !view.stamps.is_empty() {
            let stores: BTreeSet<_> = view.fields.iter().filter(|h| h.write)
                .filter_map(|h| Some((h.function, h.source?, h.offset))).collect();
            for s in &view.stamps {
                let stamp = s.stamp;
                if s.evidence != "receiver-store" || !view.inputs.contains(&(s.owner, stamp.register)) { continue; }
                if stores.contains(&(stamp.writer, stamp.store, i128::from(stamp.offset))) { continue; }
                let width = abi.pointer_displacement.word_width(abi.pointer_width).bits();
                view.fields.insert(Hit { offset: stamp.offset.into(), root: "receiver", cell: None, width,
                    write: true, function: stamp.writer, source: Some(stamp.store), provenance: "direct", register: Some(stamp.register),
                    site: None, type_hint: None, guarded: stamp.stack_frame, stride: 0, dispatcher: None, binding: None,
                    arithmetic: Default::default(), input: Some((s.owner, stamp.register)), address: None, field: None, route: None, tail: None });
            }
        }
        view.fields.retain(|h| direction.accepts(h.write) && offset.is_none_or(|o| h.offset == o));
        Ok(view)
    }

    fn global(&self, selector: Selector, offset: Option<i128>, view: &mut View) -> Result<(), String> {
        let range = selector.bytes(&self.index.header.semantic_contract.memory_regions);
        if range.is_empty() { return Ok(()); }
        let mut groups = BTreeSet::new();
        for (_, ids) in self.atlas.groups.range(selector.start()..).take_while(|(k, _)| u128::from(**k) < range.end) {
            for &id in ids { view.charge()?; groups.insert(id); }
        }
        for &(start, end, id) in &self.atlas.spans {
            view.charge()?;
            if u128::from(start) >= range.end { break; }
            if range.start < end { groups.insert(id); }
        }
        for id in groups {
            let group = &self.atlas.globals[id];
            if let Selector::Human(_, kind) = selector && group.cell != (kind == super::ObjectKind::Cell) { continue; }
            let bias = i128::from(group.base) - i128::from(selector.start());
            for (&at, hits) in &group.fields {
                view.charge()?;
                if offset.is_some_and(|o| (if group.cell { at } else { at + bias }) != o) { continue; }
                for &hit in hits {
                    view.charge()?;
                    let offset = if hit.root == "pointee" { at } else { at + bias };
                    view.fields.insert(Hit { offset, ..hit });
                }
            }
        }
        Ok(())
    }
}

fn parameter(function: Pc, p: &ParamField, field: usize, offset: i128) -> Hit {
    Hit { offset, root: "receiver", cell: None, width: p.width, write: p.write, function, source: p.source,
        provenance: "direct", register: Some(p.register), site: Some(p.site), type_hint: p.type_hint,
        guarded: p.guarded, stride: 0, arithmetic: p.arithmetic, input: Some((function, p.register)),
        address: None, dispatcher: None, binding: None, field: Some(field), route: None, tail: None }
}

#[derive(Serialize)]
struct AccessRow<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    effect: Option<crate::Mutation>,
    #[serde(skip_serializing_if = "Option::is_none")]
    may_wrap: Option<bool>,
    #[serde(flatten)]
    hit: Hit,
    label: String,
    guards: &'a [FieldGuard],
    #[serde(skip_serializing_if = "Option::is_none")]
    register_name: Option<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    guard_text: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    selector_text: Vec<String>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    selector_constants: Vec<(u16, u64)>,
}

impl Lookup<'_, '_> {
    fn access(&self, hit: Hit) -> AccessRow<'_> {
        let owner = hit.dispatcher.unwrap_or(hit.function);
        let guards = self.atlas.row(self.index, owner).and_then(|f| f.local().param_fields.get(hit.field?))
            .map_or(&[][..], |p| p.guards.as_slice());
        let mut selector_constants = Vec::new();
        if let Some(j) = hit.route && let Some(f) = self.atlas.row(self.index, hit.function) {
            let edge = &f.joined().calls[j];
            for arg in &edge.args {
                if guards.iter().any(|g| g.register == arg.register) && let CallArgValue::Const { v } = arg.value {
                    selector_constants.push((arg.register, v));
                }
            }
        }
        let register_name = hit.register.map(|reg| self.names.register(reg).to_string());
        let guard_text = guards.iter().map(|g| format!("{}:{}{}{:#x}", self.names.register(g.register), g.width,
            if g.equal { "==" } else { "!=" }, g.value)).collect();
        let selector_text = selector_constants.iter().map(|&(reg, value)| format!("{}={value:#x}", self.names.register(reg))).collect();
        let effect = self.atlas.row(self.index,owner).and_then(|row| {
            let site = hit.site.filter(|_| hit.write)?;
            row.local().field_deps.iter().find(|d| d.write.geometry(row.local()).is_some_and(|(s,..)| s == site)).map(|d| d.effect)
        });
        AccessRow { effect, may_wrap: effect.map(crate::Mutation::may_wrap), hit, label: self.label(hit.function), guards,
            register_name, guard_text, selector_text, selector_constants }
    }
}

impl AccessRow<'_> {
    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        let h = self.hit;
        write!(out, "  {} {} {}b {} {} {}", h.root, Offset(h.offset), h.width,
            if h.write { "write" } else { "read" }, h.provenance, self.label)?;
        if let Some(effect) = self.effect { write!(out, " {effect:?} may_wrap={}",effect.may_wrap())?; }
        if let Some(cell) = h.cell { write!(out, " cell={:#x}:{}b", cell.address, cell.width)?; }
        if let Some(site) = h.source { write!(out, " at {site}")?; }
        if let Some(reg) = &self.register_name { write!(out, " {reg}")?; }
        if let Some(ty) = h.type_hint { write!(out, " Retypd:{}", ty.label())?; }
        if h.stride != 0 { write!(out, " stride={}", h.stride)?; }
        if let crate::AddressArithmetic::SignExtended { word, outer_offset } = h.arithmetic {
            write!(out, " arithmetic=sext_word:{}:{outer_offset}", word.bits())?;
        }
        if h.guarded { write!(out, " guarded")?; }
        if let Some((caller, site)) = h.binding {
            write!(out, " bound-by={caller}")?;
            if let Some(site) = site { write!(out, "@{site}")?; }
        }
        if let Some(dispatcher) = h.dispatcher { write!(out, " dispatcher={dispatcher}")?; }
        for guard in &self.guard_text { write!(out, " if {guard}")?; }
        for selector in &self.selector_text { write!(out, " {selector}")?; }
        writeln!(out)
    }
}

#[derive(Serialize)]
struct Shape {
    owner: Pc,
    register: u16,
    register_name: String,
    input: String,
    shape: String,
}

type FieldKey = (i128, &'static str, Option<CellStorage>, u16, i64, crate::AddressArithmetic);

impl Hit {
    fn key(self) -> FieldKey { (self.offset, self.root, self.cell, self.width, self.stride, self.arithmetic) }
}

#[derive(Serialize)]
struct Field<'a> {
    offset: i128,
    root: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    cell: Option<CellStorage>,
    width: u16,
    stride: i64,
    #[serde(skip_serializing_if = "crate::native")]
    arithmetic: crate::AddressArithmetic,
    type_hints: BTreeSet<FieldType>,
    readers: Vec<AccessRow<'a>>,
    writers: Vec<AccessRow<'a>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    runtime: Option<Box<live::Activity>>,
}

impl Lookup<'_, '_> {
    fn layout(&self, selector: &str, view: &View, options: QueryOptions<'_>, out: &mut impl Write) -> io::Result<()> {
        let shapes: Vec<_> = view.inputs.iter().filter_map(|&(owner, register)| {
            let f = self.atlas.row(self.index, owner)?;
            let input = f.local().input_types.get(&register)?;
            let id = input.shape?;
            let shape = f.local().shapes.get(id.0 as usize)?.display(id).to_string();
            Some(Shape { owner, register, register_name: self.names.register(register).to_string(), input: input.to_string(), shape })
        }).collect();
        let mut fields = BTreeMap::new();
        for &hit in &view.fields {
            let field = fields.entry(hit.key()).or_insert_with(|| Field { offset: hit.offset, root: hit.root, cell: hit.cell, width: hit.width,
                stride: hit.stride, arithmetic: hit.arithmetic, type_hints: BTreeSet::new(), readers: Vec::new(), writers: Vec::new(), runtime: None });
            field.type_hints.extend(hit.type_hint);
            let top = if hit.write { &mut field.writers } else { &mut field.readers };
            if top.iter().filter(|r| r.hit.provenance == hit.provenance).count() < 5
                && !top.iter().any(|r| r.hit.function == hit.function && r.hit.provenance == hit.provenance) {
                top.push(self.access(hit));
            }
        }
        let runtime = options.trace.map(|trace| live::annotate(self, view, trace, &mut fields)).transpose()?;
        if options.json {
            #[derive(Serialize)]
            struct Layout<'a> {
                query: &'static str, selector: &'a str, scope: &'static str,
                truncated: bool, installations: Vec<NamedInstallation<'a>>, methods: &'a BTreeSet<(u64, u16, Pc)>,
                retypd: Vec<Shape>, fields: Vec<Field<'a>>,
                #[serde(skip_serializing_if = "Option::is_none")]
                runtime: Option<live::Scope>,
            }
            #[derive(Serialize)]
            struct NamedInstallation<'a> {
                #[serde(flatten)] installation: &'a Installation,
                register_name: String,
            }
            let installations = view.stamps.iter().map(|installation| NamedInstallation {
                installation, register_name: self.names.register(installation.stamp.register).to_string(),
            }).collect();
            crate::display::write_address_json(out, &Layout { query: "layout", selector, scope: SCOPE, installations,
                truncated: self.atlas.truncated, methods: &view.methods, retypd: shapes, fields: fields.into_values().collect(),
                runtime })?;
            return writeln!(out);
        }
        writeln!(out, "Layout {selector}\n{SCOPE}")?;
        if let Some(runtime) = runtime {
            writeln!(out, "observed-runtime: {} (truncated={}, unbound_vptr_samples={})",
                runtime.note, runtime.truncated, runtime.unbound_vptr_samples)?;
        }
        if self.atlas.truncated { writeln!(out, "Image field or slot inventory truncated")?; }
        for s in &view.stamps {
            let stamp = s.stamp;
            writeln!(out, "  {} {} {}{}{} table={:#x} writer={} store={} (conditional)", s.evidence,
                s.owner, if stamp.returned { "return " } else { "" }, self.names.register(stamp.register),
                Offset(i128::from(stamp.offset)), stamp.table, stamp.writer, stamp.store)?;
        }
        for &(table, slot, method) in &view.methods {
            writeln!(out, "  table={table:#x} slot={slot} method={}", self.label(method))?;
        }
        for s in shapes { writeln!(out, "  Retypd {} {} {}: {}", s.owner, s.register_name, s.input, s.shape)?; }
        for field in fields.into_values() {
            for row in field.readers.iter().chain(&field.writers) { row.text(out)?; }
            if let Some(activity) = field.runtime {
                write!(out, "  observed-runtime {} {} {}b: ", field.root, Offset(field.offset), field.width)?;
                crate::display::write_address_json(out, &activity)?;
                writeln!(out)?;
            }
        }
        Ok(())
    }
}

pub(super) fn render<'a>(index: &'a Index, names: &Names<'a>, option: &str, selector: &str,
    options: QueryOptions<'_>, out: &mut impl Write) -> Result<(), String> {
    let built;
    let atlas = if let Some(atlas) = options.atlas { atlas } else {
        built = Atlas::build(index)?;
        &built
    };
    let lookup = Lookup { index, names, atlas };
    if option == "--touches" { return touches::render(&lookup, selector, options, out); }
    if option == "--layout" {
        let view = lookup.subject(selector, None, Direction::Any)?;
        return lookup.layout(selector, &view, options, out).map_err(|e| e.to_string());
    }
    let view = lookup.subject(selector, options.witnesses.offset, options.witnesses.direction)?;
    let write = || -> io::Result<()> {
        if options.json {
            write!(out, "{{\"query\":\"field-accesses\",\"selector\":")?;
            serde_json::to_writer(&mut *out, selector)?;
            write!(out, ",\"scope\":")?;
            serde_json::to_writer(&mut *out, SCOPE)?;
            write!(out, ",\"truncated\":{},\"accesses\":[", atlas.truncated)?;
        } else {
            writeln!(out, "Field accesses {selector} sites={}\n{SCOPE}", view.fields.len())?;
            if atlas.truncated { writeln!(out, "Image field or slot inventory truncated")?; }
        }
        for (i, hit) in view.fields.into_iter().enumerate() {
            let row = lookup.access(hit);
            if options.json {
                if i != 0 { write!(out, ",")?; }
                crate::display::write_address_json(out, &row)?;
            } else { row.text(out)?; }
        }
        if options.json { writeln!(out, "]}}")?; }
        Ok(())
    };
    write().map_err(|e| e.to_string())
}
