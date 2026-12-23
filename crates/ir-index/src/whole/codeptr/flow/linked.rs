//! The imported table and witness must move together. Only a separate
//! declaration-backed certificate can justify non-escape across a call.
use super::*;
use crate::{DispatchTable, ExportLane, LinkedStamp, Pc, whole::Products};
use ir_analysis::codeptr::flow::{Block, ExportFlow, Stamp};
use ir_analysis::effects::{ExportSummary, Placement};

#[derive(Default)]
pub(in crate::whole) struct Transport<'a> {
    pub all_image_roots: bool,
    pub data_ranges: &'a [(u64,u64)],
    pub object_bases: Option<&'a BTreeSet<u64>>,
    pub observed_vptr_stability: Option<&'a BTreeSet<Address>>,
    pub initial_thunk: Option<&'a (dyn Fn(Address) -> Option<Address> + Sync)>,
    pub evaluations: Option<&'a ir_analysis::codeptr::Evaluations<'a>>,
    pub excluded_copies: writers::Exclusions,
    pub imports: Option<&'a BTreeMap<Address, (ExportSummary, Vec<Placement>)>>,
    pub sources: Option<&'a BTreeMap<Address, String>>,
    pub entries: Option<&'a BTreeMap<Address, Address>>,
    pub methods: &'a [(Address, ExportSummary)],
    pub tables: Option<&'a BTreeMap<u64, DispatchTable>>,
    pub products: Option<&'a mut Products>,
    pub facts: fresh::Facts,
    pub links: Bindings<'a>,
    pub attempts: Option<&'a mut preservation::Ledger>,
}

#[derive(Default)]
pub(in crate::whole) struct Bindings<'a> {
    pub frame_trial: Option<&'a preservation::TrialState<'a>>,
    pub stamps: BTreeMap<Address, Vec<LinkedStamp>>,
    pub local: BTreeMap<Address, crate::InstalledProducer>,
    pub retiring: BTreeSet<Address>,
    /// Direct calls name the local binding, virtual words the placed entry.
    pub methods: BTreeMap<Address, Vec<&'a ExportSummary>>,
    pub installed: BTreeMap<Address, crate::InstalledProducer>,
    /// Bound, modeled, non-retiring linked imports eligible for post-capture crossings, mapped to placed entries.
    pub captured_helpers: BTreeMap<Address, Address>,
    pub effects: Option<&'a BTreeMap<Address,(ExportSummary,Vec<Placement>)>>,
    pub tables: Option<&'a BTreeMap<u64, DispatchTable>>,
    pub factories: BTreeMap<Address, ir_analysis::codeptr::flow::fresh::ObjectState>,
    pub fresh_stamps: BTreeMap<(Address, i64), LinkedStamp>,
}

impl<'a> Transport<'a> {
    pub(super) fn bind(&self, abi: &Abi<'_>) -> Bindings<'a> {
        let mut bindings = Bindings { tables:self.tables, effects:self.imports, ..Default::default() };
        for (placed, summary) in self.methods {
            if summary.may_retire() { bindings.retiring.insert(*placed); }
            bindings.methods.entry(*placed).or_default().push(summary);
        }
        for (&binding, (summary, places)) in self.imports.into_iter().flatten() {
            if summary.may_retire() { bindings.retiring.insert(binding); }
            let Some(p) = places.first() else { continue };
            if !self.sources.is_some_and(|sources| sources.contains_key(&binding)) { continue; }
            // Effects belong to the export, even when it publishes no flow
            // certificate. Different bound names can alias the same method.
            if let Some(entry) = self.entries.and_then(|m| m.get(&binding)).copied()
                .or_else(|| summary.flow.as_ref().map(|f| f.entry.into()))
                && (p.start..p.end).contains(&entry.pc) && let Some(pc) = p.window.checked_add(entry.pc - p.start) {
                let placed = Address { pc, ..entry };
                if summary.may_retire() { bindings.retiring.insert(placed); }
                bindings.methods.entry(placed).or_default().push(summary);
                if summary.captured_helper_eligible(abi, places) {
                    bindings.captured_helpers.insert(binding, placed);
                }
            }
            let (Some(tables), Some(flow)) = (self.tables, &summary.flow) else { continue };
            if flow.fresh.is_some() && summary.validate().is_err() { continue; }
            let binding_pc = Pc::from(binding);
            if flow.installed.is_some() {
                if !summary.uses_declared_contract() && summary.validate().is_ok()
                    && let Some(p) = crate::InstalledProducer::place(binding_pc,flow,*p,tables,abi) {
                    bindings.installed.insert(binding,p);
                }
                continue;
            }
            for &stamp in &flow.stamps {
                let Some((linked, lane)) = LinkedStamp::place(binding_pc, flow, stamp, *p, tables, abi) else { continue };
                match lane {
                    ExportLane::Ordinary => {
                        if !summary.uses_declared_contract() { bindings.stamps.entry(binding).or_default().push(linked); }
                    }
                    ExportLane::Fresh(origin) => {
                        let factory = bindings.factories.entry(binding).or_insert_with(|| ir_analysis::codeptr::flow::fresh::ObjectState {
                            origin, stamps: Vec::new(), binding: Some(binding), conditions: Default::default(),
                        });
                        factory.conditions.stack_frame |= stamp.stack_frame;
                        factory.conditions.open_call_preservation |= stamp.open_call_preservation;
                        factory.stamps.push((linked.stamp, None));
                        bindings.fresh_stamps.insert((binding, stamp.offset), linked);
                    }
                }
            }
        }
        bindings
    }
}

impl World<'_, '_, '_> {
    // Consume a stamp only after the normal backward walk has ruled out
    // later overlapping stores. Never re-use it as an intermediate object.
    pub(super) fn linked_stamp(&self, call: &Block, result: Option<RegId>, d: Demand, work: &mut Work) -> Option<bool> {
        if work.exporting || d.count != 1 || d.value.index.stride != 0 || d.requires_element() { return Some(false); }
        // A returned installation need not be fresh: it may be on any
        // argument, even through forwarding wrappers. The linked summary
        // has no must-alias certificate with which to replay those writes.
        if result.is_some() && d.possible_alias_write { return Some(false); }
        let Some(stamps) = call.callee.and_then(|a| self.links.stamps.get(&a)) else { return Some(false) };
        let Some(field) = d.value.offset.checked_add(d.fields[0]) else { return Some(false) };
        let mut matched = false;
        for &linked in stamps {
            let stamp = linked.stamp;
            let reg = RegId(stamp.register);
            let mut proof = d.proof;
            match result {
                Some(r) if stamp.returned && r == reg && stamp.offset == field => {}
                None if !stamp.returned => {
                    let Some(arg) = call.argument(reg) else { continue };
                    if arg.base != d.value.base || arg.index.stride != 0 || arg.offset.checked_add(stamp.offset) != Some(field) { continue; }
                    if call.arguments.iter().any(|&(r, p)| r != reg && p.base == arg.base) { return Some(false); }
                    proof.include(arg.conditions.into());
                }
                _ => continue,
            }
            proof.writer = None;
            proof.linked = Some(linked);
            proof.conditions.stack_frame |= stamp.stack_frame;
            proof.conditions.open_call_preservation |= stamp.open_call_preservation;
            proof.conditions.linked_library = true;
            work.push(Demand { proof, ..d.loaded(Path::new(Base::Static(stamp.table)), None) })?;
            matched = true;
        }
        Some(matched)
    }

    // Only roots supplied by the exporting body are eligible. No caller
    // enumeration, foreign table, mutable registry or inferred membership.
    pub(super) fn stamps(&self, owner: Address, body: &Body, budget: &mut usize) -> Result<Vec<Stamp>, FactoryRejection> {
        let mut stamps = BTreeSet::new();
        let mut fields = BTreeSet::new();
        for store in body.blocks.iter().flat_map(|b| &b.stores) {
            if let (Some(addr), Some(value)) = (store.address, store.value)
                && (addr.base == Base::Entry(self.this) || matches!(addr.base, Base::Result(..))) && addr.index.stride == 0
                && (0..=65535).contains(&addr.offset) && matches!(value.base, Base::Static(t) if self.prefixes.contains_key(&t)) {
                fields.insert(addr.offset);
                if fields.len() > MAX_ALTERNATIVES { return Err(FactoryRejection::FieldCap); }
            }
        }
        let mut query = |exit, value: Path, reg: RegId, offset, returned| {
            if !matches!(value.base, Base::Entry(_) | Base::Result(..)) || value.index.stride != 0 { return Ok(()); }
            let start = Demand::new(owner, At::end(exit), value).prepend(offset).ok_or(FactoryRejection::Budget(BudgetKind::FieldDepth))?;
            let fuel = MAX_SITE_WORK.min(*budget);
            let mut work = Work::new(fuel);
            work.exporting = true;
            let solved = self.providers(start, &mut work);
            *budget -= fuel - work.remaining;
            solved.ok_or_else(|| FactoryRejection::Budget(work.exhausted.and_then(|stop| stop.budget).unwrap_or(BudgetKind::Work)))?;
            for (table, proof) in work.tables {
                let Some(writer) = proof.writer else { continue };
                if !self.prefixes.contains_key(&table) || proof.registration.is_some() || proof.initialized
                    || proof.conditions.declared_body || proof.conditions.proved_receipt { continue; }
                let block = &self.bodies[&writer.owner].0.blocks[writer.at.block.0 as usize];
                let store = &block.stores[block.stores.binary_search_by_key(&writer.at.index, |s| s.index).map_err(|_| FactoryRejection::NoStore)?];
                if !store.value.is_some_and(|p| p.base == Base::Static(table)) { continue; }
                stamps.insert(Stamp { returned, register: reg.0, offset, table, writer: writer.owner.into(), store: writer.source.into(),
                    stack_frame: proof.conditions.stack_frame, open_call_preservation: proof.conditions.open_call_preservation });
                if stamps.len() > MAX_ALTERNATIVES { return Err(FactoryRejection::StampCap); }
            }
            Ok(())
        };
        for &exit in &body.exits {
            for &field in &fields { query(exit, Path::new(Base::Entry(self.this)), self.this, field, false)?; }
        }
        fields.insert(0);
        for &(exit, reg, value) in &body.results {
            for &field in &fields { query(exit, value, reg, field, true)?; }
        }
        Ok(stamps.into_iter().collect())
    }

    pub(super) fn publish(&self, products: &mut Products, collected: &BTreeMap<Address, Collected>,
        leaves: &BTreeMap<Address, leaf::LeafVtableEntry>, facts: &fresh::Facts, notes: &mut BTreeMap<Address, Vec<String>>) {
        let mut budget = MAX_IMAGE_WORK / 4;
        let mut tables = BTreeMap::new();
        for (&entry, summary) in &mut products.exports {
            summary.flow = None;
            let Some(&(body, row)) = self.bodies.get(&entry) else { continue };
            let fresh = facts.exports.get(&entry);
            let mut reported = false;
            let mut reject = |reason: FactoryRejection| {
                if std::mem::replace(&mut reported, true) { return; }
                let point = rejection::candidate(body).or_else(|| body.blocks.iter().enumerate().find_map(|(n, b)| {
                    let store = b.stores.iter().find(|s| s.address.is_some_and(|a| a.base == Base::Entry(self.this))
                        && s.value.is_some_and(|p| matches!(p.base, Base::Static(t) if self.tables.contains(&t))))?;
                    Some(At { block: BlockId(n as u32), index: store.index })
                }));
                let Some(at) = point else { return };
                let block = &body.blocks[at.block.0 as usize];
                let mut line = format!("factory-reject linked {reason} bb{}", at.block.0);
                if at.index != usize::MAX {
                    line.push_str(&format!(":{}", at.index));
                    if let Some(pc) = block.stores.iter().find(|s| s.index == at.index).and_then(|s| s.source) {
                        line.push_str(&format!(" pc={:#x}", pc.pc));
                    }
                } else if let Some(callee) = block.callee { line.push_str(&format!(" callee={:#x}", callee.pc)); }
                notes.entry(entry).or_default().push(line);
            };
            if row.authority().is_unbound() { reject(FactoryRejection::StaticOnlyReads); continue; }
            if row.local().unmodeled_here { reject(FactoryRejection::Unmodeled); continue; }
            if row.local().proved_receipt { reject(FactoryRejection::ProvedReceipt); continue; }
            if row.local().effects_mode.is_some() || row.transfers().returns_mode.is_some() { reject(FactoryRejection::ModeDependent); continue; }
            let installed = self.links.local.get(&entry);
            if body.exits.is_empty() && installed.is_none() { reject(FactoryRejection::NoExit); continue; }
            let (lane, mut stamps) = if let Some(object) = fresh {
                if !row.machine().declared || !summary.uses_declared_contract() { reject(FactoryRejection::NoDeclaredContract); continue; }
                (ExportLane::Fresh(&object.origin), object.stamps.iter().map(|&(s, _)| s).collect())
            } else {
                if row.machine().declared || summary.uses_declared_contract() {
                    if !rejection::candidate(body).is_some_and(|at| facts.rejections.contains_key(&(entry, at.block))) {
                        reject(FactoryRejection::NoExportSummary);
                    }
                    continue;
                }
                (ExportLane::Ordinary, if let Some(p) = installed { p.stamps.clone() }
                else if self.prefixes.is_empty() { Vec::new() } else {
                    self.stamps(entry, body, &mut budget).unwrap_or_else(|reason| { reject(reason); Vec::new() })
                })
            };
            let prior = stamps.len();
            stamps.retain(|stamp| {
                let base = stamp.table;
                let Some(run) = self.prefixes.get(&base) else { return false };
                // Ordinary out-writes need not have proved relocations for
                // every word. A stamp must never inherit an unchecked tail.
                if let Some(layout) = crate::dispatch::layout(&products.dispatch_tables, base) {
                    if !layout.flow_prefix(self.width.bits(), Some(&run.words)) { return false; }
                    let n = products.dispatch_tables.partition_point(|t| t.base <= base);
                    let limit = products.dispatch_tables.get(n).map_or(usize::MAX,|next|
                        ((next.base-base)/u64::from(self.width.bits()/8)) as usize);
                    let targets = &mut products.dispatch_tables[n-1].targets;
                    targets.extend(run.words.iter().take(crate::dispatch::MAX_WORDS.min(limit)).skip(targets.len())
                        .take_while(|target| collected.contains_key(target) || leaves.contains_key(target)).copied().map(Pc::from));
                    return true;
                }
                if tables.contains_key(&base) { return true; }
                if products.dispatch_tables.len() + tables.len() >= crate::dispatch::MAX_TABLES { return false; }
                let targets: Vec<_> = run.words.iter().take(crate::dispatch::MAX_WORDS)
                    .take_while(|target| collected.contains_key(target) || leaves.contains_key(target))
                    .copied().map(Pc::from).collect();
                if targets.is_empty() { return false; }
                let table = DispatchTable { base, bits: self.width.bits(), big_endian: false, targets };
                let Some((_, end)) = table.geometry() else { return false };
                let next = products.dispatch_tables.partition_point(|t| t.base < end);
                if next != 0 && products.dispatch_tables[next - 1].geometry().is_none_or(|(_, past)| past > base) { return false; }
                tables.insert(base, table);
                true
            });
            if stamps.is_empty() {
                reject(if prior != 0 || self.prefixes.is_empty() { FactoryRejection::PrefixUnvalidated } else { FactoryRejection::NoStamp });
            }
            let (extents, fresh) = match lane {
                ExportLane::Ordinary => (if row.local().unmodeled || row.authority().is_restricted() { Vec::new() } else { body.extents.clone() }, None),
                ExportLane::Fresh(origin) => (Vec::new(), Some(origin.clone())),
            };
            if !stamps.is_empty() || !extents.is_empty() {
                let installed = installed.filter(|_| !stamps.is_empty()).map(|p| p.origin.clone());
                let mut flow = ExportFlow { entry: entry.into(), extents, stamps, fresh, installed };
                flow.sync_preserved_slots();
                summary.flow = Some(Box::new(flow));
            }
        }
        products.dispatch_tables.extend(tables.into_values());
        products.dispatch_tables.sort_unstable_by_key(|t| t.base);
    }
}

#[test]
fn ordinary_layout_cannot_extend_a_stamps_relocated_prefix() {
    let mut table = DispatchTable { base: 0x1000, bits: 64, big_endian: false, targets: vec![Pc(0, 1), Pc(0, 2)] };
    let checked = [Address::from(Pc(0, 1))];
    assert!(!table.flow_prefix(64, Some(&checked)));
    table.targets.pop();
    assert!(table.flow_prefix(64, Some(&checked)));
    assert!(!table.flow_prefix(64, Some(&[Address::from(Pc(0, 2))])));
}
