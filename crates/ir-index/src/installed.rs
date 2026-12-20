//! Installed returns are observations about one non-null generation. They
//! neither describe all returns nor prove allocation, ownership or liveness.
use super::*;
use ir_analysis::codeptr::flow::{ExportFlow, InstalledReturn, Stamp};
use crate::session::sha256::serialized;

pub(crate) const PREMISE: &str = "observed-vptr-stability: bound imports and pinned non-cleanup virtual calls (including secondary slot zero and positive slots on other receivers) preserve this live, non-null object's generation and installed vptr; no retirement or replacement (corroboration only)";

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Installation {
    pub stamp: Stamp,
    pub block: u32,
    pub instruction: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstalledProducer {
    pub origin: InstalledReturn,
    pub stamps: Vec<Stamp>,
    /// Local installations also bind the writer's canonical L1 coordinates.
    pub positions: Vec<(u32,usize)>,
    pub(crate) seal: [u8;32],
    #[serde(default,skip_serializing_if="Option::is_none")]
    pub(crate) prefix: Option<[u8;32]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all="snake_case",deny_unknown_fields)]
pub enum LiveCall {
    Import { block: u32, target: Pc },
    Virtual { block: u32, table: u64, slot: i64, target: Pc },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstalledLoad {
    pub binding: Pc,
    pub call: u32,
    pub load: (u32,usize),
    pub displacement: i64,
    pub crossings: Vec<LiveCall>,
}

impl InstalledLoad {
    pub const PREMISE: &'static str = PREMISE;

    pub fn producer<'a>(&self,index: &'a Index) -> Option<&'a InstalledProducer> {
        index.header.semantic_contract.installed(self.binding).or_else(|| index.functions.iter()
            .find(|f| f.entry == self.binding)?.joined().installed_return.as_deref())
    }
}

impl InstalledProducer {
    pub(crate) fn new(origin: InstalledReturn, stamps: Vec<Stamp>, positions: Vec<(u32,usize)>) -> Self {
        let seal = serialized((&origin,&stamps,&positions));
        Self { origin, stamps, positions, seal, prefix: None }
    }

    pub(crate) fn installations(&self) -> impl Iterator<Item=Installation> + '_ {
        self.stamps.iter().zip(&self.positions).map(|(&stamp,&(block,instruction))| Installation { stamp, block, instruction })
    }

    fn valid(&self,entry: Pc, abi: &arch_common::Abi<'_>) -> bool {
        let step = i64::from(abi.pointer_width.bits()/8);
        self.origin.valid(entry,&self.stamps) && self.seal == serialized((&self.origin,&self.stamps,&self.positions))
            && self.stamps.iter().all(|s| s.offset % step == 0 && s.table.is_multiple_of(step as u64)
                && abi.results.first().is_some_and(|r| r.0 == s.register))
    }

    /// Use exactly the ordinary lane's placement and word admission. Drop
    /// the generation rather than mixing coordinates from different windows.
    pub fn place(binding: Pc, flow: &ExportFlow, p: ir_analysis::effects::Placement,
        tables: &BTreeMap<u64,DispatchTable>, abi: &arch_common::Abi<'_>) -> Option<Self> {
        let mut origin = flow.installed.clone()?;
        if !origin.valid(flow.entry,&flow.stamps) { return None; }
        origin.relocate(|Pc(c,v)| {
            if !(p.start..p.end).contains(&v) { return None; }
            Some(Pc(c,p.window.checked_add(v-p.start)?))
        })?;
        let mut stamps = Vec::with_capacity(flow.stamps.len());
        for &s in &flow.stamps {
            let (link,ExportLane::Ordinary) = LinkedStamp::place(binding,flow,s,p,tables,abi)? else { return None };
            stamps.push(link.stamp);
        }
        let mut placed = Self::new(origin,stamps,Vec::new());
        if !placed.valid(placed.origin.chain[0].owner,abi) { return None; }
        placed.prefix = Some(serialized(placed.stamps.iter().map(|s| &tables[&s.table]).collect::<Vec<_>>()));
        Some(placed)
    }

    fn digest(stamps: &[Stamp],tables: &[DispatchTable]) -> Option<[u8;32]> {
        let layouts = stamps.iter().map(|s| dispatch::layout(tables,s.table)).collect::<Option<Vec<_>>>()?;
        Some(serialized(layouts))
    }

    pub(crate) fn matches_prefix(&self, tables: &[DispatchTable]) -> bool {
        self.prefix.is_some() && self.prefix == Self::digest(&self.stamps,tables)
    }

    /// Leaf analysis may shorten an exported prefix. Seal only words retained
    /// after final admission; an absent table cannot be used through a link.
    pub fn bind_prefix(&mut self, flow: &ExportFlow, tables: &[DispatchTable]) {
        self.prefix = Self::digest(&flow.stamps,tables);
    }
}

impl SemanticContract {
    fn installed(&self,binding: Pc) -> Option<&InstalledProducer> {
        let i = self.linked_installations.binary_search_by_key(&binding,|p| p.0).ok()?;
        Some(&self.linked_installations[i].1)
    }

    pub(crate) fn validate_installed_bindings(&self, objects: &[ObjectName]) -> Result<(),String> {
        if self.linked_installations.is_empty() { return Ok(()); }
        let (_,abi) = query::contract_model(self).ok_or("installed returns without ABI")?;
        let imports: BTreeSet<_> = objects.iter().filter(|o| o.size == 0 && !o.name.trim().is_empty())
            .filter_map(ObjectName::import_entry).collect();
        if !self.linked_installations.is_sorted_by(|a,b| a.0 < b.0) || self.linked_installations.iter().any(|(binding,p)| {
            let Some(first) = p.origin.chain.first() else { return true };
            let Some(lib) = self.library_for(first.owner.1) else { return true };
            let placement = lib.placement;
            let inside = |v:u64| v.checked_sub(placement.window).is_some_and(|off| off < placement.end-placement.start);
            lib.bound == 0 || !imports.contains(binding) || !p.positions.is_empty() || !p.valid(first.owner,abi)
                || self.linked_factories.iter().any(|(l,_)| l.binding == *binding || l.entry == first.owner)
                || p.stamps.iter().any(|s| !inside(s.writer.1) || !inside(s.store.1) || !inside(s.table))
                || p.origin.chain.iter().any(|a| !inside(a.owner.1) || !inside(a.source.1))
                || !inside(p.origin.generation.source.1) || p.origin.generation.publication.is_some_and(|(c,_,s,_)| !inside(c) || !inside(s.1))
                || p.origin.constructor.is_some_and(|(_,s,c)| !inside(s.1) || !inside(c.1))
        }) { return Err("invalid installed return binding".into()); }
        Ok(())
    }
}

impl IndirectRecord {
    /// The crossed site's own witness, independent of any later epoch
    /// claiming to cross it. A singleton target alone does not pin a table.
    pub(crate) fn virtual_word(&self) -> Option<(u64,i64,Pc)> {
        let e = &self.evidence;
        let slot = e.slot?.offset;
        let &[target] = self.targets.as_slice() else { return None };
        if self.kind != SiteKind::ComputedCall || self.origin == SiteOrigin::Constant || self.completeness != Completeness::Corroborated
            || !e.full_writer_inventory() || e.derivation != Some(TargetDerivation::All) { return None; }
        let table = match (e.linked_table, e.linked_exports.as_slice(), e.writers.as_slice()) {
            (Some(table), [], []) => table,
            (None, [link], []) => link.stamp.table,
            (None, [], [writer]) if writer.target == target && writer.source.is_some() =>
                writer.base.checked_sub(u64::try_from(slot).ok()?)?,
            _ => return None,
        };
        Some((table,slot,target))
    }

    /// The generic family search can miss an installed word (in particular
    /// a foreign secondary vptr). It cannot override a specific table, a
    /// scoped receiver, or a contradictory word at that exact address.
    pub(crate) fn compatible_subobject(&self, table:u64, slot:i64, target:Pc) -> bool {
        let e = &self.evidence;
        if self.origin != SiteOrigin::TableRun || e.installed.is_some()
            || self.completeness == Completeness::Exhaustive && !self.targets.contains(&target) { return false; }
        if e.linked_table.is_some_and(|t| t != table || self.targets != [target])
            || !e.linked_exports.is_empty() && (!e.linked_exports.iter().any(|l| l.stamp.table == table)
                || !self.targets.contains(&target)) { return false; }
        let Some(address) = table.checked_add_signed(slot) else { return false };
        if e.writers.iter().any(|w| w.base == address && w.target != target) { return false; }
        if e.receiver_scan.is_some() || e.writers.first().is_some_and(|first| e.writers.iter().all(|w| w.base == first.base)) {
            return self.targets.contains(&target) && e.writers.iter().any(|w| w.base == address && w.target == target);
        }
        true
    }

    pub(crate) fn installed_load(&self,owner: Pc) -> Option<[u8;32]> {
        self.evidence.installed.as_ref()?;
        Some(serialized((owner,self)))
    }
}

enum Crossing<'a> {
    Import(Pc),
    Virtual(&'a IndirectRecord),
}

impl PublishedSummary {
    // Block numbers need not be topological. Replay the unique predecessor
    // chain from the transfer back to the binding, consuming each crossing
    // exactly once in the reverse order used by the epoch walk.
    fn ordered_crossings(&self, mut block: u32, load: &InstalledLoad, required:&BTreeMap<u32,Crossing<'_>>) -> bool {
        let mut calls = load.crossings.iter();
        let mut captured = false;
        for _ in 0..self.joined().installed_predecessors.len() {
            captured |= block == load.load.0;
            let Ok(i) = self.joined().installed_predecessors.binary_search_by_key(&block, |p| p.0) else { return false };
            block = self.joined().installed_predecessors[i].1;
            if block == load.call { return captured && calls.next().is_none(); }
            if let Some(kind) = required.get(&block) {
                match (kind,calls.next()) {
                    (Crossing::Import(t),Some(LiveCall::Import {block:b,target})) if *b == block && t == target => {}
                    (Crossing::Virtual(site),Some(LiveCall::Virtual {block:b,slot,..}))
                        if *b == block && site.origin != SiteOrigin::Constant
                            && site.evidence.slot.is_some_and(|s| s.offset == *slot) => {}
                    _ => return false,
                }
            }
        }
        false
    }

    pub(crate) fn matches_export(&self, flow: &ExportFlow, tables: &[DispatchTable]) -> bool {
        let Some(p) = &self.joined().installed_return else { return flow.installed.is_none() };
        if flow.installed.is_none() { return !flow.stamps.iter().any(|s| s.returned); }
        flow.installed.as_ref() == Some(&p.origin) && flow.stamps.iter().all(|s| p.stamps.contains(s))
            && p.prefix.is_some() && p.prefix == InstalledProducer::digest(&flow.stamps,tables)
    }

    pub(crate) fn validate_installations<'a>(&self, header:&Header, imports:&BTreeSet<Pc>,
        lookup:&impl Fn(Pc)->Option<&'a Self>) -> Result<(),String> {
        if !self.joined().installations.is_sorted_by(|a,b| a < b) || self.joined().installations.iter().any(|w|
            w.stamp.writer != self.entry || w.stamp.store.0 != self.entry.0 || w.block >= self.blocks || w.instruction >= self.ops as usize
                || self.failure().is_some() || self.machine().declared || self.local().unmodeled_here || self.local().proved_receipt) {
            return Err(format!("invalid installation in {}",self.entry));
        }
        if !self.joined().installed_predecessors.is_sorted_by(|a,b| a.0 < b.0)
            || self.joined().installed_predecessors.iter().any(|&(b,p)| b >= self.blocks || p >= self.blocks) {
            return Err("invalid installation predecessors".into());
        }
        if !self.joined().installed_tables.is_empty() || !self.joined().installations.is_empty() {
            let (_,abi) = query::register_model(header).ok_or("missing installation ABI")?;
            if !self.joined().installed_tables.is_sorted_by(|a,b| a.base < b.base)
                || self.joined().installed_tables.iter().any(|t| t.geometry().is_none() || !t.matches(abi.pointer_width.bits(),false)
                    || !self.joined().installations.iter().any(|w| w.stamp.table == t.base))
                || self.joined().installations.iter().any(|w| dispatch::layout(&self.joined().installed_tables,w.stamp.table).is_none()) {
                return Err("invalid installed table prefix".into());
            }
        }
        if let Some(p) = &self.joined().installed_return {
            let (_,abi) = query::register_model(header).ok_or("missing installed return ABI")?;
            if !p.valid(self.entry,abi) || p.positions.len() != p.stamps.len()
                || p.installations().any(|w| lookup(w.stamp.writer).is_none_or(|r| r.joined().installations.binary_search(&w).is_err())) {
                return Err(format!("invalid returned installation in {}",self.entry));
            }
            let last = p.origin.chain.last().ok_or("empty installed return chain")?;
            // Routes are reversed and end at the call defining the result.
            // A store in that same block precedes the call terminator.
            let after = |route:&[u32],block| route.split_last().is_some_and(|(_,suffix)| suffix.contains(&block));
            if p.installations().any(|w| w.stamp.writer == last.owner && (w.block == p.origin.generation.block
                || !after(&last.route,w.block) || last.alternatives.iter().any(|(route,_)| !after(route,w.block)))) {
                return Err("installation outside successful return route".into());
            }
            for (i,arm) in p.origin.chain.iter().enumerate() {
                let row = lookup(arm.owner).ok_or("missing installed return wrapper")?;
                let block = *arm.route.last().ok_or("empty return route")?;
                if row.failure().is_some() || row.machine().declared || row.local().unmodeled_here || row.local().proved_receipt || row.authority().is_unbound()
                    || arm.route.iter().chain(arm.null.iter().chain(&arm.reloads).flatten())
                        .chain(arm.alternatives.iter().flat_map(|(r,_)| r)).any(|&b| b >= row.blocks) {
                    return Err(format!("invalid installed return arm in {}",row.entry));
                }
                if let Some(next) = p.origin.chain.get(i+1) {
                    if !(if arm.tail { row.joined().returning_tails.contains(&(block,arm.source,next.owner)) }
                        else { row.has_call(block,next.owner,Some(arm.source)) }) { return Err("unbound installed wrapper".into()); }
                } else {
                    let g = &p.origin.generation;
                    if !row.call_facts().direct.iter().any(|&(b,_,s)| b == g.block && s == Some(g.source))
                        || p.origin.constructor.is_some_and(|(b,s,c)| !row.has_call(b,c,Some(s))) {
                        return Err(format!("unbound installed generation in {}",row.entry));
                    }
                }
            }
        }
        // Reconstruct the complete crossing inventory from independent
        // machine call facts and computed sites, never the load's own list.
        // Folded direct calls have a computed row as well as a direct fact.
        let mut required = BTreeMap::new();
        if !self.joined().installed_loads.is_empty() {
            required.extend(self.call_facts().direct.iter().filter_map(|&(b,t,_)|
                imports.contains(&t).then_some((b,Crossing::Import(t)))));
            for site in self.joined().indirect_sites.iter().flatten() {
                if site.kind == SiteKind::ComputedCall && site.evidence.derivation != Some(TargetDerivation::FoldedCall)
                    && let Some(b) = site.block && required.insert(b,Crossing::Virtual(site)).is_some() {
                    return Err("conflicting crossing classifications".into());
                }
            }
        }
        let mut loads = self.joined().installed_loads.iter();
        for site in self.joined().indirect_sites.iter().flatten() {
            let e = &site.evidence;
            let c = e.conditions;
            let Some(load) = e.installed.as_deref() else {
                if c.observed_vptr_stability || e.writers.iter().any(|w| w.conditions.observed_vptr_stability)
                    || site.reason == Some(IndirectReason::InstalledReturnAssumingFieldsUnchanged) || e.linked_exports.iter().any(|l|
                        header.semantic_contract.installed(l.binding).is_some() || header.semantic_contract.linked_installations.iter()
                            .any(|(_,p)| p.origin.chain.first().is_some_and(|a| a.owner == l.entry))) {
                    return Err("missing installed return proof".into());
                }
                continue;
            };
            let contract = &header.semantic_contract;
            let slot = e.slot.ok_or("missing installed slot")?;
            let (_,abi) = query::register_model(header).ok_or("missing installed load ABI")?;
            let bits = abi.pointer_width.bits();
            let linked = contract.installed(load.binding);
            let producer = linked.or_else(|| lookup(load.binding)?.joined().installed_return.as_deref()).ok_or("missing installed producer")?;
            let stamp = producer.stamps.iter().find(|s| Some(s.offset) == slot.vptr).ok_or("unknown installed subobject")?;
            let entry = producer.origin.chain.first().ok_or("empty installed producer chain")?.owner;
            if linked.is_none() && (!producer.valid(load.binding,abi) || producer.positions.len() != producer.stamps.len()) {
                return Err("invalid local installed producer".into());
            }
            let binding = LinkedStamp { binding:load.binding,entry,stamp:*stamp };
            let local_word = |table,offset| {
                let writer = producer.stamps.iter().find(|s| s.table == table)?.writer;
                dispatch::layout(&lookup(writer)?.joined().installed_tables,table)?.slot(offset)
            };
            let [target] = site.targets.as_slice() else { return Err("ambiguous installed target".into()) };
            let scoped = if linked.is_some() { c.linked_library && e.linked_exports == [binding] && e.writers.is_empty() }
                else { e.linked_exports.is_empty() && lookup(*target).is_some() && local_word(stamp.table,slot.offset) == Some(*target)
                    && matches!(e.writers.as_slice(), [w]
                    if w.function == stamp.writer && w.source == Some(stamp.store) && w.target == *target && w.conditions == c
                    && Some(w.base) == stamp.table.checked_add_signed(slot.offset) && producer.installations().any(|s|
                        s.stamp == *stamp && s.block == w.block && s.instruction == w.instruction)) };
            if !scoped || slot.vptr != Some(load.displacement) {
                return Err(format!("invalid installed writer or slot in {} at {:?}",self.entry,site.source));
            }
            if !self.has_call(load.call,load.binding,None) || load.load.0 >= self.blocks || load.load.1 >= self.ops as usize
                || load.load.0 == load.call || site.block.is_none_or(|b| b == load.call || !self.ordered_crossings(b,load,&required))
                || site.source.is_none() {
                return Err(format!("invalid installation coordinates in {} at {:?}",self.entry,site.source));
            }
            if site.completeness != Completeness::Corroborated || e.derivation != Some(TargetDerivation::All)
                || site.reason != Some(IndirectReason::InstalledReturnAssumingFieldsUnchanged) || e.fresh.is_some() || c.fresh_unaliased || e.linked_table.is_some()
                || !e.full_writer_inventory() || dispatch::slot_index(slot.offset,bits).is_none() || stamp.stack_frame && !c.stack_frame
                || (stamp.open_call_preservation || !load.crossings.is_empty()) && !c.open_call_preservation
                || load.crossings.len() > 32
                || c.observed_vptr_stability == load.crossings.is_empty() || c.observed_vptr_stability && !contract.assumptions.observed_vptr_stability
                || load.crossings.iter().any(|call| match *call {
                    LiveCall::Import { .. } => false, // Exact direct binding checked by ordered_crossings.
                    LiveCall::Virtual { block,table,slot,target } => {
                        let Some(Crossing::Virtual(prior)) = required.get(&block) else { return true };
                        let Some(index) = dispatch::slot_index(slot,bits) else { return true };
                        if target.0 != self.entry.0
                            || producer.origin.chain.iter().any(|a| a.cleanup_slots.contains(&slot)) { return true; }
                        let word = prior.virtual_word();
                        let pin = word == Some((table,slot,target));
                        if word.is_some() && !pin { return true; }
                        if let Some(other) = prior.evidence.installed.as_deref()
                            && (other.call != load.call || other.binding != load.binding) {
                            let other = contract.installed(other.binding).or_else(|| lookup(other.binding)?.joined().installed_return.as_deref());
                            // Its own load and prefix are checked independently.
                            return !pin || slot == 0 || other.is_none_or(|p| p.origin.chain.iter().any(|a| a.cleanup_slots.contains(&slot)));
                        }
                        // A writer address supplies a candidate table, never
                        // the independent immutable word. Foreign words are
                        // checked against the placed dispatch directory.
                        if contract.library_for(table).is_none() {
                            let Some(method) = lookup(target) else { return true };
                            if producer.stamps.iter().any(|s| s.table == table) {
                                if local_word(table,slot) != Some(target) { return true; }
                            } else if method.joined().method_slots.binary_search(&(table,index as u16)).is_err() { return true; }
                        }
                        let same = producer.stamps.iter().any(|s| s.table == table && (slot != 0 || s.offset > 0)
                            && prior.evidence.slot == Some(DispatchSlot {offset:slot,vptr:Some(s.offset)}));
                        if !same { return !pin || slot == 0 || prior.evidence.installed.is_some(); }
                        !pin && !prior.compatible_subobject(table,slot,target)
                    }
                }) {
                return Err(format!("invalid installed load conditions in {} at {:?}",self.entry,site.source));
            }
            if loads.next().copied() != site.installed_load(self.entry) {
                return Err(format!("unbound installed load in {} at {:?}",self.entry,site.source));
            }
        }
        if loads.next().is_some() { return Err("orphan installed load".into()); }
        Ok(())
    }
}
