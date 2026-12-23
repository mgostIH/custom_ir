//! A call result is a generation coordinate, not evidence that the callee
//! allocates fresh memory. Derive only sourced final stores, never a table
//! inferred from type names, call order alone, or a failed initializer.
use super::*;
use crate::{CapturedCrossing, CapturedRead, InstalledLoad, InstalledMode, InstalledProducer, Installation, LiveCall, LinkedStamp, Pc};
use ir_analysis::codeptr::flow::{Generation, InstalledReturn, ReturnArm, ReturnPath, Stamp};

#[derive(Clone, Copy)]
pub(super) struct Pins<'a> {
    pub rows: &'a [IndirectRecord],
    pub indices: &'a BTreeMap<BlockId,usize>,
}

impl Pins<'_> {
    fn prior(&self, block: BlockId) -> Option<&IndirectRecord> {
        self.rows.get(*self.indices.get(&block)?)
    }
}

type Stability<'a> = Option<(&'a BTreeSet<Address>, Pins<'a>)>;

/// Reserve only independent local words that need a method membership;
/// installed receivers and placed tables have their own prefix evidence.
/// Commit the whole epoch or none of it when the per-method cap is hit.
pub(super) fn reserve_slots(load:&InstalledLoad, pins:Pins<'_>, world:&World<'_, '_, '_>,
    slots:&mut BTreeMap<Address,BTreeSet<(u64,u16)>>) -> bool {
    let mut pending = Vec::new();
    for call in load.live_crossings() {
        let LiveCall::Virtual {block,table,slot,target} = *call else { continue };
        let Some(prior) = pins.prior(BlockId(block)) else { return false };
        if prior.evidence.installed.is_some() || world.links.tables.is_some_and(|m| m.contains_key(&table))
            || world.links.local.get(&load.binding.into()).is_some_and(|p| p.stamps.iter().any(|s| s.table == table)) { continue; }
        let Some(i) = crate::dispatch::slot_index(slot,world.width.bits()) else { return false };
        let method = Address::from(target);
        // Only a loader-verified or immutable prefix can supply a new
        // membership. No unsourced inferred receiver or synthetic leaf.
        if table == 0 || !table.is_multiple_of(u64::from(world.width.bits()/8))
            || !world.bodies.contains_key(&method)
            || world.prefixes.get(&table).and_then(|run| run.words.get(i)) != Some(&method) { return false; }
        let word = (table,i as u16);
        let held = slots.get(&method);
        if held.is_some_and(|s| s.contains(&word)) || pending.contains(&(method,word)) { continue; }
        if held.map_or(0,BTreeSet::len) + pending.iter().filter(|(m,_)| *m == method).count() >= crate::MAX_METHOD_SLOTS {
            return false;
        }
        pending.push((method,word));
    }
    for (method,word) in pending { slots.entry(method).or_default().insert(word); }
    true
}


fn eligible(row: &PublishedSummary) -> bool {
    !row.local().unmodeled_here && !row.machine().declared && !row.local().proved_receipt && !row.authority().is_unbound()
        && row.local().effects_mode.is_none() && row.transfers().returns_mode.is_none()
}

fn exact(value: Path, base: Base) -> bool {
    value.base == base && value.offset == 0 && value.index.stride == 0
}

fn actual(body:&Body, arm:&ReturnPath, id:BlockId, reg:RegId) -> Option<Path> {
    body.blocks[id.0 as usize].argument(reg).or_else(||
        arm.projected.iter().find(|&&(b,r,_)| b == id && r == reg).map(|p| p.2))
}

fn store_at(body: &Body, at: At) -> Option<&Store> {
    let stores = &body.blocks[at.block.0 as usize].stores;
    Some(&stores[stores.binary_search_by_key(&at.index, |s| s.index).ok()?])
}

impl World<'_, '_, '_> {
    // The general write inventory saturates after a bounded number of
    // fields. For construction, re-check just the demanded coordinate in
    // such a root. Remember the translated offset too: revisiting a helper
    // through a different subobject is not the same query.
    fn saturated_write(&self, target: Address, reg: RegId, field: i64, fuel:&mut usize) -> bool {
        let mut pending = vec![(target,reg,field)];
        let mut seen = BTreeSet::new();
        while let Some((owner,reg,field)) = pending.pop() {
            if !seen.insert((owner,reg,field)) { continue; }
            let Some(&(body,row)) = self.bodies.get(&owner) else { return true };
            let Some(rest) = fuel.checked_sub(1+body.blocks.len()+row.out_writes().len()) else { return true };
            *fuel = rest;
            if row.out_writes().iter().any(|w| w.register == reg.0 && w.return_min_bytes.is_none()
                && self.overlap(field,w.offset,w.bits)) { return true; }
            let demand = Span::scalar(field,self.width.bits());
            for b in &body.blocks {
                let Some(rest) = fuel.checked_sub(b.stores.len()+b.arguments.len()) else { return true };
                *fuel = rest;
                if b.stores.iter().any(|s| s.local.is_none() && s.address.is_some_and(|p| p.base == Base::Entry(reg)
                    && Span::scalar(p.offset,s.access.width.bits()).extend(0,p.index.stride,p.index.last)
                        .overlaps(demand,self.width))) { return true; }
                let Some(callee) = b.callee else { continue };
                if self.linked_replacement(callee,Base::Entry(reg),field,|r| b.argument(r)) { return true; }
                let Some(summary) = self.writes.get(&callee) else { continue };
                for &(r,arg) in &b.arguments {
                    if arg.base != Base::Entry(reg) { continue; }
                    match summary.roots.get(&WriteRoot::Entry(r)) {
                        None => {}
                        Some(Some(spans)) => {
                            if spans.iter().any(|s| s.extend(arg.offset,arg.index.stride,arg.index.last)
                                .overlaps(demand,self.width)) { return true; }
                        }
                        Some(None) => {
                            if arg.index.stride != 0 { return true; }
                            pending.push((callee,r,field.wrapping_sub(arg.offset)));
                        }
                    }
                }
            }
        }
        false
    }

    // Project the imported function's formal coordinates in the caller's
    // address space. A static actual can start on either side of the cell.
    pub(super) fn linked_replacement(&self, target:Address, base:Base, field:i64,
        bind:impl Fn(RegId)->Option<Path>) -> bool {
        let Some((summary,_)) = self.links.effects.and_then(|m| m.get(&target)) else { return false };
        if !matches!(base,Base::Static(_)) && summary.may_retire() { return true; }
        summary.writes_through_actuals(self.args,|r,off,bits,indexed| {
            let Some(arg) = bind(r) else { return false };
            let delta = match (base,arg.base) {
                (Base::Static(cell),Base::Static(address)) => address.wrapping_sub(cell) as i64,
                (a,b) if a == b => 0,
                _ => return false,
            };
            indexed || Span::scalar(delta.wrapping_add(off),bits).extend(arg.offset,arg.index.stride,arg.index.last)
                .overlaps(Span::scalar(field,self.width.bits()),self.width)
        })
    }

    // Reject visible replacement in a direct helper even though unmodeled
    // effects are already conditional on the ordinary unchanged-fields premise.
    fn visible_replacement(&self, target: Address, base: Base, off: i64, publication: Option<u64>,
        fuel:&mut usize, bind: impl Fn(RegId) -> Option<Path>) -> bool {
        if self.links.retiring.contains(&target) || self.linked_replacement(target,base,off,&bind)
            || publication.is_some_and(|cell| self.linked_replacement(target,Base::Static(cell),0,&bind)) {
            return true;
        }
        let Some(summary) = self.writes.get(&target) else { return false };
        // Failure to prove a final constructor store is not evidence that
        // the receiver survived its opaque effects. Check every direct edge,
        // including branches with incompatible final secondary stamps.
        if summary.opaque_constructor(|r| bind(r).is_some_and(|p| p.base == base)) { return true; }
        summary.roots.iter().any(|(&root,writes)| {
            let field = match root {
                WriteRoot::Entry(reg) => {
                    let Some(arg) = bind(reg) else { return false };
                    if arg.base != base { return false; }
                    if arg.index.stride != 0 { return true; }
                    off.wrapping_sub(arg.offset)
                }
                WriteRoot::Static => match publication { Some(cell) => cell as i64, None => return false },
                WriteRoot::Unknown | WriteRoot::OpaqueCall => return false,
            };
            if let Some(spans) = writes {
                spans.iter().any(|s| s.overlaps(Span::scalar(field,self.width.bits()),self.width))
            } else if let WriteRoot::Entry(r) = root {
                self.saturated_write(target,r,field,fuel)
            } else { true }
        })
    }

    // A summary is relative to the target, not the receiver. In particular
    // another formal may name the primary or any secondary subobject.
    fn virtual_conflict(&self, target: Address, call: &Block, receiver: Path, tracked: Base, stamps: &[Stamp], abi:&Abi<'_>) -> bool {
        #[cfg(test)]
        if ignoring(Mutant::VirtualConflict) { return false; }
        if self.links.retiring.contains(&target) { return true; }
        let aliases = |arg: Path| arg.base == receiver.base || arg.base == tracked;
        let actual = |r| if r == self.this { Some(receiver) } else { call.argument(r) };
        let conflicts = |summary: &ir_analysis::effects::ExportSummary| {
            summary.conflicts_with_receiver(abi.args,|r,off,bits,indexed| actual(r).is_none_or(|arg|
                aliases(arg) && (indexed || arg.index.stride != 0
                    || stamps.iter().any(|s| self.overlap(s.offset,arg.offset.wrapping_add(off),bits)))))
        };
        if self.links.methods.get(&target).is_some_and(|methods| methods.iter().any(|s| conflicts(s)))
            || self.links.effects.and_then(|m| m.get(&target)).is_some_and(|(s,_)| conflicts(s)) { return true; }
        let Some(summary) = self.writes.get(&target) else { return false };
        if summary.roots.contains_key(&WriteRoot::Unknown) { return true; }
        if summary.roots.contains_key(&WriteRoot::OpaqueCall) {
            // A PE method can be a pure forwarding thunk. Only substitute a
            // complete, bound write summary, projected through both calls.
            let Some((body,_)) = self.bodies.get(&target) else { return true };
            let Some((thunk,summary)) = self.forwarded_import(body) else { return true };
            return summary.conflicts_with_receiver(abi.args,|r,off,bits,indexed| {
                let Some(forward) = thunk.argument(r) else { return true };
                let Base::Entry(reg) = forward.base else { return true };
                let Some(arg) = actual(reg) else { return true };
                aliases(arg) && (indexed || forward.index.stride != 0 || arg.index.stride != 0
                    || stamps.iter().any(|s| self.overlap(s.offset,arg.offset.wrapping_add(forward.offset).wrapping_add(off),bits)))
            });
        }
        summary.roots.iter().any(|(&root,writes)| {
            let reg = match root {
                WriteRoot::Unknown | WriteRoot::OpaqueCall => return true,
                WriteRoot::Static => return false,
                WriteRoot::Entry(reg) => reg,
            };
            let Some(arg) = actual(reg) else { return true };
            if !aliases(arg) { return false; }
            writes.as_ref().is_none_or(|spans| spans.iter().any(|span| {
                let bound = span.extend(arg.offset,arg.index.stride,arg.index.last);
                stamps.iter().any(|s| bound.overlaps(Span::scalar(s.offset,self.width.bits()),self.width))
            }))
        })
    }

    fn forwarded_import<'b>(&self, body:&'b Body) -> Option<(&'b Block,&ir_analysis::effects::ExportSummary)> {
        let [thunk,rest @ ..] = body.blocks.as_slice() else { return None };
        if !matches!(rest,[] | [_]) || body.blocks.iter().any(|b| b.clobber.is_some() || !b.stores.is_empty()
            || b.indirect_call || b.unresolved_tail) || rest.iter().any(|b| b.callee.is_some()) { return None; }
        let (summary,_) = self.links.effects?.get(&thunk.callee?)?;
        summary.receiver_writes_known().then_some((thunk,summary))
    }

    fn initially_empty(&self, cell: u64) -> bool {
        let width = self.width.bits();
        let size = u64::from(width/8);
        if !cell.is_multiple_of(size) { return false; }
        // Check partial initializers as well as fully mapped words. Absent
        // bytes in a zero-fill tail supply no preexisting non-null object.
        let byte = Access {width:Width::B8,endian:Endian::Little,align:1};
        let populated = |image: &ReadOnlyImage<'_>| (0..size).any(|i|
            image.read(cell+i,byte).is_some_and(|b| b.low_u64() != 0));
        !populated(self.image) && !self.initial.is_some_and(populated)
    }

    // One catalog pass for all candidate publications. Do not rely on the
    // exact-word publication index: it omits partial and unknown payloads.
    fn singletons(&self) -> BTreeMap<u64,(Address,At)> {
        let mut cells = BTreeMap::new();
        for (&owner,&(body,_)) in &self.bodies {
            for path in &body.return_paths {
                if let Some((cell,_,Some(put))) = path.global && self.initially_empty(cell) {
                    cells.insert(cell,(owner,put));
                }
            }
        }
        let width = self.width.bits();
        for (&owner,&(body,_)) in &self.bodies {
            if cells.is_empty() { break; }
            for (id,b) in body.blocks.iter().enumerate() {
                for s in &b.stores {
                    let Some(addr) = s.address else { continue };
                    let Base::Static(base) = addr.base else { continue };
                    if s.access.width == self.width && addr.index.stride == 0
                        && base.wrapping_add_signed(addr.offset).is_multiple_of(u64::from(width/8))
                        && s.value.is_some_and(|v| exact(v,Base::Static(0))) { continue; }
                    let span = Span::scalar(base as i64,s.access.width.bits()).extend(addr.offset,addr.index.stride,addr.index.last);
                    let put = (owner,At {block:BlockId(id as u32),index:s.index});
                    cells.retain(|&cell,w| *w == put || !span.overlaps(Span::scalar(cell as i64,width),self.width));
                }
                let Some(target) = b.callee else { continue };
                if b.arguments.iter().any(|(_,p)| matches!(p.base,Base::Static(_)))
                    && self.links.effects.is_some_and(|m| m.contains_key(&target)) {
                    cells.retain(|&cell,_| !self.linked_replacement(target,Base::Static(cell),0,|r| b.argument(r)));
                }
                let Some(summary) = self.writes.get(&target) else { continue };
                for &(r,arg) in &b.arguments {
                    let Base::Static(base) = arg.base else { continue };
                    let Some(spans) = summary.roots.get(&WriteRoot::Entry(r)) else { continue };
                    cells.retain(|&cell,_| spans.as_ref().is_some_and(|spans| spans.iter().all(|span|
                        !span.extend(arg.offset,arg.index.stride,arg.index.last)
                            .overlaps(Span::scalar(cell.wrapping_sub(base) as i64,width),self.width))));
                }
            }
        }
        cells
    }

    fn final_store(&self, owner: Address, base: Base, at: At, reg: RegId) -> Option<Installation> {
        let body = self.bodies[&owner].0;
        let store = store_at(body,at)?;
        let addr = store.address?;
        let value = store.value?;
        let Base::Static(table) = value.base else { return None };
        if addr.base != base || !self.vptr_field(addr.offset) || addr.index.stride != 0 || value.index.stride != 0 || value.offset != 0
            || store.access.width != self.width || store.access.endian != Endian::Little
            || !self.prefixes.get(&table).is_some_and(|run| !run.words.is_empty()) { return None; }
        let stamp = Stamp { returned:true, register:reg.0, offset:addr.offset, table, writer:owner.into(),store:store.source?.into(),
            stack_frame:body.frame_conditions.stack_frame || addr.conditions.stack_frame || value.conditions.stack_frame,
            open_call_preservation:body.frame_conditions.open_call_preservation || addr.conditions.open_call_preservation
                || value.conditions.open_call_preservation };
        Some(Installation { stamp,block:at.block.0,instruction:at.index })
    }

    // Reverse scan, stopping at the first overlapping operation per field.
    // All paths to a constructor exit must reach the same final installation.
    fn constructor(&self, call: &Block, reg: RegId, returning: bool, fuel: &mut usize) -> Option<Vec<Installation>> {
        let owner = call.callee?;
        let actual = call.argument(self.this)?;
        let &(body,row) = self.bodies.get(&owner)?;
        if !eligible(row) || body.exits.is_empty() || !body.direct_tails.is_empty() || body.blocks.iter().any(|b| b.unresolved_tail)
            || returning && !body.exits.iter().all(|id| body.results.iter().any(|&(e,r,v)| e == *id && r == reg && exact(v,Base::Entry(self.this)))) {
            return None;
        }
        let base = Base::Entry(self.this);
        let mut candidates = Vec::new();
        for (i,b) in body.blocks.iter().enumerate() {
            *fuel = fuel.checked_sub(1+b.stores.len())?;
            for s in &b.stores {
                if let Some(w) = self.final_store(owner,base,At {block:BlockId(i as u32),index:s.index},reg) {
                    if candidates.len() == MAX_ALTERNATIVES { return None; }
                    candidates.push(w);
                }
            }
        }
        let mut out = Vec::new();
        'candidate: for w in candidates {
            let mut pending = body.exits.clone();
            let mut seen = BTreeSet::new();
            let mut hit = false;
            'path: while let Some(id) = pending.pop() {
                if !seen.insert(id) { continue; }
                let block = &body.blocks[id.0 as usize];
                *fuel = fuel.checked_sub(1+block.stores.len()+block.predecessors.len())?;
                if block.clobber.is_some() || block.callee.is_some_and(|t|
                    self.visible_replacement(t,actual.base,w.stamp.offset,None,fuel,|r| {
                        let arg = block.argument(r)?;
                        let Base::Entry(formal) = arg.base else { return None };
                        let mut bound = call.argument(formal)?;
                        if arg.index.stride != 0 { bound.index = arg.index; }
                        bound.shift(arg.offset,self.width)
                    }))
                    || block.indirect_call && block.arguments.iter().any(|&(_,p)| matches!(p.base,Base::Entry(r)
                        if call.argument(r).is_none_or(|arg| arg.base == actual.base))) { continue 'candidate; }
                for s in block.stores.iter().rev() {
                    if id.0 == w.block && s.index == w.instruction { hit = true; continue 'path; }
                    if body.disjoint_local(s,base) { continue; }
                    let Some(addr) = s.address else { continue 'candidate };
                    let Base::Entry(formal) = addr.base else { continue };
                    let Some(arg) = call.argument(formal) else { continue 'candidate };
                    if arg.base != actual.base { continue; }
                    let span = Span::scalar(addr.offset,s.access.width.bits()).extend(0,addr.index.stride,addr.index.last)
                        .extend(arg.offset,arg.index.stride,arg.index.last);
                    if span.overlaps(Span::scalar(w.stamp.offset,self.width.bits()),self.width) { continue 'candidate; }
                }
                if block.predecessors.is_empty() { continue 'candidate; }
                pending.extend(&block.predecessors);
            }
            if hit { out.push(w); }
        }
        (!out.is_empty()).then_some(out)
    }

    fn generation(&self, owner:Address, arm:&ReturnPath, reg:RegId, cells:&BTreeMap<u64,(Address,At)>,
        fuel:&mut usize) -> Option<InstalledProducer> {
        let body = self.bodies[&owner].0;
        let Base::Result(def,r) = arm.value.base else { return None };
        if r != reg { return None; }
        body.single_instance(def,fuel)?;
        let call = &body.blocks[def.0 as usize];
        let callee = call.callee?;
        let source = Pc::from(call.call_source?);
        let mut generation = Generation { block:def.0, source, publication:None };
        if let Some((cell,reload,put)) = arm.global {
            let put = put?;
            let store = store_at(body,put)?;
            if cells.get(&cell) != Some(&(owner,put)) { return None; }
            generation.publication = Some((cell,put.block.0,store.source?.into(),reload.block.0));
        }
        let mut origin = InstalledReturn { chain:Vec::new(),generation,constructor:None };
        let base = arm.value.base;
        let mut found = BTreeMap::new();
        let mut killed = Vec::new();
        let mut constructor = None;
        let mut calls = Vec::new();
        'scan: for &id in &arm.route {
            if id == def { break; }
            let b = &body.blocks[id.0 as usize];
            *fuel = fuel.checked_sub(1+b.stores.len())?;
            if constructor.is_some() && (b.clobber.is_some() || b.indirect_call || b.callee.is_some()) { break; }
            if b.clobber.is_some() { return None; }
            if b.indirect_call && body.dispatches.get(&id).is_none_or(|d| d.offset <= 0) { return None; }
            if let Some(c) = b.callee && b.argument(self.this).is_some_and(|p| exact(p,base))
                && let Some(mut stores) = self.constructor(b,reg,false,fuel) {
                // A constructor closes only the fields it actually defines.
                // Stores earlier in this very block precede its terminator.
                stores.retain(|w| !killed.iter().any(|&(off,bits)| self.overlap(w.stamp.offset,off,bits)));
                constructor = Some(((id.0,b.call_source?.into(),Pc::from(c)),stores));
                // The constructor can establish its own final fields, but
                // cannot carry earlier stores through an unaccounted effect.
                if self.writes[&c].unaccounted() { break; }
            } else if b.callee.is_some() || b.indirect_call { calls.push(id); }
            for s in b.stores.iter().rev() {
                let at = At {block:id,index:s.index};
                if arm.global.is_some_and(|(_,_,p)| p == Some(at)) || body.disjoint_local(s,base) { continue; }
                let Some(addr) = s.address.filter(|a| a.base == base && a.index.stride == 0) else {
                    if constructor.is_some() { break 'scan; }
                    return None;
                };
                if let Some(w) = self.final_store(owner,base,at,reg)
                    && !killed.iter().any(|&(off,bits)| self.overlap(addr.offset,off,bits))
                    && constructor.as_ref().is_none_or(|&((block,_,target),_)|
                        !self.visible_replacement(target.into(),base,addr.offset,None,fuel,
                            |r| actual(body,arm,BlockId(block),r))) {
                    found.insert(addr.offset,w);
                }
                killed.push((addr.offset,s.access.width.bits()));
            }
        }
        // A constructor returning `this` may itself be the defining call.
        // Resolve an explicit later construction before considering forwarding.
        if constructor.is_none() && let Some(arg) = call.argument(self.this)
            && let Base::Result(birth,r) = arg.base && r == reg && exact(arg,arg.base)
            && let Some(stores) = self.constructor(call,reg,true,fuel) {
            body.single_instance(birth,fuel)?;
            let alloc = &body.blocks[birth.0 as usize];
            alloc.callee?;
            let mut stores = stores;
            stores.retain(|w| !killed.iter().any(|&(off,bits)| self.overlap(w.stamp.offset,off,bits)));
            if !stores.is_empty() {
                origin.generation.block = birth.0;
                origin.generation.source = alloc.call_source?.into();
            }
            constructor = Some(((def.0,source,callee.into()),stores));
        }
        if let Some((ctor,stores)) = constructor {
            for w in stores {
                origin.constructor = Some(ctor);
                found.insert(w.stamp.offset,w);
            }
        }
        let mut result = if found.is_empty() {
            if arm.global.is_some() || !killed.is_empty() { return None; }
            let forwarded = self.links.local.get(&callee)?;
            for id in &calls {
                let b = &body.blocks[id.0 as usize];
                if b.indirect_call || !self.bodies.get(&b.callee?).is_some_and(|(_,row)| row.immutable_barrier()) {
                    return None;
                }
            }
            forwarded.clone()
        } else {
            if found.len() > MAX_ALTERNATIVES || !found.contains_key(&0) { return None; }
            let (stamps,positions) = found.into_values().map(|w| (w.stamp,(w.block,w.instruction))).unzip();
            InstalledProducer::new(origin,stamps,positions)
        };
        let publication = result.origin.generation.publication.map(|p| p.0);
        for stamp in &mut result.stamps {
            stamp.open_call_preservation |= arm.value.conditions.open_call_preservation;
        }
        for id in calls {
            let call = &body.blocks[id.0 as usize];
            let after = |block| arm.route.iter().take_while(|&&at| at != id).any(|at| at.0 == block);
            let (target,receiver) = if call.indirect_call {
                // A guarded initializer is part of construction, not a
                // forwarding wrapper or a post-return stability assumption.
                // Require a failure arm downstream of this dispatch and the
                // exact word of the subobject already installed here.
                let read = body.dispatches.get(&id)?;
                let receiver = body.reads.get(&read.table).map(|p| p.0).or_else(|| body.conditional.get(&read.table).copied())?;
                if receiver.base != base || receiver.index.stride != 0
                    || !read.same_receiver && !actual(body,arm,id,self.this).is_some_and(|p| p.base == base && p.offset == receiver.offset
                        && p.index.stride == 0) { return None; }
                let index = result.stamps.iter().position(|s| s.offset == receiver.offset)?;
                let stamp = &result.stamps[index];
                // The initializer uses the table captured at the first
                // load, not whatever happens to be installed at transfer.
                // Reverse-route positions grow toward earlier instructions.
                let position = |b| arm.route.iter().position(|&at| at == b);
                let capture = position(read.table.block)?;
                let installed = if stamp.writer == owner.into() {
                    let (block,index) = result.positions[index];
                    At {block:BlockId(block),index}
                } else { At::end(BlockId(result.origin.constructor?.0)) };
                let store = position(installed.block)?;
                if capture < position(id)? || store < capture || store == capture && installed.index >= read.table.index {
                    return None;
                }
                (self.live_slot(stamp.table,read)?,Some(receiver))
            } else { (call.callee?,None) };
            for (stamp,&(block,_)) in result.stamps.iter_mut().zip(&result.positions) {
                // Calls terminate blocks; a call in the store's block still
                // follows the installation. Earlier calls are superseded.
                if stamp.writer == owner.into() && after(block) { continue; }
                if self.visible_replacement(target,base,stamp.offset,publication,fuel,|r|
                    receiver.filter(|_| r == self.this).or_else(|| actual(body,arm,id,r))) { return None; }
                stamp.open_call_preservation = true;
            }
        }
        Some(result)
    }

    fn producer(&self,owner:Address,reg:RegId,cells:&BTreeMap<u64,(Address,At)>,fuel:&mut usize) -> Option<InstalledProducer> {
        let &(body,row) = self.bodies.get(&owner)?;
        if !eligible(row) || body.blocks.iter().any(|b| b.unresolved_tail) { return None; }
        let (mut value,arm) = if let [tail] = body.direct_tails.as_slice() && body.exits.is_empty() {
            let b = &body.blocks[tail.0 as usize];
            let p = self.links.local.get(&b.callee?)?.clone();
            (p,ReturnArm {owner:owner.into(),route:vec![tail.0],source:b.call_source?.into(),tail:true,
                null:vec![],alternatives:vec![],reloads:vec![],cleanup_slots:vec![]})
        } else {
            if !body.direct_tails.is_empty() || body.return_paths.is_empty() { return None; }
            let (mut null,mut reloads,mut alternatives) = (Vec::new(),Vec::new(),Vec::new());
            let mut hot = None;
            let mut selected: Option<(InstalledProducer,&ReturnPath)> = None;
            for path in &body.return_paths {
                if !body.exits.contains(&path.route[0]) { return None; }
                let route = || path.route.iter().map(|b| b.0).collect::<Vec<_>>();
                let zero = path.route.windows(2).any(|e| body.null_edges.get(&(e[1],e[0])) == Some(&path.value.base));
                if path.value.base == Base::Static(0) || zero {
                    null.push(route());
                    continue;
                }
                if let Some((cell,_,None)) = path.global {
                    reloads.push(route());
                    if hot.replace(cell).is_some_and(|old| old != cell) || path.route.iter().any(|id| {
                        let b = &body.blocks[id.0 as usize];
                        b.clobber.is_some() || b.indirect_call || b.callee.is_some() || b.stores.iter().any(|s|
                            !body.disjoint_local(s,Base::Static(cell)))
                    }) { return None; }
                    continue;
                }
                let mut p = self.generation(owner,path,reg,cells,fuel)?;
                if let Some((old,_)) = &selected {
                    let reload = if let (Some((_,_,_,load)),Some((_,_,_,prior))) =
                        (&mut p.origin.generation.publication,old.origin.generation.publication) {
                        Some(std::mem::replace(load,prior))
                    } else { None };
                    if old.stamps != p.stamps || old.origin != p.origin || old.positions != p.positions { return None; }
                    alternatives.push((route(),reload));
                } else { selected = Some((p,path)); }
            }
            let (p,path) = selected?;
            if hot.is_some() && hot != p.origin.generation.publication.map(|x| x.0) { return None; }
            // Extend a zero suffix through its failure-only predecessors.
            // A virtual initializer on both routes is not a cleanup method.
            let shared = |id:u32| path.route.contains(&BlockId(id)) || alternatives.iter().any(|(r,_)|r.contains(&id))
                || reloads.iter().any(|r|r.contains(&id));
            let mut cleanup_slots = BTreeSet::new();
            let mut pending = std::mem::take(&mut null);
            while let Some(route) = pending.pop() {
                let id = *route.last()?;
                if !shared(id) {
                    let prev = &body.blocks[id as usize].predecessors;
                    *fuel = fuel.checked_sub(1+prev.len())?;
                    if !prev.is_empty() && route.len() < 64 {
                        for b in prev {
                            if !route.contains(&b.0) && !shared(b.0) {
                                let mut extended = route.clone();
                                extended.push(b.0);
                                pending.push(extended);
                                if pending.len()+null.len() > 16 { return None; }
                            }
                        }
                        if prev.iter().any(|b| !route.contains(&b.0) && !shared(b.0)) { continue; }
                    }
                }
                for &b in &route {
                    if !shared(b) && let Some(read) = body.dispatches.get(&BlockId(b)) {
                        cleanup_slots.insert(read.offset);
                    }
                }
                null.push(route);
            }
            for success in &body.return_paths {
                if success.value.base != path.value.base { continue; }
                for (i,id) in success.route.iter().enumerate() {
                    let Some(read) = body.dispatches.get(id) else { continue };
                    if cleanup_slots.contains(&read.offset) { return None; }
                    if null.iter().any(|route| route.iter().any(|&b| !shared(b)
                        && body.blocks[b as usize].predecessors.iter().any(|pred| success.route[..i].contains(pred)))) { continue; }
                    // A singleton's cold construction may guard a direct
                    // initializer with its virtual equivalent instead of
                    // branching to cleanup. Both arms must invoke the same
                    // method on the same published generation.
                    let Some((cell,_,Some(put))) = success.global else { return None };
                    let receiver = actual(body,success,*id,self.this)?;
                    let stamp = p.stamps.iter().find(|s| s.offset == receiver.offset)?;
                    let target = self.live_slot(stamp.table,read)?;
                    if !body.return_paths.iter().any(|alt| alt.value.base == success.value.base
                        && alt.global.is_some_and(|(c,_,store)| c == cell && store == Some(put))
                        && !alt.route.contains(id) && alt.route.iter().take_while(|&&b| b != put.block).any(|&b|
                            body.blocks[b.0 as usize].callee == Some(target) && actual(body,alt,b,self.this)
                                .is_some_and(|arg| arg.base == receiver.base && arg.offset == receiver.offset && arg.index.stride == 0))) {
                        return None;
                    }
                }
            }
            let source = body.blocks[path.route.last()?.0 as usize].call_source?.into();
            (p,ReturnArm {owner:owner.into(),route:path.route.iter().map(|b| b.0).collect(),source,tail:false,
                null,alternatives,reloads,cleanup_slots:cleanup_slots.into_iter().collect()})
        };
        value.origin.chain.insert(0,arm);
        for s in &mut value.stamps {
            s.stack_frame |= body.frame_conditions.stack_frame;
            s.open_call_preservation |= body.frame_conditions.open_call_preservation;
        }
        if !value.origin.valid(owner.into(),&value.stamps) { return None; }
        Some(InstalledProducer::new(value.origin,value.stamps,value.positions))
    }

    fn live_slot(&self, table:u64, read:&ir_analysis::codeptr::flow::DispatchRead) -> Option<Address> {
        let i = crate::dispatch::slot_index(read.offset,self.width.bits())?;
        let target = self.prefixes.get(&table).and_then(|run| run.words.get(i)).copied()
            .or_else(|| self.links.tables?.get(&table)?.slot(read.offset).map(Address::from))?;
        read.accepts(table,target,self.width).then_some(target)
    }

    fn virtual_binding(&self, body:&Body, id:BlockId, start:&Demand, p:&InstalledProducer, pins:Option<Pins<'_>>)
        -> Option<(u64,Path,i64,Address)> {
        let read = body.dispatches.get(&id)?;
        let &(receiver,access) = body.reads.get(&read.table)?;
        let same = receiver.base == start.value.base;
        let valid = (read.offset > 0 || pins.is_some() && same && read.offset == 0 && receiver.offset > 0)
            && !p.origin.chain.iter().any(|a| a.cleanup_slots.contains(&read.offset));
        #[cfg(test)]
        let valid = valid || ignoring(Mutant::Retirement);
        if !valid || read.context != Some(start.owner.context) || access.width != self.width || access.endian != Endian::Little
            || receiver.index.stride != 0 || !read.same_receiver && !body.blocks[id.0 as usize].argument(self.this)
                .is_some_and(|a| a.base == receiver.base && a.offset == receiver.offset && a.index.stride == 0) { return None; }
        let prior = pins.as_ref().and_then(|m| m.prior(id));
        let pin = prior.and_then(IndirectRecord::virtual_word);
        let table = if same {
            p.stamps.iter().find(|s| s.offset == receiver.offset)?.table
        } else {
            let (table,_,_) = pin?;
            if let Base::Result(def,reg) = receiver.base && let Some(binding) = body.blocks[def.0 as usize].callee
                && let Some(other) = self.links.installed.get(&binding).or_else(|| self.links.local.get(&binding))
                && (!other.stamps.iter().any(|s| s.offset == receiver.offset && s.register == reg.0 && s.table == table)
                    || other.origin.chain.iter().any(|a| a.cleanup_slots.contains(&read.offset))) { return None; }
            table
        };
        let target = self.live_slot(table,read)?;
        if pin.is_some_and(|word| word != (table,read.offset,target.into())) { return None; }
        if pins.is_some() && pin.is_none() && (!prior?.compatible_subobject(table,read.offset,target.into())
            || prior?.evidence.slot != Some(crate::DispatchSlot {offset:read.offset,vptr:Some(receiver.offset)})) { return None; }
        Some((table,receiver,read.offset,target))
    }

    // Ordinary field evidence must be obtainable without a nullable arm,
    // wrapper or singleton summary. Before even asking for such a witness,
    // require every incoming route to reach this binding and account for
    // each intervening call's writes. Unlike the opt-in lane there is no
    // permission here to treat an opaque target as preserving anything.
    fn ordinary_epoch(&self, site:&IndirectSite, start:Demand, p:&InstalledProducer, abi:&Abi<'_>, work:&mut Work) -> Option<()> {
        let Base::Result(def,reg) = start.value.base else { return None };
        let [arm] = p.origin.chain.as_slice() else { return None };
        let producer = self.bodies.get(&arm.owner.into())?.0;
        if p.origin.generation.publication.is_some() || producer.exits.is_empty() || !producer.exits.iter().all(|exit|
            producer.results.iter().any(|&(e,r,v)| e == *exit && r == reg && matches!(v.base,Base::Result(..)))) { return None; }
        let body = self.bodies[&start.owner].0;
        let mut pending = vec![(site.block,false)];
        let mut seen = BTreeSet::new();
        let mut reached = false;
        let mut nontrivial = false;
        while let Some((id,captured)) = pending.pop() {
            if !seen.insert((id,captured)) { continue; }
            let captured = captured || id == start.at.block;
            let block = work.slice(body,&start,At::end(id),Walk::Branches)?;
            if block.clobber.is_some() || block.predecessors.is_empty() { return None; }
            nontrivial |= block.predecessors.len() > 1;
            for store in &block.stores {
                if body.disjoint_local(store,start.value.base) { continue; }
                let addr = store.address?;
                if addr.base != start.value.base { nontrivial = true; continue; }
                if addr.index.stride != 0 || p.stamps.iter().any(|s| self.overlap(s.offset,addr.offset,store.access.width.bits())) {
                    return None;
                }
            }
            for &prev in &block.predecessors {
                if body.null_edges.get(&(prev,id)) == Some(&start.value.base) { return None; }
                if prev == def {
                    if !captured { return None; }
                    reached = true;
                    continue;
                }
                let call = &body.blocks[prev.0 as usize];
                if call.indirect_call {
                    let (_,receiver,_,target) = self.virtual_binding(body,prev,&start,p,None)?;
                    self.writes.get(&target)?;
                    if self.virtual_conflict(target,call,receiver,start.value.base,&p.stamps,abi) { return None; }
                    nontrivial = true;
                } else if let Some(target) = call.callee {
                    if let Some((summary,_)) = self.links.effects.and_then(|m| m.get(&target)) {
                        if !summary.receiver_writes_known() || summary.conflicts_with_receiver(abi.args,|r,off,bits,indexed|
                            call.argument(r).is_none_or(|arg| arg.base == start.value.base && (indexed || arg.index.stride != 0
                                || p.stamps.iter().any(|s| self.overlap(s.offset,arg.offset.wrapping_add(off),bits))))) { return None; }
                        nontrivial = true;
                    } else {
                        for stamp in &p.stamps {
                            if !self.preserves_result(call,&start,prev,stamp.offset,work)? { return None; }
                        }
                    }
                }
                pending.push((prev,captured));
            }
        }
        (reached && nontrivial).then_some(())
    }

    // Capturing the vptr before a call does not prove that the receiver
    // survives to dispatch. Walk the whole epoch, from transfer to binding.
    fn epoch(&self, site:&IndirectSite, start:Demand, p:&InstalledProducer, abi:&Abi<'_>, stability:Stability<'_>,
        work:&mut Work) -> Option<Vec<LiveCall>> {
        let body = self.bodies[&start.owner].0;
        let Base::Result(def,_) = start.value.base else { return None };
        let mut at = site.block;
        let mut crossed = Vec::new();
        let mut captured = false;
        loop {
            let b = work.slice(body,&start,At::end(at),Walk::Chain)?;
            if b.clobber.is_some() {
                work.stop(start,At::end(at),Blocker::UnresolvedReceiver)?;
                return None;
            }
            for s in b.stores.iter().rev() {
                work.examine(s);
                if body.disjoint_local(s,start.value.base) { continue; }
                #[cfg(test)]
                if ignoring(Mutant::Replacement) { continue; }
                if s.address.is_none_or(|addr| addr.base != start.value.base || addr.index.stride != 0
                    || p.stamps.iter().any(|stamp| self.overlap(stamp.offset,addr.offset,s.access.width.bits()))) {
                    // A sourced caller-side store starts a new independent
                    // epoch. Never ask a failed walk to re-enter the producer.
                    if crossed.is_empty() && (captured || at == start.at.block && s.index < start.at.index)
                        && let Some(addr) = s.address && addr.base == start.value.base && addr.offset == start.value.offset
                        && addr.index.stride == 0 && s.access.width == self.width && s.access.endian == Endian::Little
                        && let Some(value) = s.value && let Base::Static(table) = value.base && exact(value,value.base)
                        && let Some(writer) = Writer::new(start.owner,at,s) && self.installation(writer,table) {
                        let mut proof = start.proof;
                        proof.include(addr.conditions.into());
                        proof.include(value.conditions.into());
                        proof.writer = Some(writer);
                        proof.installation = true;
                        work.tables.insert(table,proof);
                    } else { work.stop_store(start,at,s)?; }
                    return None;
                }
            }
            captured |= at == start.at.block;
            let &[prev] = b.predecessors.as_slice() else {
                work.stop(start,At::end(at),Blocker::IncompatibleBranchAlternatives)?;
                return None;
            };
            #[cfg(test)]
            let check_null = !ignoring(Mutant::NullReturn);
            #[cfg(not(test))]
            let check_null = true;
            if check_null && body.null_edges.get(&(prev,at)) == Some(&start.value.base) {
                work.stop(start,At::end(prev),Blocker::UnresolvedReceiver)?;
                return None;
            }
            if prev == def { return captured.then_some(crossed); }
            at = prev;
            let call = &body.blocks[at.0 as usize];
            if call.callee.is_none() && !call.indirect_call { continue; }
            if crossed.len() == 32 { return work.limit(BudgetKind::CallDepth,&start,At::end(at)); }
            if call.indirect_call {
                let Some((table,receiver,slot,target)) = self.virtual_binding(body,at,&start,p,stability.map(|s| s.1)) else {
                    work.stop(start,At::end(at),Blocker::InterveningCallClobber)?;
                    return None;
                };
                if !self.writes.contains_key(&target) && !self.links.tables.is_some_and(|tables| tables.contains_key(&table))
                    || self.virtual_conflict(target,call,receiver,start.value.base,&p.stamps,abi) {
                    work.stop(start,At::end(at),Blocker::InterveningCallClobber)?;
                    return None;
                }
                crossed.push(LiveCall::Virtual {block:at.0,table,slot,target:target.into()});
            } else if let Some(target) = call.callee {
                if self.links.frame_trial.is_some() && !self.checked_crossing(&start,at,p,work)? {
                    work.stop(start,At::end(at),Blocker::InterveningCallClobber)?;
                    return None;
                }
                // A frame refines only the unknown writer. Replay every
                // modeled coordinate and all independent vetoes as usual.
                let mut preserved = true;
                for stamp in &p.stamps {
                    if !self.preserves_result(call,&start,at,stamp.offset,work)? { preserved = false; break; }
                }
                if preserved { continue; }
                if self.writes.contains_key(&target) || stability.is_some_and(|(set,_)| !set.contains(&target))
                    || self.links.stamps.get(&target).is_some_and(|stamps| stamps.iter().any(|s| !s.stamp.returned)) {
                    work.stop(start,At::end(at),Blocker::InterveningCallClobber)?;
                    return None;
                }
                if let Some((summary,_)) = self.links.effects.and_then(|m| m.get(&target))
                    && summary.conflicts_with_receiver(abi.args,|r,off,bits,indexed| {
                        call.argument(r).is_some_and(|arg| arg.base == start.value.base &&
                            (indexed || arg.index.stride != 0 || p.stamps.iter().any(|s|
                                self.overlap(s.offset,arg.offset.wrapping_add(off),bits))))
                    }) {
                    work.stop(start,At::end(at),Blocker::InterveningCallClobber)?;
                    return None;
                }
                crossed.push(LiveCall::Import {block:at.0,target:target.into()});
            }
        }
    }

    fn is_modeled_direct_crossing(&self, target: Address) -> bool {
        self.bodies.get(&target).is_some_and(|(_, row)| row.modeled_non_retiring())
            && !self.links.retiring.contains(&target)
            && self.writes.get(&target).is_some_and(|w| !w.unaccounted())
    }

    /// Returns `Some((placed_entry, needs_stack_frame))` when `target` is a
    /// bound, modeled, non-retiring linked import safe to cross after `vptr`
    /// has been captured. Rejects indexed/strided writes through actuals;
    /// untraced actuals (such as stack-allocated out-params, since
    /// `Slice::register` omits `SP`) require `stack_frame` (`AbiPrivateLocals`)
    /// so private spills stay disjoint.
    fn is_modeled_linked_crossing(&self, call: &Block, target: Address, abi: &Abi<'_>) -> Option<(Address, bool)> {
        if self.links.retiring.contains(&target) {
            return None;
        }
        let &entry = self.links.captured_helpers.get(&target)?;
        let (summary, places) = self.links.effects?.get(&target)?;
        if !summary.captured_helper_eligible(abi, places) { return None; }
        let mut needs_stack_frame = false;
        let unsafe_write = summary.writes_through_actuals(abi.args, |r, _, _, indexed| {
            if indexed { return true; }
            match call.argument(r) {
                Some(arg) => arg.index.stride != 0,
                None => { needs_stack_frame = true; false }
            }
        });
        (!unsafe_write).then_some((entry, needs_stack_frame))
    }

    // Captured-target mode: once the vptr load `start.at` executes, its SSA
    // value feeds the immutable dispatch slot directly. Pre-capture blocks
    // keep the full strict store/null/call checks; post-capture blocks permit
    // only independently modeled non-retiring local direct calls and bound
    // modeled linked imports (no virtual, opaque, retiring, or unknown-store
    // crossings).
    fn captured_epoch(&self, site: &IndirectSite, start: Demand, slot_load: At, p: &InstalledProducer,
        abi: &Abi<'_>, work: &mut Work) -> Option<(Vec<u32>, Vec<CapturedCrossing>, bool, bool)> {
        let body = self.bodies[&start.owner].0;
        let Base::Result(def, _) = start.value.base else { return None };
        let mut at = site.block;
        let mut path = vec![at.0];
        let mut crossed = Vec::new();
        let mut captured = false;
        let mut has_linked = false;
        let mut needs_stack_frame = false;
        loop {
            if path.len() > 256 { return None; }
            let b = work.slice(body, &start, At::end(at), Walk::Chain)?;
            if b.clobber.is_some() {
                work.stop(start, At::end(at), Blocker::UnresolvedReceiver)?;
                return None;
            }
            for s in b.stores.iter().rev() {
                work.examine(s);
                if body.disjoint_local(s, start.value.base) { continue; }
                let post_capture = !captured && (at != start.at.block || s.index > start.at.index);
                if post_capture {
                    // Reject unknown-address stores even after capture so a
                    // potentially aliasing/volatile write cannot clobber spills.
                    if s.address.is_none() {
                        work.stop_store(start, at, s)?;
                        return None;
                    }
                    continue;
                }
                if s.address.is_none_or(|addr| addr.base != start.value.base || addr.index.stride != 0
                    || p.stamps.iter().any(|stamp| self.overlap(stamp.offset, addr.offset, s.access.width.bits()))) {
                    work.stop_store(start, at, s)?;
                    return None;
                }
            }
            captured |= at == start.at.block;
            let &[prev] = b.predecessors.as_slice() else {
                work.stop(start, At::end(at), Blocker::IncompatibleBranchAlternatives)?;
                return None;
            };
            if body.null_edges.get(&(prev, at)) == Some(&start.value.base) {
                work.stop(start, At::end(prev), Blocker::UnresolvedReceiver)?;
                return None;
            }
            if prev == def {
                if !captured { return None; }
                path.push(def.0);
                let slot_pos = path.iter().position(|&id| id == slot_load.block.0)?;
                let load_pos = path.iter().position(|&id| id == start.at.block.0)?;
                if slot_pos > load_pos || load_pos >= path.len() - 1
                    || slot_pos == load_pos && start.at.index >= slot_load.index {
                    return None;
                }
                return Some((path, crossed, has_linked, needs_stack_frame));
            }
            if path.contains(&prev.0) { return None; }
            path.push(prev.0);
            at = prev;
            let call = &body.blocks[at.0 as usize];
            if call.callee.is_none() && !call.indirect_call { continue; }
            if call.indirect_call {
                work.stop(start, At::end(at), Blocker::InterveningCallClobber)?;
                return None;
            }
            let target = call.callee?;
            if !captured {
                if self.is_modeled_direct_crossing(target) {
                    if crossed.len() == 32 { return work.limit(BudgetKind::CallDepth, &start, At::end(at)); }
                    crossed.push(CapturedCrossing::Direct { block: at.0, target: target.into() });
                } else if let Some((entry, nsf)) = self.is_modeled_linked_crossing(call, target, abi) {
                    if crossed.len() == 32 { return work.limit(BudgetKind::CallDepth, &start, At::end(at)); }
                    has_linked = true;
                    needs_stack_frame |= nsf;
                    crossed.push(CapturedCrossing::LinkedImport { block: at.0, target: target.into(), entry: entry.into() });
                } else {
                    work.stop(start, At::end(at), Blocker::InterveningCallClobber)?;
                    return None;
                }
            } else {
                if self.links.retiring.contains(&target)
                    || !self.bodies.get(&target).is_some_and(|(_, row)| row.pre_capture_helper_eligible())
                {
                    work.stop(start, At::end(at), Blocker::InterveningCallClobber)?;
                    return None;
                }
                for stamp in &p.stamps {
                    if !self.preserves_result(call, &start, at, stamp.offset, work)? {
                        work.stop(start, At::end(at), Blocker::InterveningCallClobber)?;
                        return None;
                    }
                }
            }
        }
    }

    pub(super) fn installed_query(&self, site:&IndirectSite, query:&Query, abi:&Abi<'_>, stability:Stability<'_>,
        allow_captured:bool, work:&mut Work) -> bool {
        if !query.dispatch { return false; }
        let d = query.start;
        let Base::Load(load) = d.value.base else { return false };
        let body = self.bodies[&d.owner].0;
        let Some(&(receiver,access)) = body.reads.get(&load) else { return false };
        let Base::Result(def,r) = receiver.base else { return false };
        let Some(binding) = body.blocks[def.0 as usize].callee else { return false };
        let linked = self.links.installed.get(&binding);
        let Some(p) = linked.or_else(|| self.links.local.get(&binding)) else { return false };
        if receiver.index.stride != 0 || access.width != self.width || access.endian != Endian::Little
            || d.value.offset != 0 || crate::dispatch::slot_index(query.offset,self.width.bits()).is_none() { return true; }
        let offset = receiver.offset;
        #[cfg(test)]
        let offset = if ignoring(Mutant::SecondaryBase) { 0 } else { offset };
        let Some(i) = p.stamps.iter().position(|s| s.offset == offset && s.register == r.0) else { return false };
        let stamp = p.stamps[i];
        let mut start = Demand::new(d.owner,load,receiver);
        start.proof = d.proof;
        start.proof.include(d.value.conditions.into());
        start.proof.include(receiver.conditions.into());
        start.proof.include(body.frame_conditions.into());
        start.proof.include((self.premises)(d.owner));
        if linked.is_none() && self.ordinary_epoch(site,start,p,abi,work).is_some() {
            let mut ordinary = work.fork_attempt(work.remaining);
            let resolved = self.providers(d,&mut ordinary).is_some();
            if ordinary.exhausted.is_some() { *work = ordinary; return true; }
            work.remaining = ordinary.remaining;
            if resolved && ordinary.tables.len() == 1 && ordinary.tables.get(&stamp.table).is_some_and(|proof|
                proof.writer.is_some_and(|w| w.owner == stamp.writer.into() && w.source == stamp.store.into())) {
                *work = ordinary;
                return true;
            }
            work.merge_failure(ordinary);
        }
        if work.exhausted.is_some() { return true; }
        let mut live_work = work.fork_attempt(work.remaining);
        let live_crossings = self.epoch(site, start, p, abi, stability, &mut live_work);
        if live_work.exhausted.is_some() { *work = live_work; return true; }
        if let Some(crossings) = live_crossings {
            let mut ok = true;
            if !crossings.is_empty() && stability.is_none() {
                live_work.stop(start,At::end(match crossings[0] {
                    LiveCall::Import {block,..} | LiveCall::Virtual {block,..} => BlockId(block),
                }),Blocker::InterveningCallClobber);
                ok = false;
            }
            if ok && crossings.is_empty() {
                // Deliberately run the ordinary demand. Neither a generation
                // witness nor a verified prefix is a call/store alias exemption.
                live_work.check_return = true;
                let reached = self.read(start.prepend(0).expect("single read"),&mut live_work).is_some() && live_work.reached_return;
                live_work.check_return = false;
                ok = reached;
            }
            if live_work.exhausted.is_some() { *work = live_work; return true; }
            if ok {
                let mut proof = start.proof;
                proof.include(live_work.conditions);
                proof.conditions.stack_frame |= stamp.stack_frame;
                proof.conditions.open_call_preservation |= stamp.open_call_preservation || !crossings.is_empty();
                proof.conditions.observed_vptr_stability = !crossings.is_empty();
                if linked.is_some() {
                    proof.conditions.linked_library = true;
                    proof.linked = Some(LinkedStamp {binding:binding.into(),entry:p.origin.chain[0].owner,stamp});
                } else {
                    let (block,index) = p.positions[i];
                    proof.include((self.premises)(binding));
                    proof.writer = Some(Writer {owner:stamp.writer.into(),at:At {block:BlockId(block),index},source:stamp.store.into()});
                    proof.installation = true;
                }
                live_work.installed = Some(InstalledLoad {
                    binding: binding.into(),
                    call: def.0,
                    load: (load.block.0, load.index),
                    displacement: offset,
                    evidence: InstalledMode::LiveEpoch { crossings },
                });
                live_work.tables.insert(stamp.table,proof);
                *work = live_work;
                return true;
            }
        }
        // Try unconditional captured-target mode only after LiveEpoch declines.
        // Never set `observed_vptr_stability` and never rely on stability opt-in.
        if !allow_captured {
            *work = live_work;
            return true;
        }
        let mut cap_work = live_work.fork_attempt(live_work.remaining);
        if let Some((path, crossings, has_linked, needs_stack_frame)) = self.captured_epoch(site, start, d.at, p, abi, &mut cap_work) {
            if cap_work.exhausted.is_some() { *work = cap_work; return true; }
            let mut proof = start.proof;
            proof.include(cap_work.conditions);
            proof.conditions.stack_frame |= stamp.stack_frame || has_linked || needs_stack_frame;
            proof.conditions.open_call_preservation |= stamp.open_call_preservation || !crossings.is_empty();
            proof.conditions.linked_library |= has_linked;
            proof.conditions.observed_vptr_stability = false;
            if linked.is_some() {
                proof.conditions.linked_library = true;
                proof.linked = Some(LinkedStamp {binding:binding.into(),entry:p.origin.chain[0].owner,stamp});
            } else {
                let (block,index) = p.positions[i];
                proof.include((self.premises)(binding));
                proof.writer = Some(Writer {owner:stamp.writer.into(),at:At {block:BlockId(block),index},source:stamp.store.into()});
                proof.installation = true;
            }
            cap_work.installed = Some(InstalledLoad {
                binding: binding.into(),
                call: def.0,
                load: (load.block.0, load.index),
                displacement: offset,
                evidence: InstalledMode::CapturedTarget {
                    slot_load: (d.at.block.0, d.at.index),
                    transfer: site.block.0,
                    path,
                    crossings,
                },
            });
            cap_work.tables.insert(stamp.table, proof);
            *work = cap_work;
            return true;
        }
        if cap_work.exhausted.is_some() { *work = cap_work; return true; }
        live_work.merge_failure(cap_work);
        *work = live_work;
        true
    }

    // A final installed return supplies its own receiver/store witness, even
    // when no table member happens to dispatch on the incoming receiver.
    // Never use a structural leaf as a new semantic callee or skip a gap.
    pub(super) fn installed_leaves(&self, leaves:&mut BTreeMap<Address,leaf::LeafVtableEntry>,
        known:&dyn Fn(Address)->bool, capacity:usize) {
        let Some(loader) = self.loader else { return };
        let mut seen = BTreeSet::new();
        for p in self.links.local.values() {
            for w in p.installations() {
                let stamp = w.stamp;
                if !seen.insert(stamp.table) { continue; }
                let run = &self.prefixes[&stamp.table];
                if run.words.len() < 2 { continue; }
                let writer = Writer {owner:stamp.writer.into(),at:At {block:BlockId(w.block),index:w.instruction},
                    source:stamp.store.into()};
                let mut conditions = (self.premises)(writer.owner);
                conditions.stack_frame |= stamp.stack_frame;
                conditions.open_call_preservation |= stamp.open_call_preservation;
                for (i,&target) in run.words.iter().take(crate::dispatch::MAX_WORDS).enumerate() {
                    if leaves.len() == capacity { return; }
                    if known(target) || leaves.contains_key(&target) { continue; }
                    let Some(slot) = stamp.table.checked_add(i as u64*u64::from(self.width.bits()/8)) else { break };
                    if target.context != writer.owner.context || (loader.word)(slot) != Some(target) { break; }
                    let Some(end) = (loader.leaf_end)(target) else { break };
                    leaves.insert(target,leaf::LeafVtableEntry {end,table:stamp.table,writer:writer.record(slot,target,conditions),
                        method_slots:Vec::new(),method_slots_truncated:false});
                }
            }
        }
    }

    pub(super) fn producers(&mut self, abi: &Abi<'_>) {
        let Some(&reg) = abi.results.first() else { return };
        if self.prefixes.is_empty() { return; }
        let cells = self.singletons();
        let mut pending = self.bodies.keys().copied().collect::<Vec<_>>();
        let mut budget = MAX_IMAGE_WORK / 4;
        for _ in 0..6 {
            let mut next = BTreeSet::new();
            for owner in pending {
                if self.links.local.contains_key(&owner) { continue; }
                let mut fuel = MAX_SITE_WORK.min(budget);
                let before = fuel;
                let p = self.producer(owner,reg,&cells,&mut fuel);
                budget -= before - fuel;
                if budget == 0 { return; }
                if let Some(p) = p {
                    self.links.local.insert(owner,p);
                    if let Some(callers) = self.callers.get(&owner) { next.extend(callers.iter().map(|c| c.0)); }
                }
            }
            if next.is_empty() { break; }
            pending = next.into_iter().collect();
        }
    }
}

pub(in crate::whole) fn captured_read_witness(body: &Body, site: &IndirectRecord, slot_offset: i64, displacement: i64, certified_dispatch: bool) -> Option<CapturedRead> {
    let transfer = site.block?;
    let block = body.blocks.get(transfer as usize)?;
    let (slot_at, vptr_at, value_cond, target_cond) = if certified_dispatch && let Some(read) = body.dispatches.get(&BlockId(transfer)) {
        if read.offset != slot_offset { return None; }
        let value_cond = body.reads.get(&read.target).map_or(Default::default(), |&(v, _)| v.conditions);
        (read.target, read.table, value_cond, Default::default())
    } else {
        let target = block.target?;
        let Base::Load(at) = target.base else { return None };
        let &(value, _) = body.reads.get(&at)?;
        if value.offset != slot_offset { return None; }
        let Base::Load(vptr) = value.base else { return None };
        (at, vptr, value.conditions, target.conditions)
    };
    let &(receiver, _) = body.reads.get(&vptr_at)?;
    let Base::Result(call, _) = receiver.base else { return None };
    if receiver.offset != displacement || vptr_at == slot_at || vptr_at.block == call || transfer == call.0 {
        return None;
    }
    let mut conditions = crate::CodePtrConditions::from(body.frame_conditions);
    conditions.stack_frame |= receiver.conditions.stack_frame || value_cond.stack_frame || target_cond.stack_frame;
    conditions.open_call_preservation |= receiver.conditions.open_call_preservation
        || value_cond.open_call_preservation || target_cond.open_call_preservation;
    Some(CapturedRead {
        transfer,
        call: call.0,
        vptr_load: (vptr_at.block.0, vptr_at.index),
        slot_load: (slot_at.block.0, slot_at.index),
        displacement,
        slot_offset,
        conditions,
    })
}
