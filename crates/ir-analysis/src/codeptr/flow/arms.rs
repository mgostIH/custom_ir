//! A nullable phi is not a reaching definition. Re-slice a bounded suffix
//! with one incoming edge at a time, keeping the return and any publication
//! on that very edge. These projections never substitute for ordinary reads.
use super::*;
use crate::Pc;
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Generation {
    /// Call returning the storage. No allocator, extent or nonalias claim.
    pub block: u32,
    pub source: Pc,
    /// Global cell, publishing block and store PC, reload block.
    pub publication: Option<(u64, u32, Pc, u32)>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnArm {
    pub owner: Pc,
    /// From the normal exit back to the defining call, inclusive.
    pub route: Vec<u32>,
    pub source: Pc,
    pub tail: bool,
    /// Additional routes agree on the installation and publication but
    /// may reload the same cell in different epilogues.
    pub alternatives: Vec<(Vec<u32>,Option<u32>)>,
    /// Already-published paths are anchored to the same cold generation.
    pub reloads: Vec<Vec<u32>>,
    /// Receiver slots called on cleanup paths cannot be presumed live.
    pub cleanup_slots: Vec<i64>,
    /// Null/cleanup paths are never evidence for a successful return.
    pub null: Vec<Vec<u32>>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstalledReturn {
    pub chain: Vec<ReturnArm>,
    pub generation: Generation,
    /// Absent for direct stores in the generating function.
    pub constructor: Option<(u32, Pc, Pc)>,
}

impl InstalledReturn {
    pub fn valid(&self, entry: Pc, stamps: &[Stamp]) -> bool {
        let Some(last) = self.chain.last() else { return false };
        let Some(first) = stamps.first() else { return false };
        let valid_route = |r: &[u32]| !r.is_empty() && r.len() <= 64
            && r.iter().enumerate().all(|(i,b)| !r[..i].contains(b));
        let on_success = |b| last.route.contains(&b) && last.alternatives.iter().all(|(r,_)| r.contains(&b));
        self.chain.len() <= 6 && self.chain[0].owner == entry && !last.tail
            && self.chain.iter().enumerate().all(|(i,a)| a.owner.0 == entry.0 && a.source.0 == entry.0
                && !self.chain[..i].iter().any(|b| b.owner == a.owner) && valid_route(&a.route)
                && a.alternatives.len()+a.reloads.len()+a.null.len() < 16
                && (!a.tail || a.route.len() == 1 && a.null.is_empty() && a.alternatives.is_empty() && a.reloads.is_empty())
                && (a.reloads.is_empty() || i+1 == self.chain.len() && self.generation.publication.is_some())
                && a.cleanup_slots.len() <= 16 && a.cleanup_slots.is_sorted_by(|a,b| a < b)
                && a.cleanup_slots.iter().all(|&slot| slot >= 0)
                && a.alternatives.iter().all(|(r,reload)| r.last() == a.route.last() && valid_route(r) && *r != a.route
                    && match (self.generation.publication.filter(|_| i+1 == self.chain.len()),reload) {
                        (Some((_,put,_,_)),Some(load)) => r.contains(&put) && r.contains(load),
                        (None,None) => true,
                        _ => false,
                    })
                && a.reloads.iter().chain(&a.null).all(|n| valid_route(n) && *n != a.route))
            && self.generation.source.0 == entry.0 && self.generation.publication.is_none_or(|(cell,b,s,r)|
                cell != 0 && s.0 == entry.0 && last.route.contains(&b) && last.route.contains(&r))
            && self.constructor.is_none_or(|(b,source,c)| source.0 == entry.0 && c.0 == entry.0 && on_success(b))
            && (last.route.last() == Some(&self.generation.block) && last.source == self.generation.source
                || self.constructor.is_some_and(|(b,s,_)| last.route.last() == Some(&b) && last.source == s))
            && stamps.len() <= 16 && stamps.is_sorted_by(|a,b| a.offset < b.offset)
            && stamps.iter().all(|s| s.returned && s.register == first.register && s.table != 0
                && (0..=65535).contains(&s.offset) && s.store.0 == entry.0
                && (s.writer == last.owner || self.constructor.is_some_and(|(_,_,c)| s.writer == c)))
    }

    pub fn relocate(&mut self, place: impl Fn(Pc) -> Option<Pc>) -> Option<()> {
        for a in &mut self.chain { a.owner = place(a.owner)?; a.source = place(a.source)?; }
        self.generation.source = place(self.generation.source)?;
        if let Some((cell, _, store, _)) = &mut self.generation.publication {
            *cell = place(Pc(0, *cell))?.1;
            *store = place(*store)?;
        }
        if let Some((_,source,callee)) = &mut self.constructor { *source = place(*source)?; *callee = place(*callee)?; }
        Some(())
    }
}

pub struct ReturnPath {
    pub route: Vec<BlockId>,
    pub value: Path,
    pub global: Option<(u64, At, Option<At>)>,
    /// Actuals resolved only on this success route. Never add these to
    /// the unconditional argument bindings used by the ordinary walk.
    pub projected: Vec<(BlockId, RegId, Path)>,
}

pub(super) fn parents<'a>(trace: &'a Local<'_>, block: BlockId, route: &'a [BlockId]) -> &'a [BlockId] {
    let all = &trace.pred[block.0 as usize];
    if all.len() > 1 && let Some(i) = route.windows(2).position(|w| w[0] == block) { &route[i+1..i+2] }
    else { all }
}

pub(super) fn collect(body: &Body, trace: &Local<'_>, stack: Option<&Stack>, reg: RegId) -> Option<Vec<ReturnPath>> {
    if body.exits.is_empty() || body.exits.len() > 16 || body.blocks.len() > 128 { return None; }
    let stores = body.blocks.iter().flat_map(|b| &b.stores).any(|s| s.access.width == trace.abi.pointer_width
        && s.address.is_some_and(|a| matches!(a.base,Base::Static(_))) && s.source.is_some());
    if !stores && !body.exits.iter().any(|&id| body.conditional.get(&At::end(id))
        .is_some_and(|p| matches!(p.base, Base::Result(..)))) { return None; }
    let mut fuel = 1usize << 14;
    let mut paths = Vec::new();
    let mut pending: Vec<_> = body.exits.iter().map(|&id| vec![id]).collect();
    while let Some(mut route) = pending.pop() {
        loop {
            let end = *route.last()?;
            let pred = &trace.pred[end.0 as usize];
            if route.len() > 64 || paths.len() + pending.len() + pred.len() > 16 { return None; }
            // Straight-line wrappers can have loops before the returned call.
            // No need to enumerate predecessors of a known definition.
            if end == BlockId(0) || pred.len() != 1 || body.blocks[end.0 as usize].callee.is_some() {
                let mut s = Slice { trace, stack, route: &route, reads: BTreeMap::new(), indexed_addresses: BTreeMap::new(),
                    work: fuel, loss: None, loads: LoadMode::Addressed, guarded_edges: true };
                let mut value = s.register(At::end(route[0]), reg, 32, false);
                let mut global = None;
                if let Some(Path { base: Base::Load(load), offset: 0, .. }) = value && stores && end == BlockId(0) {
                    let &(p, _) = s.reads.get(&load)?;
                    let Base::Static(cell) = p.base else { return None };
                    if p.index.stride != 0 || p.offset != 0 { return None; }
                    let mut put = None;
                    for &id in &route {
                        for store in &body.blocks[id.0 as usize].stores {
                            let Some(addr) = store.address else { continue };
                            let Base::Static(base) = addr.base else { continue };
                            if base.checked_add_signed(addr.offset) != Some(cell) { continue; }
                            if put.is_some() || store.access.width != trace.abi.pointer_width || store.access.endian != Endian::Little
                                || addr.index.stride != 0 || !route.iter().take_while(|&&i| i != id).any(|&i| i == load.block)
                                    && (id != load.block || store.index >= load.index) { return None; }
                            let input = &trace.f.blocks[id.0 as usize].insts[store.index].args[1];
                            value = Some(s.operand(input, id, 32, false)?);
                            put = Some(At { block: id, index: store.index });
                        }
                    }
                    global = Some((cell,load,put));
                }
                fuel = s.work.checked_sub(1)?;
                if let Some(value) = value && value.index.stride == 0 && value.offset == 0
                    && (matches!(value.base, Base::Static(0)) || matches!(value.base, Base::Result(b,_) if route.contains(&b))
                        || matches!(global,Some((_,_,None)))) {
                    let mut projected = Vec::new();
                    if let Base::Result(b, _) = value.base {
                        let end = route.iter().position(|&id| id == b)?;
                        for &id in &route[..end] {
                            let call = &body.blocks[id.0 as usize];
                            if call.callee.is_none() && !call.indirect_call { continue; }
                            for &arg in trace.abi.args {
                                if call.argument(arg).is_none() && let Some(bound) = s.register(At::end(id),arg,24,false)
                                    && bound.base == value.base {
                                    projected.push((id,arg,bound));
                                }
                            }
                        }
                        fuel = s.work.checked_sub(1)?;
                        route.truncate(end + 1);
                    }
                    paths.push(ReturnPath { route, value, global, projected });
                    break;
                }
            }
            if pred.is_empty() || pred.iter().any(|id| route.contains(id)) { return None; }
            for &id in &pred[1..] { let mut path = route.clone(); path.push(id); pending.push(path); }
            route.push(pred[0]);
        }
    }
    Some(paths)
}
