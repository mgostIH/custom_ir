//! Pruned SSA for ABI-private stack spill webs; this is not a flat-memory rewrite.
use std::collections::{HashMap, HashSet};

use arch_common::Abi;
use ir_core::{ast::*, provenance::{Provenance, Site}, verify::verify};

use crate::frame::{self, FrameContract, ScopedSlot, SlotKind, SlotLifetime};

const MAX_WORK: usize = 1 << 22;

struct Budget(usize);

impl Budget {
    fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self.0.checked_sub(work).ok_or("stack promotion exceeds work budget")?;
        Ok(())
    }
}

/// Promote proved local spills in place and remap their surviving event/exit sources.
/// `source` must index this exact function; a partial (including empty) map is permitted.
///
/// This opts into [`FrameContract::AbiPrivateLocals`] **and** the
/// [`crate::view::PRIVATE_STACK_CONTRACT`]: the removed accesses touch mapped, nonfaulting
/// private plain RAM, unobserved by the caller, host, or any unrelated access, **including
/// reads**. In strict flat memory an address supplied as an argument can alias a spill even
/// if it has no stack-derived SSA operands. Do not use this pass under that contract.
///
/// No entry loads are invented: a web reached by entry memory is left intact. The original
/// function is unchanged if planning or verification fails.
pub fn promote(f: &mut Function, source: &Provenance, abi: &Abi<'_>) -> Result<Provenance, String> {
    promote_bounded(f, source, abi, Budget(MAX_WORK))
}

fn promote_bounded(
    f: &mut Function,
    source: &Provenance,
    abi: &Abi<'_>,
    mut budget: Budget,
) -> Result<Provenance, String> {
    budget.spend(f.blocks.len())?;
    budget.spend(f.params.len())?;
    budget.spend(f.returns.len())?;
    budget.spend(source.len())?;
    for block in &f.blocks {
        budget.spend(block.params.len())?;
        budget.spend(block.insts.len())?;
        for inst in &block.insts {
            budget.spend(inst.args.len())?;
            budget.spend(inst.results.len())?;
        }
        for edge in block.term.edges() {
            budget.spend(edge.args.len())?;
        }
        if let Term::Return(args) = &block.term {
            budget.spend(args.len())?;
        }
    }
    verify(f)?;
    for &site in source.keys() {
        let valid = match site {
            Site::Inst(block, index) => f.blocks.get(block.0 as usize).is_some_and(|b| index < b.insts.len()),
            Site::Term(block) => (block.0 as usize) < f.blocks.len(),
        };
        if !valid {
            return Err(format!("stack promotion source site {site:?} is out of bounds"));
        }
    }
    let frame = frame::recover_verified(f, abi, FrameContract::AbiPrivateLocals, None)?;
    // Frame webs deliberately permit terminal traps, which can still observe the stores.
    if f.blocks.iter().any(|b| matches!(b.term, Term::TrapExit(_))) {
        return Ok(source.clone());
    }
    let mut candidates = frame.scoped.iter().filter(|web| {
        let slot = frame.slot_for_web(web);
        slot.kind == SlotKind::Local && slot.lifetime == SlotLifetime::NonEscaping
            && !web.has_entry && !web.reads.is_empty() && !web.writes.is_empty()
            && eligible(f, web, abi.stack_alignment)
    }).peekable();
    if candidates.peek().is_none() {
        return Ok(source.clone());
    }

    let cfg = Cfg::new(f, &mut budget)?;
    let mut plan = Plan::new(f.blocks.len());
    let mut states = vec![BlockState::default(); f.blocks.len()];
    let mut work = Vec::new();
    for web in candidates {
        budget.spend(states.len())?;
        budget.spend(web.reads.len() + web.writes.len())?;
        states.fill(BlockState::default());
        plan.web(f, &cfg, web, &mut states, &mut work, &mut budget)?;
    }
    plan.resolve_aliases(&mut budget)?;
    let (mut result, map) = plan.apply(f, source);
    let map = ir_passes::cleanup_with_sources(&mut result, &map)?.provenance;
    *f = result;
    Ok(map)
}

fn eligible(f: &Function, web: &ScopedSlot, sp_align: u16) -> bool {
    let bits = web.width.bits();
    if !bits.is_multiple_of(8) || web.offset > -i64::from(bits / 8) {
        return false;
    }
    let mut endian = None;
    web.writes.iter().chain(&web.reads).all(|&site| {
        let (Op::ReadMem(access) | Op::WriteMem(access)) = at(f, site).op else {
            unreachable!("frame access must be ordinary memory");
        };
        access.width == web.width
            && access.endian == *endian.get_or_insert(access.endian)
            && u64::from(access.align) <= web.alignment(sp_align)
            && web.offset.rem_euclid(i64::from(access.align)) == 0
    })
}

fn site_index(site: Site) -> (usize, usize) {
    match site {
        Site::Inst(block, index) => (block.0 as usize, index),
        Site::Term(_) => unreachable!("frame access must be an instruction"),
    }
}

fn at(f: &Function, site: Site) -> &Inst {
    let (block, index) = site_index(site);
    &f.blocks[block].insts[index]
}

#[derive(Clone, Copy)]
struct Pred {
    block: usize,
    edge: usize,
    previous: Option<usize>,
}

struct Cfg {
    order: Vec<usize>,
    idom: Vec<usize>,
    frontiers: Vec<Vec<usize>>,
    heads: Vec<Option<usize>>,
    incoming: Vec<Pred>,
}

impl Cfg {
    fn new(f: &Function, budget: &mut Budget) -> Result<Self, String> {
        let n = f.blocks.len();
        budget.spend(n)?;
        let mut cfg = Self {
            order: Vec::with_capacity(n), idom: vec![n; n], frontiers: vec![Vec::new(); n],
            heads: vec![None; n], incoming: Vec::with_capacity(n - 1),
        };
        let mut seen = vec![false; n];
        seen[0] = true;
        let mut stack = vec![(0, f.blocks[0].term.edges().enumerate())];
        while let Some((from, edges)) = stack.last_mut() {
            if let Some((edge, dest)) = edges.next() {
                budget.spend(1)?;
                let to = dest.block.0 as usize;
                let previous = cfg.heads[to].replace(cfg.incoming.len());
                cfg.incoming.push(Pred { block: *from, edge, previous });
                if !seen[to] {
                    seen[to] = true;
                    stack.push((to, f.blocks[to].term.edges().enumerate()));
                }
            } else {
                cfg.order.push(*from);
                stack.pop();
            }
        }
        cfg.order.reverse();
        let mut rank = vec![0; n];
        for (index, &block) in cfg.order.iter().enumerate() {
            rank[block] = index;
        }
        // Intersect known dominator chains in reverse postorder until stable.
        cfg.idom[0] = 0;
        loop {
            budget.spend(n - 1)?;
            let mut changed = false;
            for &block in &cfg.order[1..] {
                let mut parent = n;
                for pred in cfg.preds(block) {
                    budget.spend(1)?;
                    let mut from = pred.block;
                    if cfg.idom[from] == n {
                        continue;
                    }
                    if parent == n {
                        parent = from;
                        continue;
                    }
                    while parent != from {
                        budget.spend(1)?;
                        if rank[parent] > rank[from] {
                            parent = cfg.idom[parent];
                        } else {
                            from = cfg.idom[from];
                        }
                    }
                }
                changed |= cfg.idom[block] != parent;
                cfg.idom[block] = parent;
            }
            if !changed {
                break;
            }
        }
        // Walk each incoming edge back to the join's immediate dominator. A runner visited
        // for this join has already contributed the entire remaining path.
        let mut visited = vec![n; n];
        for join in 1..n {
            let mut edge = cfg.heads[join];
            while let Some(index) = edge {
                let pred = cfg.incoming[index];
                edge = pred.previous;
                let mut runner = pred.block;
                while runner != cfg.idom[join] && visited[runner] != join {
                    budget.spend(1)?;
                    visited[runner] = join;
                    cfg.frontiers[runner].push(join);
                    runner = cfg.idom[runner];
                }
            }
        }
        Ok(cfg)
    }

    fn preds(&self, block: usize) -> impl Iterator<Item = Pred> + '_ {
        std::iter::successors(self.heads[block], move |&edge| self.incoming[edge].previous)
            .map(move |edge| self.incoming[edge])
    }
}

#[derive(Clone, Copy)]
enum Cell<'f> {
    Store(&'f Operand),
    Phi(ValueId),
}

impl Cell<'_> {
    fn operand(self) -> Operand {
        match self {
            Self::Store(value) => value.clone(),
            Self::Phi(id) => Operand::Value(id),
        }
    }
}

#[derive(Clone, Copy, Default)]
struct BlockState<'f> {
    store: Option<&'f Operand>,
    live_in: bool,
    phi: Option<ValueId>,
    in_value: Option<Cell<'f>>,
    out: Option<Cell<'f>>,
}

struct Plan {
    params: Vec<Vec<Binding>>,
    args: Vec<[Vec<Operand>; 2]>,
    remove: Vec<Vec<usize>>,
    aliases: HashMap<ValueId, Operand>,
    used: Option<HashSet<ValueId>>,
    next_id: u64,
}

impl Plan {
    fn new(n: usize) -> Self {
        Self {
            params: vec![Vec::new(); n], args: vec![Default::default(); n],
            remove: vec![Vec::new(); n], aliases: HashMap::new(), used: None, next_id: 0,
        }
    }

    fn fresh(&mut self, f: &Function) -> Result<ValueId, String> {
        let used = self.used.get_or_insert_with(|| {
            f.params.iter().chain(f.blocks.iter().flat_map(|b| {
                b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
            })).map(|binding| binding.id).collect()
        });
        // Allocate in gaps: even the largest u32 is a legal existing SSA identifier.
        loop {
            let id = ValueId(u32::try_from(self.next_id).map_err(|_| "SSA identifier space exhausted")?);
            self.next_id += 1;
            if !used.contains(&id) {
                return Ok(id);
            }
        }
    }

    fn web<'f>(
        &mut self, f: &'f Function, cfg: &Cfg, web: &ScopedSlot, states: &mut [BlockState<'f>],
        work: &mut Vec<usize>, budget: &mut Budget,
    ) -> Result<(), String> {
        for &write in &web.writes {
            let (block, index) = site_index(write);
            states[block].store = Some(&at(f, write).args[1]);
            self.remove[block].push(index);
        }
        // Reads before their first local store seed liveness. A predecessor store kills
        // that requirement on its own input, but still supplies its outgoing SSA value.
        for (read, write) in local_defs(web) {
            let (block, _) = site_index(read);
            if write.is_none() && !std::mem::replace(&mut states[block].live_in, true) {
                work.push(block);
            }
        }
        while let Some(block) = work.pop() {
            for pred in cfg.preds(block) {
                budget.spend(1)?;
                let state = &mut states[pred.block];
                if state.store.is_none() && !std::mem::replace(&mut state.live_in, true) {
                    work.push(pred.block);
                }
            }
        }
        if states[0].live_in {
            return Err("stack web requires an uninitialized entry value".into());
        }

        // Insert pruned phis at the iterated dominance frontier of the relevant stores.
        for (block, state) in states.iter().enumerate() {
            if state.store.is_some() {
                work.push(block);
            }
        }
        while let Some(block) = work.pop() {
            for &join in &cfg.frontiers[block] {
                budget.spend(1)?;
                let state = &mut states[join];
                if state.live_in && state.phi.is_none() {
                    let id = self.fresh(f)?;
                    self.params[join].push(Binding { id, width: web.width });
                    state.phi = Some(id);
                    if state.store.is_none() {
                        work.push(join);
                    }
                }
            }
        }

        // An immediate dominator precedes its children in reverse postorder. This is the
        // standard SSA rename, with the last store as a block's outgoing definition.
        for &block in &cfg.order {
            let input = states[block].phi.map(Cell::Phi).or(states[cfg.idom[block]].out);
            let state = &mut states[block];
            state.in_value = input;
            state.out = state.store.map(Cell::Store).or(input);
        }
        for (read, write) in local_defs(web) {
            let (block, index) = site_index(read);
            let cell = write.map(|site| Cell::Store(&at(f, site).args[1])).or(states[block].in_value)
                .ok_or("stack load has no reaching SSA definition")?;
            self.aliases.insert(at(f, read).results[0].id, cell.operand());
            self.remove[block].push(index);
        }
        for (block, state) in states.iter().enumerate() {
            if state.phi.is_some() {
                for pred in cfg.preds(block) {
                    budget.spend(1)?;
                    let value = states[pred.block].out.ok_or("stack edge has no reaching SSA definition")?;
                    self.args[pred.block][pred.edge].push(value.operand());
                }
            }
        }
        Ok(())
    }

    fn resolve_aliases(&mut self, budget: &mut Budget) -> Result<(), String> {
        // Loads can be used as stores, even across webs. The original dominance order
        // makes such aliases acyclic: any loop-carried dependency is broken by a phi.
        let ids: Vec<_> = self.aliases.keys().copied().collect();
        let mut path = Vec::new();
        for id in ids {
            let mut value = &self.aliases[&id];
            while let Operand::Value(next) = value
                && let Some(alias) = self.aliases.get(next)
            {
                budget.spend(1)?;
                path.push(*next);
                value = alias;
            }
            if !path.is_empty() {
                let value = value.clone();
                self.aliases.insert(id, value.clone());
                for alias in path.drain(..) {
                    self.aliases.insert(alias, value.clone());
                }
            }
        }
        Ok(())
    }

    fn apply(self, f: &Function, source: &Provenance) -> (Function, Provenance) {
        let Plan { params, args, remove, aliases, .. } = self;
        let replace = |arg: &Operand| match arg {
            Operand::Value(id) => aliases.get(id).unwrap_or(arg).clone(),
            Operand::Imm(_) => arg.clone(),
        };
        let mut provenance = Provenance::new();
        let blocks = f.blocks.iter().zip(params).zip(args).zip(remove).enumerate()
            .map(|(block, (((body, params), args), mut remove))| {
                let id = BlockId(block as u32);
                let mut sites = source.range(Site::Inst(id, 0)..Site::Inst(id, body.insts.len())).peekable();
                remove.sort_unstable();
                let mut insts = Vec::with_capacity(body.insts.len() - remove.len());
                let mut remove = remove.into_iter().peekable();
                for (index, inst) in body.insts.iter().enumerate() {
                    let site = Site::Inst(id, index);
                    let origin = sites.next_if(|&(&old, _)| old == site).map(|(_, origin)| origin);
                    if remove.next_if_eq(&index).is_some() {
                        continue;
                    }
                    if let Some(origin) = origin && !inst.op.is_total_pure() {
                        provenance.insert(Site::Inst(id, insts.len()), origin.clone());
                    }
                    insts.push(Inst {
                        results: inst.results.clone(), op: inst.op.clone(),
                        args: inst.args.iter().map(replace).collect(),
                    });
                }
                let mut term = body.term.clone();
                for (edge, args) in term.edges_mut().zip(args) {
                    edge.args.extend(args);
                }
                term.visit_operands_mut(|arg| {
                    if let Operand::Value(id) = arg && let Some(alias) = aliases.get(id) {
                        *arg = alias.clone();
                    }
                });
                if let Some(origin) = source.get(&Site::Term(id)) {
                    provenance.insert(Site::Term(id), origin.clone());
                }
                Block { params: body.params.iter().copied().chain(params).collect(), insts, term }
            }).collect();
        (Function { name: f.name.clone(), params: f.params.clone(), returns: f.returns.clone(), blocks }, provenance)
    }
}

// Frame recovery emits both lists in site order. Walk them once per sweep to find the
// closest preceding local store or indicate a read of block input.
fn local_defs(web: &ScopedSlot) -> impl Iterator<Item = (Site, Option<Site>)> + '_ {
    let mut stores = web.writes.iter().copied().peekable();
    let mut last = None;
    web.reads.iter().map(move |&read| {
        while let Some(write) = stores.next_if(|&write| write < read) {
            last = Some(write);
        }
        (read, last.filter(|&write| site_index(read).0 == site_index(write).0))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_budget_cannot_publish_partial_spill_promotion() -> Result<(), String> {
        let original = ir_core::text::parse("fn @bounded() -> bv32 {
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, 8:bv32
                write_mem[bv32, le, align=4] %slot, 23:bv32
                %value: bv32 = read_mem[bv32, le, align=4] %slot
                ret %value
        }")?;
        let mut f = original.clone();
        let map = Provenance::new();
        // Exactly enough to index and verify this input, not enough to build its SSA plan.
        let error = promote_bounded(&mut f, &map, &arch_gba::AAPCS, Budget(15)).expect_err("insufficient work budget");
        assert!(error.contains("work budget"));
        assert_eq!(f, original);
        promote(&mut f, &map, &arch_gba::AAPCS)?;
        assert_ne!(f, original);
        Ok(())
    }
}
