//! CFG ordering, widening, and bounded narrowing.

use super::RemainderUse;
use super::analysis::{Incoming, Scratch, Site, State, Users, ValueAnalysis};
use super::inputs::Assumptions;
use super::relations::Work as RelationWork;
use crate::fx::FxHashMap;
use ir_core::ast::{BlockId, Function};
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use ir_core::verified::VerifiedCfg;

const MIN_WORK: usize = 2_000_000;
const MAX_WORK: usize = 32_000_000;
const WIDEN_AFTER: u8 = 2;
const NARROW_PASSES: usize = 2;

pub(super) struct Budget(pub(super) usize);

pub(crate) const WORK_BUDGET_EXHAUSTED: &str = "value analysis exceeds work budget";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueError {
    WorkBudgetExhausted,
    Other(String),
}

impl std::fmt::Display for ValueError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::WorkBudgetExhausted => f.write_str(WORK_BUDGET_EXHAUSTED),
            Self::Other(message) => f.write_str(message),
        }
    }
}

impl From<ValueError> for String {
    fn from(error: ValueError) -> Self {
        error.to_string()
    }
}

impl Budget {
    pub(super) fn spend(&mut self, work: usize) -> Result<(), ValueError> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or(ValueError::WorkBudgetExhausted)?;
        Ok(())
    }
}

pub(super) fn analyze_bound_typed(
    f: &Function,
    cfg: VerifiedCfg<'_>,
    assumptions: Assumptions<'_, '_>,
) -> Result<ValueAnalysis, ValueError> {
    let mut budget = work_budget(f);
    budget.spend(cfg.dominance_work())?;
    run(f, cfg, &mut budget, assumptions, &[])
}

pub(super) fn analyze_bound(f: &Function, cfg: VerifiedCfg<'_>, assumptions: Assumptions<'_, '_>) -> Result<ValueAnalysis, String> {
    analyze_bound_typed(f, cfg, assumptions).map_err(Into::into)
}

pub(super) fn analyze_verified_with(
    f: &Function,
    assumptions: Assumptions<'_, '_>,
) -> Result<ValueAnalysis, String> {
    analyze_metered(f, &mut work_budget(f), assumptions, &[])
}

fn work_budget(f: &Function) -> Budget {
    // Each sweep copies a state per block and may scan another one per edge.
    // Scale with both; branch-heavy loops need more work than a straight line
    // with the same number of definitions. Keep the absolute cap.
    let (size, edges) = f.blocks.iter().fold((f.params.len(), 0usize), |(size, edges), b| {
        (size.saturating_add(b.params.len()).saturating_add(b.insts.len()),
            edges.saturating_add(b.term.edges().count()))
    });
    let work = f.blocks.len().saturating_add(edges)
        .saturating_mul(size).saturating_mul(12).clamp(MIN_WORK, MAX_WORK);
    Budget(work)
}

#[cfg(test)]
pub(super) fn analyze_with_budget(
    f: &Function,
    mut budget: Budget,
    assumptions: Assumptions<'_, '_>,
) -> Result<ValueAnalysis, String> {
    analyze_metered(f, &mut budget, assumptions, &[])
}

pub(super) fn analyze_metered(
    f: &Function,
    budget: &mut Budget,
    assumptions: Assumptions<'_, '_>,
    blocked: &[bool],
) -> Result<ValueAnalysis, String> {
    ir_core::verify::with_structural_cfg(f, budget, |b, w| b.spend(w).map_err(Into::into), |cfg, budget| run(f, cfg, budget, assumptions, blocked))
        .map_err(|e| e.to_string())?
        .map_err(Into::into)
}

fn run(
    f: &Function, cfg: VerifiedCfg<'_>, budget: &mut Budget,
    assumptions: Assumptions<'_, '_>, blocked: &[bool],
) -> Result<ValueAnalysis, ValueError> {
    let order: Vec<_> = cfg.reverse_postorder().iter().map(|id| id.0 as usize).collect();
    let mut rank = vec![0; order.len()];
    for (i, &id) in order.iter().enumerate() { rank[id] = i; }
    let dominance = cfg.dominance().clone();
    let mut definitions = FxHashMap::default();
    let mut casts = FxHashMap::default();
    budget.spend(f.params.len())?;
    for param in &f.params {
        definitions.insert(param.id, (param.width, Site::Function));
    }
    for (block, body) in f.blocks.iter().enumerate() {
        budget.spend(body.params.len() + body.insts.len())?;
        for (index, param) in body.params.iter().enumerate() {
            definitions.insert(param.id, (param.width, Site::Parameter(block, index)));
        }
        for (index, inst) in body.insts.iter().enumerate() {
            budget.spend(inst.results.len())?;
            if let (ir_core::ast::Op::ZExt(_) | ir_core::ast::Op::Trunc(_), [ir_core::ast::Operand::Value(id)]) = (&inst.op, inst.args.as_slice()) {
                casts.insert(inst.results[0].id, *id);
            }
            for result in &inst.results {
                definitions.insert(result.id, (result.width, Site::Instruction(block, index)));
            }
        }
    }

    let n = f.blocks.len();
    let mut remainder_calls = Vec::new();
    let ended = (0..n).map(|block| {
        let body = assumptions.returned_at(f, block);
        if let Some(summary) = body.filter(|summary| !summary.remainders.is_empty()) {
            remainder_calls.push((block, summary));
        }
        body.is_some_and(super::ReturnValues::never)
    }).collect();
    let mut analysis = ValueAnalysis {
        definitions,
        dominance,
        edges: Vec::new(),
        casts,
        guards: Vec::new(),
        order: Vec::new(),
        exits: vec![None; n],
        ended,
        spill_copies: FxHashMap::default(),
        remainder_uses: Vec::new(),
        users: Users::new(f, budget)?,
    };
    let mut entries = vec![None; n];
    entries[0] = Some(assumptions.entry());
    let mut pending = BinaryHeap::from([Reverse(0)]);
    let mut queued = vec![false; n];
    let mut backedge_updates = vec![0; n];
    let mut scratch = Scratch::default();
    let mut widened = false;
    while let Some(Reverse(priority)) = pending.pop() {
        let block = order[priority];
        queued[block] = false;
        if blocked.get(block) == Some(&true) { continue; }
        let entry = entries[block]
            .as_ref()
            .expect("only reached blocks are queued");
        budget.spend(entry.values.capacity() + entry.registers.len())?;
        let mut env = entry.clone();
        let body = &f.blocks[block];
        analysis.evaluate(body, &mut env, &mut scratch, budget, assumptions)?;

        for (edge, guard) in analysis.outgoing(f, block, &env) {
            budget.spend(1)?;
            let Some(guard) = guard else { continue };
            if analysis.ended[block] { continue; }
            let to = edge.block.0 as usize;
            // Removing edges backwards in DFS reverse postorder leaves an
            // acyclic graph. Give each target a few changing backedge joins
            // before widening, so small loops can converge without it.
            let backedge = rank[to] <= priority;
            let updates = &mut backedge_updates[to];
            let widen = backedge && *updates == WIDEN_AFTER;
            let incoming = Incoming {
                state: &env,
                guard: &guard,
                args: &edge.args,
                params: &f.blocks[to].params,
                widen,
                after_call: assumptions.after_call(f, block),
            };
            let changed = analysis.merge(
                to,
                &mut entries[to],
                incoming,
                &mut scratch.relations,
                budget,
            )?;
            if changed.values || changed.relations {
                widened |= widen && changed.values;
                if backedge && changed.values && *updates < WIDEN_AFTER {
                    *updates += 1;
                }
                if !queued[to] {
                    queued[to] = true;
                    pending.push(Reverse(rank[to]));
                }
            }
        }
        analysis.exits[block] = Some(env);
    }
    if widened {
        for _ in 0..NARROW_PASSES {
            narrow(
                f,
                &mut analysis,
                &order,
                &mut entries,
                &mut scratch,
                budget,
                assumptions,
            )?;
        }
    }
    // Exhausting the relation budget never publishes partial relational
    // results, and it does not discard the independently sound scalar facts.
    if scratch.relations.exhausted() {
        for state in analysis.exits.iter_mut().flatten() {
            state.relations.clear();
        }
    }
    for (block, body) in remainder_calls {
        if analysis.ended[block] { continue; }
        let Some(state) = analysis.exits[block].as_ref() else { continue };
        let begin = analysis.remainder_uses.len();
        for claim in body.remainder_claims() {
            if let Some((_, divisor_value)) = analysis.remainder_at_call(state, claim) {
                analysis.remainder_uses.push(RemainderUse { block: BlockId(block as u32), divisor_value, claim: claim.clone() });
            }
        }
        analysis.remainder_uses[begin..].sort_unstable_by_key(|site| site.claim.register);
    }
    // Freeze the exact post-narrowing arm decisions, not just destinations.
    analysis.bind_edges(f, cfg, budget)?;
    analysis.order = order;
    Ok(analysis)
}

pub(super) fn narrow(
    f: &Function,
    analysis: &mut ValueAnalysis,
    order: &[usize],
    entries: &mut [Option<State>],
    scratch: &mut Scratch,
    budget: &mut Budget,
    assumptions: Assumptions<'_, '_>,
) -> Result<(), ValueError> {
    // Collect every predecessor using the same snapshot. In particular, a later
    // backedge must not be missing when we replace a loop header's old facts.
    budget.spend(entries.len() + order.len())?;
    entries.fill_with(|| None);
    entries[0] = Some(assumptions.entry());
    for &block in order {
        let Some(env) = &analysis.exits[block] else {
            continue;
        };
        for (edge, guard) in analysis.outgoing(f, block, env) {
            budget.spend(1)?;
            let Some(guard) = guard else { continue };
            if analysis.ended[block] { continue; }
            let to = edge.block.0 as usize;
            analysis.merge(
                to,
                &mut entries[to],
                Incoming {
                    state: env,
                    guard: &guard,
                    args: &edge.args,
                    params: &f.blocks[to].params,
                    widen: false,
                    after_call: assumptions.after_call(f, block),
                },
                &mut scratch.relations,
                budget,
            )?;
        }
    }

    // The old exits cover every reachable concrete terminator. Therefore the
    // rebuilt entries cover every concrete arrival (including function entry),
    // and transfer covers every concrete exit again. Intersecting these two
    // overapproximations is descending even for a nonmonotone approximation.
    budget.spend(order.len())?;
    for &block in order {
        let Some(old) = &analysis.exits[block] else {
            continue;
        };
        let Some(mut env) = entries[block].take() else {
            analysis.exits[block] = None;
            continue;
        };
        analysis.evaluate(&f.blocks[block], &mut env, scratch, budget, assumptions)?;
        budget.spend(old.values.capacity())?;
        analysis.exits[block] = meet_exit(env, old, &mut scratch.relations);
    }
    Ok(())
}

fn meet_exit(mut env: State, old: &State, work: &mut RelationWork) -> Option<State> {
    for (&id, &value) in &old.values {
        match env.values.entry(id) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                *entry.get_mut() = value.intersect(*entry.get())?;
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(value);
            }
        }
    }
    for (&reg, &prior) in &old.registers {
        match env.registers.entry(reg) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                let next = entry.get_mut();
                next.value = next.value.intersect(prior.value)?;
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(prior);
            }
        }
    }
    env.relations.meet(&old.relations, work);
    env.preserves_entry_sp |= old.preserves_entry_sp;
    Some(env)
}
