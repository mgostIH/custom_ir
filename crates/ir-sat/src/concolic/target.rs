//! Reverse-CFG BFS target distances for target-directed concolic steering.
use std::collections::{BTreeMap, HashMap, VecDeque};

use ir_core::ast::{BlockId, ContextId, Function, Op, Operand, Term, TrapReason};
use ir_core::provenance::{Address, Site};

use super::{Candidate, Goal, block_of};

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TargetGoal {
    /// Reach the specified block in the root function (`None`) or a mapped callee.
    Block {
        function: Option<Address>,
        block: BlockId,
    },
    /// Reach the specified IR site in the root function (`None`) or a mapped callee.
    Site {
        function: Option<Address>,
        site: Site,
    },
    /// Match any of the supplied sub-goals (e.g. a guest PC lifted into multiple scopes).
    Any(Vec<TargetGoal>),
    /// Trigger any guest trap (`Op::Trap`, `Term::TrapExit`, or pure trap) other than
    /// `TrapReason::Unimplemented`. Requires `record_traps`.
    Trap,
}

impl TargetGoal {
    pub(crate) fn matches_site(&self, function: Option<Address>, site: Site) -> bool {
        match self {
            Self::Block {
                function: goal_fn,
                block,
            } => *goal_fn == function && block_of(site) == *block,
            Self::Site {
                function: goal_fn,
                site: goal_site,
            } => *goal_fn == function && site == *goal_site,
            Self::Any(goals) => goals.iter().any(|goal| goal.matches_site(function, site)),
            Self::Trap => false,
        }
    }

    pub(crate) fn matches_trap(&self) -> bool {
        match self {
            Self::Trap => true,
            Self::Any(goals) => goals.iter().any(Self::matches_trap),
            Self::Block { .. } | Self::Site { .. } => false,
        }
    }

    fn matches_block_seed(&self, scope: Option<Address>, bid: BlockId, block: &ir_core::ast::Block) -> bool {
        match self {
            Self::Block {
                function: goal_fn,
                block: goal_block,
            } => *goal_fn == scope && *goal_block == bid,
            Self::Site {
                function: goal_fn,
                site: goal_site,
            } => *goal_fn == scope && block_of(*goal_site) == bid,
            Self::Any(goals) => goals
                .iter()
                .any(|goal| goal.matches_block_seed(scope, bid, block)),
            Self::Trap => {
                matches!(block.term, Term::TrapExit(r) if r != TrapReason::Unimplemented)
                    || block
                        .insts
                        .iter()
                        .any(|inst| matches!(inst.op, Op::Trap(r) if r != TrapReason::Unimplemented))
            }
        }
    }
}

pub(crate) type ScopedBlock = (Option<Address>, BlockId);
pub(crate) type DistanceMap = HashMap<ScopedBlock, usize>;

fn const_call_target(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(ctx), Operand::Imm(pc)) = (context, target) else {
        return None;
    };
    Some(Address {
        context: ContextId(ctx.low_u64() as u32),
        pc: pc.low_u64(),
    })
}

pub(crate) fn compute_distances(
    root: &Function,
    callees: Option<&BTreeMap<Address, Function>>,
    call_returns: &BTreeMap<(Option<Address>, Site), Address>,
    goal: &TargetGoal,
) -> DistanceMap {
    let mut rev: HashMap<ScopedBlock, Vec<ScopedBlock>> = HashMap::new();
    let mut seeds = VecDeque::new();
    let mut distances = DistanceMap::new();

    let mut enqueue_seed = |key: ScopedBlock| {
        if let std::collections::hash_map::Entry::Vacant(entry) = distances.entry(key) {
            entry.insert(0);
            seeds.push_back(key);
        }
    };

    let mut visit_fn = |scope: Option<Address>, function: &Function| {
        for (idx, block) in function.blocks.iter().enumerate() {
            let bid = BlockId(idx as u32);
            let node = (scope, bid);
            if goal.matches_block_seed(scope, bid, block) {
                enqueue_seed(node);
            }
            match &block.term {
                Term::Jump(edge) => {
                    rev.entry((scope, edge.block)).or_default().push(node);
                }
                Term::BranchIf { yes, no, .. } => {
                    rev.entry((scope, yes.block)).or_default().push(node);
                    rev.entry((scope, no.block)).or_default().push(node);
                }
                Term::Call {
                    context,
                    target,
                    continuation,
                } => {
                    rev.entry((scope, continuation.block))
                        .or_default()
                        .push(node);
                    if let Some(callee_addr) = const_call_target(context, target)
                        && let Some(callee_fn) = callees.and_then(|map| map.get(&callee_addr))
                    {
                        let callee_scope = Some(callee_addr);
                        rev.entry((callee_scope, BlockId(0)))
                            .or_default()
                            .push(node);
                        let return_to = call_returns.get(&(scope, Site::Term(bid))).copied();
                        for (c_idx, c_block) in callee_fn.blocks.iter().enumerate() {
                            let c_node = (callee_scope, BlockId(c_idx as u32));
                            let returns_to_caller = matches!(c_block.term, Term::Return(_))
                                || matches!(
                                    (&c_block.term, return_to),
                                    (
                                        Term::IndirectJump {
                                            context: rc,
                                            target: rt,
                                        },
                                        Some(expected)
                                    ) if const_call_target(rc, rt) == Some(expected)
                                );
                            if returns_to_caller {
                                rev.entry((scope, continuation.block))
                                    .or_default()
                                    .push(c_node);
                            }
                        }
                    }
                }
                Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {}
            }
        }
    };

    visit_fn(None, root);
    if let Some(map) = callees {
        for (&addr, callee) in map {
            visit_fn(Some(addr), callee);
        }
    }

    while let Some(node) = seeds.pop_front() {
        let next_dist = distances[&node] + 1;
        if let Some(preds) = rev.get(&node) {
            for &pred in preds {
                if let std::collections::hash_map::Entry::Vacant(entry) = distances.entry(pred) {
                    entry.insert(next_dist);
                    seeds.push_back(pred);
                }
            }
        }
    }

    distances
}

pub(crate) fn candidate_distance(
    root: &Function,
    callees: Option<&BTreeMap<Address, Function>>,
    distances: &DistanceMap,
    candidate: &Candidate,
) -> usize {
    let function = match candidate.goal_function {
        None => Some(root),
        Some(addr) => callees.and_then(|map| map.get(&addr)),
    };
    let Some(function) = function else {
        return usize::MAX;
    };
    match candidate.goal {
        Goal::Branch(branch) => {
            let block_id = block_of(branch.site);
            let Some(block) = function.blocks.get(block_id.0 as usize) else {
                return usize::MAX;
            };
            let dest = match &block.term {
                Term::BranchIf { yes, no, .. } => {
                    if branch.taken {
                        yes.block
                    } else {
                        no.block
                    }
                }
                Term::Jump(_)
                | Term::Return(_)
                | Term::IndirectJump { .. }
                | Term::Call { .. }
                | Term::TrapExit(_) => block_id,
            };
            distances
                .get(&(candidate.goal_function, dest))
                .copied()
                .unwrap_or(usize::MAX)
        }
        Goal::Indirect(indirect) => distances
            .get(&(candidate.goal_function, block_of(indirect.site)))
            .copied()
            .unwrap_or(usize::MAX),
    }
}
