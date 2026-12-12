//! Register transfer over verified bodies. Recursion is solved over finite
//! witnesses (reads, opaque observations, and returns that carry the entry
//! value), never by assuming a recursive call returns or kills anything.
use std::{collections::{BTreeMap, BTreeSet}, ops::Range, sync::Arc};

use ir_core::{ast::*, memory::{MemoryContract, RegisterEffect}, provenance::Address};

use super::{Effects, summarize::Work};
use crate::{frame::Frame, module::components::callee_first, value::{AbsVal, ValueAnalysis, before_register_write}};

const MAX_WORK: usize = 2_000_000;

#[derive(Clone, Copy)]
pub(crate) enum Target<'a> {
    Resident(usize),
    Imported(&'a Effects),
    Footprint(&'a Effects),
    Unknown,
}

#[derive(Clone, Copy)]
pub(super) struct CallTarget<'a> {
    pub(super) target: Target<'a>,
    pub(super) open: bool,
    pub(super) mode_matches: bool,
}

impl<'a> CallTarget<'a> {
    pub(super) const fn unconditioned(target: Target<'a>) -> Self {
        Self { target, open: false, mode_matches: true }
    }

    fn control(self, graph: &Graph<'_>, control: &[Control]) -> Control {
        let mut child = match self.target {
            Target::Resident(callee) => control[graph.entries[callee]],
            Target::Imported(e) => Control {
                can_return: e.can_return,
                opaque: !e.register_transfer_safe(),
                inputs_open: self.open,
                direct_inputs_incomplete: e.direct_inputs_incomplete,
            },
            Target::Footprint(_) | Target::Unknown => Control {
                can_return: true,
                opaque: true,
                inputs_open: true,
                ..Control::default()
            },
        };
        if self.open && matches!(self.target, Target::Resident(_)) {
            child.opaque = true;
            child.inputs_open = true;
        }
        if !self.mode_matches {
            child.can_return = false;
            child.opaque = true;
            child.inputs_open = true;
            child.direct_inputs_incomplete = false;
        }
        child
    }
}

pub(super) enum Callees<'a, T = std::iter::Empty<DispatchTarget<'a>>> {
    Direct(CallTarget<'a>),
    /// Execute the pure trampoline before entering one of the modeled targets.
    Dispatch { prefix: DispatchPrefix<'a>, targets: T },
}

impl<'a> Callees<'a> {
    fn direct(target: CallTarget<'a>) -> Self {
        Self::Direct(target)
    }
}

#[derive(Clone, Copy)]
pub(super) struct DispatchTarget<'a> {
    pub(super) address: Option<Address>,
    pub(super) call: CallTarget<'a>,
}

#[derive(Clone, Copy)]
pub(super) struct DispatchPrefix<'a> {
    pub(super) target: Target<'a>,
    /// The graph or imported summary did not cover all of the prefix.
    pub(super) open: bool,
}

impl DispatchPrefix<'_> {
    fn entry(self, graph: &Graph<'_>) -> Option<usize> {
        match self.target {
            Target::Resident(body) => Some(graph.entries[body]),
            Target::Imported(_) | Target::Footprint(_) | Target::Unknown => None,
        }
    }

    fn control(self, graph: &Graph<'_>, control: &[Control]) -> Control {
        // The only opaque exits of a recognized pure trampoline are its
        // dispatches. They are the returns of the prefix, not observations.
        let incomplete = match self.target {
            Target::Resident(body) => control[graph.entries[body]].direct_inputs_incomplete,
            Target::Imported(e) => e.direct_inputs_incomplete,
            Target::Footprint(_) | Target::Unknown => true,
        };
        let open = self.open || incomplete;
        Control {
            can_return: open || self.entry(graph).is_none_or(|entry| control[entry].inputs_open),
            opaque: open,
            inputs_open: open,
            direct_inputs_incomplete: incomplete,
        }
    }
}

#[derive(Clone, Copy)]
enum End<'a> {
    Edges,
    NormalExit,
    OpaqueExit { open: bool },
    IndirectExit,
    Call(CallTarget<'a>),
    Dispatch { first: usize, last: usize, prefix: DispatchPrefix<'a> },
}

#[derive(Clone, Copy)]
enum Access {
    Read(RegId, bool),
    Write(RegId),
    Observe,
}

struct Block<'a> {
    predecessors: Option<usize>,
    successors: [Option<usize>; 2],
    accesses: Range<usize>,
    end: End<'a>,
    local_open: bool,
}

#[derive(Default)]
pub(crate) struct Graph<'a> {
    blocks: Vec<Block<'a>>,
    dispatch_targets: Vec<DispatchTarget<'a>>,
    accesses: Vec<Access>,
    entries: Vec<usize>,
    predecessors: Vec<(usize, Option<usize>)>,
    bank: BTreeSet<RegId>,
    scanned: usize,
}

#[derive(Default)]
pub(crate) struct Summary {
    pub(crate) inputs: BTreeSet<RegId>,
    pub(crate) direct_inputs: BTreeSet<RegId>,
    pub(crate) direct_inputs_incomplete: bool,
    pub(crate) inputs_open: bool,
    pub(crate) raw_inputs: BTreeSet<RegId>,
    pub(crate) kills: BTreeSet<RegId>,
    pub(crate) opaque_overwritten: BTreeSet<RegId>,
    pub(crate) can_return: bool,
    pub(super) dispatch_writes: Option<Arc<DispatchWrites>>,
    pub(crate) opaque: bool,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Control {
    can_return: bool,
    opaque: bool,
    inputs_open: bool,
    direct_inputs_incomplete: bool,
}

impl Control {
    /// Lack of a modeled return is conclusive only on closed paths.
    fn can_continue(self) -> bool {
        self.can_return || self.inputs_open
    }

    fn join(&mut self, other: Self) {
        self.can_return |= other.can_return;
        self.opaque |= other.opaque;
        self.inputs_open |= other.inputs_open;
        self.direct_inputs_incomplete |= other.direct_inputs_incomplete;
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Witnesses {
    reads: u64,
    unwritten: u64,
    opaque: u64,
}

struct Local {
    raw_reads: u64,
    reported_reads: u64,
    direct_reads: u64,
    opaque: u64,
    pass: u64,
    external_raw: Witnesses,
    external_reported_reads: u64,
    external_direct_reads: u64,
    external_pass: u64,
    import_direct: bool,
}

type ExitBounds = [Option<AbsVal>; 2];

fn exit_bounds(f: &Function, ranges: &ValueAnalysis, block: BlockId) -> ExitBounds {
    let Term::IndirectJump { context, target } = &f.blocks[block.0 as usize].term else { unreachable!() };
    [ranges.operand(block, context), ranges.operand(block, target)]
}

fn matches_address([context, pc]: ExitBounds, address: Address) -> bool {
    context.is_none_or(|bound| bound.contains(u64::from(address.context.0)))
        && pc.is_none_or(|bound| bound.contains(address.pc))
}

#[derive(Debug, PartialEq, Eq)]
struct DispatchExit {
    address: ExitBounds,
    entry_facts: Vec<(RegId, AbsVal)>,
}

impl DispatchExit {
    fn collect(
        f: &Function, ranges: &ValueAnalysis, block: BlockId, entry_reads: &[(RegId, Operand)], budget: &mut usize,
    ) -> Option<Self> {
        *budget = budget.checked_sub(1 + entry_reads.len())?;
        let entry_facts = entry_reads.iter().filter_map(|(reg, operand)| {
            let bound = ranges.operand(block, operand)?;
            (bound != AbsVal::top(bound.width())).then_some((*reg, bound))
        }).collect();
        Some(Self { address: exit_bounds(f, ranges, block), entry_facts })
    }

    fn matches(
        &self, address: Address, caller: Option<(&ValueAnalysis, BlockId)>, budget: &mut usize,
    ) -> Option<bool> {
        if !matches_address(self.address, address) { return Some(false); }
        let Some((ranges, block)) = caller else { return Some(true); };
        *budget = budget.checked_sub(self.entry_facts.len())?;
        Some(self.entry_facts.iter().all(|&(reg, bound)| {
            ranges.register(block, reg).is_none_or(|value| {
                value.width() != bound.width() || value.intersect(bound).is_some()
            })
        }))
    }
}

fn matches_exit(
    exits: &[DispatchExit], address: Address, caller: Option<(&ValueAnalysis, BlockId)>, budget: &mut usize,
) -> Option<bool> {
    *budget = budget.checked_sub(exits.len())?;
    for exit in exits {
        if exit.matches(address, caller, budget)? { return Some(true); }
    }
    Some(false)
}

/// A separate control-flow projection for each written lane: only paths
/// still carrying that lane's entry value can contribute an exit. Match
/// both the dispatched address and facts about incoming register values.
#[derive(Debug, PartialEq, Eq)]
pub struct DispatchWrites {
    exits: Vec<DispatchExit>,
    unwritten: Vec<(RegId, Vec<DispatchExit>)>,
}

impl DispatchWrites {
    fn overwritten(
        &self, address: Address, caller: Option<(&ValueAnalysis, BlockId)>, slab: &[RegId], budget: &mut usize,
    ) -> Option<u64> {
        *budget = budget.checked_sub(self.unwritten.len())?;
        if !matches_exit(&self.exits, address, caller, budget)? {
            // A mismatch with the caller's target list isn't a proof.
            return Some(0);
        }
        let mut written = 0;
        for (reg, exits) in &self.unwritten {
            if let Ok(i) = slab.binary_search(reg) && !matches_exit(exits, address, caller, budget)? {
                written |= 1 << i;
            }
        }
        Some(written)
    }
}

#[derive(Default)]
struct PrefixFlow {
    incoming: Vec<Option<u64>>,
    exits: Vec<(ExitBounds, u64)>,
}

impl PrefixFlow {
    /// Propagate entry values forward through the pure prefix. A reachable
    /// exit with no carry still matters when matching a destination.
    fn collect(
        &mut self, graph: &Graph<'_>, body: usize, slab: &[RegId],
        (work, budget): (&mut Work, &mut usize),
        bounds: &impl Fn(usize, BlockId) -> ExitBounds,
    ) -> Option<bool> {
        let nodes = graph.body_blocks(body);
        *budget = budget.checked_sub(nodes.len())?;
        self.incoming.clear();
        self.incoming.resize(nodes.len(), None);
        self.exits.clear();
        self.incoming[0] = Some(u64::MAX >> (u64::BITS as usize - slab.len()));
        work.push(nodes.start);
        let mut complete = true;
        while let Some(n) = work.pop() {
            let block = &graph.blocks[n];
            *budget = budget.checked_sub(1)?;
            complete &= !block.local_open;
            match block.end {
                End::Edges => {
                    let pass = self.after_accesses(graph, n, nodes.start, slab, budget, &mut complete)?;
                    for next in block.successors.into_iter().flatten() {
                        let incoming = &mut self.incoming[next - nodes.start];
                        let joined = Some(incoming.unwrap_or(0) | pass);
                        if *incoming != joined {
                            *incoming = joined;
                            work.push(next);
                        }
                    }
                }
                End::IndirectExit => {}
                End::NormalExit | End::OpaqueExit { .. } | End::Call(_) | End::Dispatch { .. } => complete = false,
            }
        }
        if !complete { return Some(false); }
        *budget = budget.checked_sub(nodes.len())?;
        for n in nodes.clone() {
            if matches!(graph.blocks[n].end, End::IndirectExit) && self.incoming[n - nodes.start].is_some() {
                let pass = self.after_accesses(graph, n, nodes.start, slab, budget, &mut complete)?;
                self.exits.push((bounds(body, BlockId((n - nodes.start) as u32)), pass));
            }
        }
        Some(complete && !self.exits.is_empty())
    }

    fn after_accesses(
        &self, graph: &Graph<'_>, node: usize, entry: usize, slab: &[RegId], budget: &mut usize,
        complete: &mut bool,
    ) -> Option<u64> {
        let mut pass = self.incoming[node - entry].expect("only reached prefix nodes are processed");
        let accesses = &graph.accesses[graph.blocks[node].accesses.clone()];
        *budget = budget.checked_sub(accesses.len())?;
        for access in accesses {
            match *access {
                Access::Read(..) => {}
                Access::Write(reg) => {
                    if let Ok(i) = slab.binary_search(&reg) { pass &= !(1 << i); }
                }
                Access::Observe => *complete = false,
            }
        }
        Some(pass)
    }

    fn for_target(&self, address: Option<Address>, pooled: u64) -> u64 {
        let Some(address) = address else { return pooled; };
        let mut matched = false;
        let mut pass = 0;
        for &(bounds, carried) in &self.exits {
            if matches_address(bounds, address) {
                matched = true;
                pass |= carried;
            }
        }
        // Unknown destinations can match any target. If nothing matched, do
        // not use an inconsistency between the target list and CFG as proof.
        if matched { pass } else { pooled }
    }
}

struct Schedule {
    components: Vec<Vec<usize>>,
    owner: Vec<usize>,
}

fn mask(set: &BTreeSet<RegId>, slab: &[RegId]) -> u64 {
    set.range(slab[0]..=slab[slab.len() - 1]).fold(0, |bits, reg| {
        bits | (1 << slab.binary_search(reg).expect("register bank includes external facts"))
    })
}

/// What discovery established about one function's transfers.
#[derive(Clone, Copy)]
pub(crate) struct Exits<'d> {
    /// The function has unresolved local transfers.
    pub incomplete: bool,
    /// Indirect terminators proved to have no feasible target (unreachable).
    pub dead: &'d dyn Fn(BlockId) -> bool,
}

impl<'a> Graph<'a> {
    pub(crate) fn track(&mut self, regs: impl Iterator<Item = RegId>) {
        self.bank.extend(regs);
    }

    pub(crate) fn add(
        &mut self, f: &Function, ranges: Option<&ValueAnalysis>, frame: Option<&Frame>,
        memory: MemoryContract, exits: Exits<'_>, mut target: impl FnMut(BlockId) -> Target<'a>,
    ) {
        self.add_for_effects(f, ranges, frame, memory, exits, None, |id| {
            Callees::direct(CallTarget::unconditioned(target(id)))
        });
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn add_for_effects<T: IntoIterator<Item = DispatchTarget<'a>>>(
        &mut self, f: &Function, ranges: Option<&ValueAnalysis>, frame: Option<&Frame>,
        memory: MemoryContract, exits: Exits<'_>, fixed_bit: Option<bool>,
        mut target: impl FnMut(BlockId) -> Callees<'a, T>,
    ) {
        if self.scanned > MAX_WORK { return; }
        self.scanned = f.blocks.iter().fold(self.scanned, |n, b| n.saturating_add(1 + b.insts.len()));
        let Some(mut remaining) = MAX_WORK.checked_sub(self.scanned) else { return; };
        let entry = self.blocks.len();
        self.entries.push(entry);
        for (i, block) in f.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            let start = self.accesses.len();
            let mut local_open = i == 0 && exits.incomplete;
            if i == 0 && exits.incomplete { self.accesses.push(Access::Observe); }
            for (j, inst) in block.insts.iter().enumerate() {
                local_open |= matches!(inst.op, Op::Trap(TrapReason::Unimplemented));
                let access = match inst.op {
                    Op::ReadReg(r, _) => Access::Read(r, frame.is_some_and(|frame| {
                        frame.save_reads.contains(&ir_core::provenance::Site::Inst(id, j))
                    })),
                    Op::WriteReg(r, _) => Access::Write(r),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadMem(_)
                    | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_)
                    | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        if memory.register_effect(&inst.op) == RegisterEffect::Preserve { continue; }
                        Access::Observe
                    }
                };
                if let Access::Read(r, _) | Access::Write(r) = access { self.bank.insert(r); }
                self.accesses.push(access);
            }
            let end = match &block.term {
                Term::Return(_) => End::NormalExit,
                Term::IndirectJump { .. } if frame.is_some_and(|frame| frame.machine_returns.contains_key(&id)) => End::NormalExit,
                // A transfer proved to have no feasible target is never taken: no exit.
                Term::IndirectJump { .. } if (exits.dead)(id) => End::Edges,
                Term::IndirectJump { .. } if fixed_bit.is_some()
                    && frame.and_then(|frame| frame.fixed_returns.get(&id)).copied() == fixed_bit => End::NormalExit,
                Term::IndirectJump { .. } => End::IndirectExit,
                Term::TrapExit(reason) => End::OpaqueExit { open: *reason == TrapReason::Unimplemented },
                Term::Call { .. } => match target(id) {
                    Callees::Direct(target) => {
                        self.track_target(target.target);
                        End::Call(target)
                    }
                    Callees::Dispatch { prefix, targets } => {
                        let Some(left) = remaining.checked_sub(1) else {
                            self.scanned = MAX_WORK + 1;
                            return;
                        };
                        remaining = left;
                        self.track_target(prefix.target);
                        let first = self.dispatch_targets.len();
                        for target in targets {
                            let Some(left) = remaining.checked_sub(1) else {
                                self.scanned = MAX_WORK + 1;
                                return;
                            };
                            remaining = left;
                            self.track_target(target.call.target);
                            self.dispatch_targets.push(target);
                        }
                        End::Dispatch { first, last: self.dispatch_targets.len(), prefix }
                    }
                },
                Term::BranchIf { .. } | Term::Jump(_) => End::Edges,
            };
            let taken = match &block.term {
                Term::BranchIf { cond: Operand::Imm(bits), .. } => Some(usize::from(bits.low_u64() == 0)),
                Term::BranchIf { .. } | Term::Jump(_) | Term::Call { .. } | Term::Return(_)
                | Term::IndirectJump { .. } | Term::TrapExit(_) => None,
            };
            let mut successors = [None; 2];
            for (which, edge) in block.term.edges().enumerate() {
                let reachable = if let Some(ranges) = ranges {
                    let metered = remaining.checked_sub(1 + edge.args.len()).and_then(|left| {
                        remaining = left;
                        ranges.reachable_edge_metered(f, id, which, &mut remaining)
                    });
                    let Some(reachable) = metered else {
                        // The partial graph must never be used to prove an overwrite.
                        self.scanned = MAX_WORK + 1;
                        return;
                    };
                    reachable
                } else {
                    taken.is_none_or(|taken| which == taken)
                };
                if reachable {
                    successors[which] = Some(entry + edge.block.0 as usize);
                }
            }
            self.blocks.push(Block { predecessors: None, successors, accesses: start..self.accesses.len(), end, local_open });
        }
        self.scanned = MAX_WORK - remaining;
    }

    fn track_target(&mut self, target: Target<'a>) {
        if let Target::Imported(e) | Target::Footprint(e) = target {
            self.bank.extend(&e.register_inputs);
            self.bank.extend(&e.raw_register_inputs);
            self.bank.extend(&e.direct_inputs);
            self.bank.extend(&e.must_write_regs);
            self.bank.extend(&e.opaque_overwritten_regs);
            if let Some(writes) = &e.dispatch_writes {
                self.bank.extend(writes.unwritten.iter().map(|(reg, _)| *reg));
            }
        }
    }

    fn predecessor(&mut self, node: usize, predecessor: usize) {
        let next = self.blocks[node].predecessors.replace(self.predecessors.len());
        self.predecessors.push((predecessor, next));
    }

    fn body_blocks(&self, body: usize) -> Range<usize> {
        self.entries[body]..self.entries.get(body + 1).copied().unwrap_or(self.blocks.len())
    }

    fn dispatch_writes(
        &self, body: usize, f: &Function, ranges: &ValueAnalysis, budget: &mut usize,
    ) -> Option<DispatchWrites> {
        let nodes = self.body_blocks(body);
        *budget = budget.checked_sub(nodes.len())?;
        let mut regs = BTreeSet::new();
        let mut exits = Vec::new();
        let mut reentered = false;
        for (i, n) in nodes.enumerate() {
            let block = &self.blocks[n];
            if block.local_open { return None; }
            let id = BlockId(i as u32);
            match block.end {
                End::Edges => {}
                End::IndirectExit => { if ranges.reachable(id) { exits.push(id); } }
                End::NormalExit | End::OpaqueExit { .. } | End::Call(_) | End::Dispatch { .. } => return None,
            }
            let insts = &f.blocks[i].insts;
            reentered |= f.blocks[i].term.edges().any(|edge| edge.block == BlockId(0));
            *budget = budget.checked_sub(insts.len())?;
            for inst in insts {
                if let Op::WriteReg(reg, _) = inst.op {
                    regs.insert(reg);
                } else if !matches!(inst.op, Op::ReadReg(..)) && !inst.op.is_total_pure() {
                    return None;
                }
            }
        }
        if exits.is_empty() || regs.is_empty() { return None; }
        // A read before the first local write names a caller register, even
        // if the prefix changes that register before dispatching.
        let mut entry_reads = Vec::new();
        if !reentered {
            let mut written = BTreeSet::new();
            for inst in &f.blocks[0].insts {
                if let Op::ReadReg(reg, _) = inst.op && !written.contains(&reg) {
                    entry_reads.push((reg, Operand::Value(inst.results[0].id)));
                } else if let Op::WriteReg(reg, _) = inst.op {
                    written.insert(reg);
                }
            }
        }
        let all_exits = exits.iter().map(|&id| DispatchExit::collect(f, ranges, id, &entry_reads, budget))
            .collect::<Option<Vec<_>>>()?;
        let mut unwritten = Vec::new();
        // Bound optional refinement separately; on exhaustion leave the
        // existing per-exit (resident) or pooled (imported) proof in use.
        const MAX_PROJECTION: usize = 16_384;
        for reg in regs {
            let allowance = (*budget).min(MAX_PROJECTION);
            let mut steps = allowance;
            let paths = before_register_write(f, reg, &mut steps);
            *budget -= allowance - steps;
            if let Some(paths) = paths {
                unwritten.push((reg, exits.iter().copied().filter(|&id| paths.reachable(id))
                    .map(|id| DispatchExit::collect(f, &paths, id, &entry_reads, budget)).collect::<Option<Vec<_>>>()?));
            }
            if *budget == 0 { break; }
        }
        (!unwritten.is_empty()).then_some(DispatchWrites { exits: all_exits, unwritten })
    }

    fn targets<'b>(&'b self, end: &'b End<'a>) -> impl Iterator<Item = (Option<usize>, &'b CallTarget<'a>)> + Clone {
        let (direct, dispatch) = match end {
            End::Call(target) => (Some(target), 0..0),
            End::Dispatch { first, last, .. } => (None, *first..*last),
            End::NormalExit | End::IndirectExit | End::OpaqueExit { .. } | End::Edges => (None, 0..0),
        };
        direct.into_iter().map(|target| (None, target))
            .chain(dispatch.map(|i| (Some(i), &self.dispatch_targets[i].call)))
    }

    fn schedule(&self) -> Schedule {
        let edges: Vec<Vec<_>> = (0..self.entries.len()).map(|body| {
            self.body_blocks(body).flat_map(|n| {
                let end = &self.blocks[n].end;
                let prefix = if let End::Dispatch { prefix, .. } = end { Some(prefix.target) } else { None };
                prefix.into_iter().chain(self.targets(end).map(|(_, target)| target.target))
            }).filter_map(|target| match target {
                Target::Resident(callee) => Some(callee),
                Target::Imported(_) | Target::Footprint(_) | Target::Unknown => None,
            }).collect()
        }).collect();
        let components = callee_first(&edges);
        let mut owner = vec![0; self.blocks.len()];
        for (i, bodies) in components.iter().enumerate() {
            for &body in bodies { owner[self.body_blocks(body)].fill(i); }
        }
        Schedule { components, owner }
    }

    /// In may-effects reporting opaque observations are flags, not invented
    /// explicit reads. For L3 they are uses of the complete tracked bank.
    pub(crate) fn solve(self, opaque_reads: bool) -> Option<Vec<Summary>> {
        self.solve_dispatch(opaque_reads, |_| None)
    }

    pub(super) fn solve_dispatch<'f>(
        mut self, opaque_reads: bool, bodies: impl Fn(usize) -> Option<(&'f Function, &'f ValueAnalysis)>,
    ) -> Option<Vec<Summary>> {
        debug_assert!(!opaque_reads || self.dispatch_targets.is_empty(), "dispatch prefixes are only used in effect reports");
        let mut budget = MAX_WORK.checked_sub(self.scanned)?;
        let size = self.blocks.len();
        let mut prefix_sites: BTreeMap<_, Vec<_>> = BTreeMap::new();
        let mut dispatch_sites = Vec::new();
        for n in 0..size {
            for next in self.blocks[n].successors.into_iter().flatten() { self.predecessor(next, n); }
            match self.blocks[n].end {
                End::Call(CallTarget { target: Target::Resident(callee), .. }) => self.predecessor(self.entries[callee], n),
                End::Dispatch { first, last, prefix } => {
                    let caller = self.entries.partition_point(|&entry| entry <= n) - 1;
                    let facts = bodies(caller).map(|(_, ranges)| (ranges, BlockId((n - self.entries[caller]) as u32)));
                    dispatch_sites.push((first..last, prefix, facts));
                    if let Target::Resident(body) = prefix.target {
                        self.predecessor(self.entries[body], n);
                        if !prefix.open { prefix_sites.entry(body).or_default().push(first..last); }
                    }
                    for t in first..last {
                        if let Target::Resident(callee) = self.dispatch_targets[t].call.target {
                            self.predecessor(self.entries[callee], n);
                        }
                    }
                }
                End::Call(_) | End::NormalExit | End::IndirectExit | End::OpaqueExit { .. } | End::Edges => {}
            }
        }
        let mut work = Work::new(size);
        let schedule = self.schedule();
        let mut control = vec![Control::default(); size];
        self.propagate(&schedule, &mut work, &mut budget, |n, b| {
            let mut value = Control::default();
            for s in b.successors.into_iter().flatten() {
                value.join(control[s]);
            }
            match b.end {
                End::NormalExit => value.can_return = true,
                End::IndirectExit => {
                    value.opaque = true;
                    value.inputs_open = true;
                }
                End::OpaqueExit { open } => {
                    value.opaque = true;
                    value.inputs_open |= open;
                }
                End::Call(_) | End::Dispatch { .. } => {
                    let mut children = Control::default();
                    for (_, target) in self.targets(&b.end) {
                        children.join(target.control(&self, &control));
                    }
                    if let End::Dispatch { prefix, .. } = b.end {
                        let prefix = prefix.control(&self, &control);
                        if !prefix.can_continue() { children = Control::default(); }
                        children.can_return &= prefix.can_return;
                        children.opaque |= prefix.opaque;
                        children.inputs_open |= prefix.inputs_open;
                        children.direct_inputs_incomplete |= prefix.direct_inputs_incomplete;
                    }
                    if !children.can_continue() { value = Control::default(); }
                    value.can_return &= children.can_return;
                    value.opaque |= children.opaque;
                    value.inputs_open |= children.inputs_open;
                    value.direct_inputs_incomplete |= children.direct_inputs_incomplete;
                }
                End::Edges => {}
            }
            value.opaque |= self.accesses[b.accesses.clone()].iter().any(|a| matches!(a, Access::Observe));
            value.inputs_open |= b.local_open;
            std::mem::replace(&mut control[n], value) != value
        })?;
        let mut summaries: Vec<_> = self.entries.iter().map(|&entry| {
            Summary { can_return: control[entry].can_return, opaque: control[entry].opaque,
                inputs_open: !opaque_reads && control[entry].inputs_open,
                direct_inputs_incomplete: !opaque_reads && control[entry].direct_inputs_incomplete,
                ..Summary::default() }
        }).collect();
        let mut prefix_budget = budget / 8;
        for (body, summary) in summaries.iter_mut().enumerate() {
            // A complete pure prefix has an indirect exit but no normal return.
            if summary.inputs_open && !summary.can_return && !summary.direct_inputs_incomplete
                && let Some((f, ranges)) = bodies(body)
            {
                summary.dispatch_writes = self.dispatch_writes(body, f, ranges, &mut prefix_budget).map(Arc::new);
            }
        }
        let bounds = |body, block| bodies(body).map_or([None; 2], |(f, ranges)| exit_bounds(f, ranges, block));
        let bank: Vec<_> = self.bank.iter().copied().collect();
        let mut raw = vec![Witnesses::default(); size];
        let mut reported = vec![(0, 0); size];
        let mut local = Vec::with_capacity(size);
        let mut kills = vec![0; self.entries.len()];
        let mut prefix_flow = PrefixFlow::default();
        let mut dispatch_pass = vec![0; self.dispatch_targets.len()];
        for slab in bank.chunks(u64::BITS as usize) {
            let all = u64::MAX >> (u64::BITS as usize - slab.len());
            let opaque_bank = if opaque_reads { 0 } else { all };
            let bit = |reg| slab.binary_search(&reg).map_or(0, |i| 1u64 << i);
            budget = budget.checked_sub(self.accesses.len() + size + self.dispatch_targets.len())?;
            dispatch_pass.fill(all);
            for (&body, sites) in &prefix_sites {
                if control[self.entries[body]].direct_inputs_incomplete
                    || !prefix_flow.collect(&self, body, slab, (&mut work, &mut budget), &bounds)?
                {
                    continue;
                }
                let pooled = prefix_flow.exits.iter().fold(0, |pass, &(_, carried)| pass | carried);
                for site in sites {
                    for (pass, target) in dispatch_pass[site.clone()].iter_mut().zip(&self.dispatch_targets[site.clone()]) {
                        if target.address.is_some() { budget = budget.checked_sub(prefix_flow.exits.len())?; }
                        *pass = prefix_flow.for_target(target.address, pooled);
                    }
                }
            }
            for (site, prefix, facts) in &dispatch_sites {
                if prefix.control(&self, &control).inputs_open { continue; }
                let writes = match prefix.target {
                    Target::Resident(body) => summaries[body].dispatch_writes.as_deref(),
                    Target::Imported(e) => e.dispatch_writes.as_deref(),
                    Target::Footprint(_) | Target::Unknown => None,
                };
                let Some(writes) = writes else { continue; };
                for (pass, target) in dispatch_pass[site.clone()].iter_mut().zip(&self.dispatch_targets[site.clone()]) {
                    if let Some(address) = target.address
                        && let Some(written) = writes.overwritten(address, *facts, slab, &mut prefix_budget)
                    {
                        *pass &= !written;
                    }
                }
            }
            let target_pass = |index: Option<usize>| index.map_or(all, |i| dispatch_pass[i]);
            local.clear();
            for b in &self.blocks {
                let (mut reads, mut report, mut written, mut opaque) = (0, 0, 0, 0);
                for access in &self.accesses[b.accesses.clone()] {
                    match *access {
                        Access::Read(reg, bookkeeping) => {
                            let demand = bit(reg) & !written;
                            reads |= demand;
                            if !bookkeeping || opaque_reads { report |= demand; }
                        }
                        Access::Write(reg) => written |= bit(reg),
                        Access::Observe => opaque |= all & !written,
                    }
                }
                let targets = self.targets(&b.end);
                let mut direct = report;
                let mut prefix_closed = true;
                if let End::Dispatch { prefix, .. } = b.end {
                    prefix_closed = !prefix.control(&self, &control).inputs_open;
                    if !prefix_closed { opaque |= all & !written; }
                    if let Target::Imported(e) = prefix.target {
                        reads |= mask(&e.raw_register_inputs, slab) & !written;
                        report |= mask(&e.register_inputs, slab) & !written;
                        direct |= mask(&e.direct_inputs, slab) & !written;
                        if prefix_closed {
                            // The standalone body records the registers
                            // overwritten on every path to an indirect exit.
                            written |= mask(&e.opaque_overwritten_regs, slab);
                        }
                    }
                }
                let import_direct = !opaque_reads && prefix_closed
                    && targets.clone().all(|(_, target)| !target.control(&self, &control).inputs_open);
                let opaque_exit = matches!(b.end, End::IndirectExit | End::OpaqueExit { .. });
                let mut external_raw = Witnesses {
                    reads: if opaque_exit && opaque_reads { all } else { 0 },
                    unwritten: if matches!(b.end, End::Call(_) | End::Dispatch { .. }) { 0 } else { all },
                    opaque: if opaque_exit { opaque_bank } else { 0 },
                };
                let mut external_reported_reads = external_raw.reads;
                let mut external_direct_reads = 0;
                let mut external_pass = external_raw.unwritten;
                for (i, target) in targets {
                    let carry = target_pass(i);
                    let child = target.control(&self, &control);
                    if !target.mode_matches || target.open && matches!(target.target, Target::Resident(_)) {
                        external_raw.opaque |= opaque_bank & carry;
                    }
                    let (raw, report, pass, opaque) = match target.target {
                        Target::Imported(e) => {
                            let safe = e.register_transfer_safe();
                            (mask(&e.raw_register_inputs, slab), mask(&e.register_inputs, slab),
                             if safe { all & !mask(&e.must_write_regs, slab) } else { all },
                             if opaque_reads || safe { 0 } else { all & !mask(&e.opaque_overwritten_regs, slab) })
                        }
                        Target::Footprint(e) => (all, mask(&e.register_inputs, slab), all, opaque_bank),
                        Target::Unknown => {
                            let reads = if opaque_reads { all } else { 0 };
                            (reads, reads, all, opaque_bank)
                        }
                        Target::Resident(_) => continue,
                    };
                    external_raw.reads |= raw & carry;
                    external_raw.opaque |= opaque & carry;
                    if child.can_return { external_raw.unwritten |= pass & carry; }
                    external_reported_reads |= report & carry;
                    if child.can_continue() { external_pass |= pass & carry; }
                    if import_direct && let Target::Imported(e) = target.target {
                        external_direct_reads |= mask(&e.direct_inputs, slab) & carry;
                    }
                }
                local.push(Local {
                    raw_reads: reads, reported_reads: report | if opaque_reads { opaque } else { 0 }, direct_reads: direct,
                    pass: all & !written, opaque,
                    external_raw, external_reported_reads, external_direct_reads,
                    external_pass, import_direct,
                });
            }
            // Reads and opaque observations can occur on diverging paths.
            // Only a returning path without an overwrite carries the entry
            // value to the continuation. All witnesses grow from empty;
            // an unmodeled return carrying the value is already witnessed at
            // the opaque point itself.
            raw.fill(Witnesses::default());
            self.propagate(&schedule, &mut work, &mut budget, |n, b| {
                let local = &local[n];
                let mut next = Witnesses {
                    unwritten: if matches!(b.end, End::NormalExit) { all } else { 0 },
                    ..Witnesses::default()
                };
                for s in b.successors.into_iter().flatten() {
                    next.reads |= raw[s].reads;
                    next.unwritten |= raw[s].unwritten;
                    if !opaque_reads { next.opaque |= raw[s].opaque; }
                }
                let mut child = local.external_raw;
                for (i, target) in self.targets(&b.end) {
                    if let Target::Resident(callee) = target.target {
                        let facts = raw[self.entries[callee]];
                        let carry = target_pass(i);
                        child.reads |= facts.reads & carry;
                        if target.mode_matches { child.unwritten |= facts.unwritten & carry; }
                        child.opaque |= facts.opaque & carry;
                    }
                }
                if let End::Dispatch { prefix, .. } = b.end && let Some(entry) = prefix.entry(&self) {
                    child.reads |= raw[entry].reads;
                }
                let value = Witnesses {
                    reads: local.raw_reads | (local.pass & (child.reads | (child.unwritten & next.reads))),
                    unwritten: local.pass & child.unwritten & next.unwritten,
                    opaque: if opaque_reads { 0 } else {
                        local.opaque | (local.pass & (child.opaque | (child.unwritten & next.opaque)))
                    },
                };
                std::mem::replace(&mut raw[n], value) != value
            })?;
            for (i, &entry) in self.entries.iter().enumerate() {
                let c = control[entry];
                kills[i] = if c.can_return && !c.opaque { all & !(raw[entry].reads | raw[entry].unwritten) } else { 0 };
            }
            // Reported reads omit recognized frame bookkeeping, but that cannot
            // create a proof of an overwrite-before-read, including through calls.
            // Freeze call closure first: an open child cannot contribute direct
            // reads, but the caller's own reads remain witnessed.
            reported.fill((0, 0));
            self.propagate(&schedule, &mut work, &mut budget, |n, b| {
                let local = &local[n];
                let (next, next_direct) = b.successors.into_iter().flatten().fold((0, 0), |(any, direct), s| {
                    (any | reported[s].0, direct | reported[s].1)
                });
                let (mut child_read, mut child_direct, mut child_pass) = (
                    local.external_reported_reads, local.external_direct_reads, local.external_pass,
                );
                for (i, target) in self.targets(&b.end) {
                    if let Target::Resident(callee) = target.target {
                        let entry = self.entries[callee];
                        let (any, direct) = reported[entry];
                        let carry = target_pass(i);
                        child_read |= any & carry;
                        if local.import_direct { child_direct |= direct & carry; }
                        if target.control(&self, &control).can_continue() {
                            let killed = if target.mode_matches && !target.open { kills[callee] } else { 0 };
                            child_pass |= carry & !killed;
                        }
                    }
                }
                if let End::Dispatch { prefix, .. } = b.end && let Some(entry) = prefix.entry(&self) {
                    child_read |= reported[entry].0;
                    child_direct |= reported[entry].1;
                }
                let direct = if opaque_reads { 0 } else {
                    local.direct_reads | (local.pass & (child_direct | (child_pass & next_direct)))
                };
                let value = (local.reported_reads | (local.pass & (child_read | (child_pass & next))), direct);
                std::mem::replace(&mut reported[n], value) != value
            })?;
            for (i, &entry) in self.entries.iter().enumerate() {
                let regs = |bits| slab.iter().enumerate().filter_map(move |(j, &reg)| (bits & (1u64 << j) != 0).then_some(reg));
                if !opaque_reads && summaries[i].opaque {
                    summaries[i].opaque_overwritten.extend(regs(all & !raw[entry].opaque));
                }
                summaries[i].inputs.extend(regs(reported[entry].0));
                if !opaque_reads { summaries[i].direct_inputs.extend(regs(reported[entry].1)); }
                summaries[i].raw_inputs.extend(regs(raw[entry].reads));
                summaries[i].kills.extend(regs(kills[i]));
            }
        }
        Some(summaries)
    }

    fn propagate(
        &self, schedule: &Schedule, work: &mut Work, budget: &mut usize,
        mut update: impl FnMut(usize, &Block<'_>) -> bool,
    ) -> Option<()> {
        for (i, bodies) in schedule.components.iter().enumerate() {
            for &body in bodies {
                for n in self.body_blocks(body).rev() { work.push(n); }
            }
            while let Some(n) = work.pop() {
                let block = &self.blocks[n];
                let extra = if let End::Dispatch { first, last, .. } = block.end { 1 + last - first } else { 0 };
                *budget = budget.checked_sub(1 + extra)?;
                if !update(n, block) { continue; }
                let mut pred = block.predecessors;
                while let Some(p) = pred {
                    *budget = budget.checked_sub(1)?;
                    let (parent, next) = self.predecessors[p];
                    if schedule.owner[parent] == i { work.push(parent); }
                    pred = next;
                }
            }
        }
        Some(())
    }
}

#[cfg(test)]
#[test]
fn l3_keeps_local_opaque_demand_with_a_budget_that_excludes_opaque_proof_propagation() -> Result<(), String> {
    let f = ir_core::text::parse("fn @observer() -> () {
        entry: write_reg[0, bv32] 7:bv32
            jump watch
        watch: %word: bv32 = read_mem[bv32, le, align=4] 0:bv32
            jump watch
    }")?;
    let mut graph = Graph::default();
    graph.track([RegId(0), RegId(1)].into_iter());
    graph.add(&f, None, None, MemoryContract::PreciseFaults, Exits { incomplete: false, dead: &|_| false },
        |_| Target::Unknown);
    // At this budget there is room for the control, raw and reported passes,
    // but not for propagating the additional opaque witness around the loop.
    graph.scanned = MAX_WORK - 18;
    let summaries = graph.solve(true).ok_or("register demand exhausted its remaining work budget")?;
    let e = &summaries[0];
    assert!(e.opaque && !e.can_return);
    assert_eq!(e.inputs, BTreeSet::from([RegId(1)]));
    assert!(e.kills.is_empty() && e.opaque_overwritten.is_empty());
    Ok(())
}

#[cfg(test)]
#[test]
fn edge_budget_exhaustion_marks_published_direct_inputs_incomplete() -> Result<(), String> {
    let f = ir_core::text::parse("fn @branch() -> () {
        entry: jump done(0:bv32, 1:bv32, 2:bv32, 3:bv32, 4:bv32)
        done(%a: bv32, %b: bv32, %c: bv32, %d: bv32, %e: bv32): ret
    }")?;
    let ranges = crate::value::analyze_verified_with_image(&f, None)?;
    let mut graph = Graph { scanned: MAX_WORK - 7, ..Graph::default() };
    graph.add(&f, Some(&ranges), None, MemoryContract::Normal, Exits { incomplete: false, dead: &|_| false },
        |_| Target::Unknown);
    let local = BTreeSet::from([RegId(1)]);
    let mut summaries = [Effects { register_inputs: local.clone(), ..Effects::default() }];
    assert!(super::summarize::apply_register_facts(&mut summaries, graph.solve(false)));
    let [effects] = summaries;
    assert_eq!(effects.direct_inputs, local);
    assert!(effects.for_import().direct_inputs_incomplete);
    Ok(())
}

#[cfg(test)]
#[test]
fn reachable_calls_inherit_incomplete_direct_inputs_without_promoting_partial_reads() -> Result<(), String> {
    let wrapper = ir_core::text::parse("fn @wrapper() -> () {
        entry: call 0:bv32, 0:bv32, done
        done: ret
    }")?;
    let blocked = ir_core::text::parse("fn @blocked() -> () {
        entry: call 0:bv32, 0:bv32, then
        then: call 0:bv32, 0:bv32, done
        done: ret
    }")?;
    let imported = Effects {
        register_inputs: BTreeSet::from([RegId(1)]),
        direct_inputs: BTreeSet::from([RegId(1)]),
        direct_inputs_incomplete: true,
        register_inputs_open: true,
        can_return: true,
        ..Effects::default()
    };
    let fallback = CallTarget { target: Target::Imported(&imported), open: true, mode_matches: true };
    let closed_sink = Effects { trap: true, ..Effects::default() };
    let exits = Exits { incomplete: false, dead: &|_| false };
    let memory = MemoryContract::Normal;
    let mut graph = Graph::default();
    graph.add_for_effects(&wrapper, None, None, memory, exits, None, |_| Callees::direct(fallback));
    graph.add(&wrapper, None, None, memory, exits, |_| Target::Resident(0));
    graph.add_for_effects(&wrapper, None, None, memory, exits, None, |_| {
        Callees::direct(CallTarget { mode_matches: false, ..fallback })
    });
    graph.add_for_effects(&blocked, None, None, memory, exits, None, |block| {
        let target = if block == BlockId(0) { CallTarget::unconditioned(Target::Imported(&closed_sink)) }
            else { fallback };
        Callees::direct(target)
    });
    let facts = graph.solve(false).ok_or("register graph exhausted its work budget")?;
    for effects in &facts[..2] {
        assert!(effects.direct_inputs_incomplete && effects.inputs_open);
        assert!(effects.inputs.contains(&RegId(1)));
        assert!(effects.direct_inputs.is_empty());
    }
    assert!(!facts[2].direct_inputs_incomplete && facts[2].inputs_open);
    assert!(!facts[3].direct_inputs_incomplete && !facts[3].inputs_open);
    Ok(())
}

#[cfg(test)]
#[test]
fn incomplete_trampoline_prefix_does_not_mask_target_reads() -> Result<(), String> {
    let f = ir_core::text::parse("fn @wrapper() -> () {
        entry: call 0:bv32, 0:bv32, done
        done: ret
    }")?;
    let pc = RegId(15);
    let prefix = Effects { direct_inputs_incomplete: true, ..Effects::default() };
    let callee = Effects {
        can_return: true,
        register_inputs: BTreeSet::from([pc]),
        raw_register_inputs: BTreeSet::from([pc]),
        direct_inputs: BTreeSet::from([pc]),
        ..Effects::default()
    };
    let mut graph = Graph::default();
    graph.add_for_effects(&f, None, None, MemoryContract::Normal, Exits { incomplete: false, dead: &|_| false }, None, |_| {
        Callees::Dispatch {
            prefix: DispatchPrefix { target: Target::Imported(&prefix), open: false },
            targets: [DispatchTarget { address: None, call: CallTarget::unconditioned(Target::Imported(&callee)) }],
        }
    });
    let facts = graph.solve(false).ok_or("register graph exhausted its work budget")?;
    let caller = &facts[0];
    assert!(caller.inputs_open && caller.direct_inputs_incomplete);
    assert_eq!(caller.raw_inputs, BTreeSet::from([pc]));
    assert!(caller.direct_inputs.is_empty() && caller.kills.is_empty());
    Ok(())
}