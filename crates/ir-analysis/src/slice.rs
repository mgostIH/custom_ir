//! May-dependence slices over verified, immutable L1, not executable slices.
//!
//! The observation is the value or action at a dynamic occurrence where the seed is reached
//! and the operation succeeds normally. Control edges describe branch decisions selecting
//! blocks and incoming values. They are not a proof of whether, how often, or in what order
//! the seed is reached. Divergence, faults, fault snapshots, and equivalence of complete host
//! traces are outside this contract.
//! Architectural register accesses are independent cells under either policy. An ordinary
//! memory or input callback may not observe or change those cells on success. Explicit opaque
//! effects may observe and replace registers, memory, and other host state, subject to the
//! optional private-slot guarantee in [`MemoryPolicy::PlainRam`].
use crate::frame::{Frame, FrameContract, SlotLifetime};
use ir_core::{
    ast::{BlockId, Function, Op, Operand, RegId, Term, ValueId},
    provenance::Site,
};
use std::{
    collections::{BTreeSet, HashMap, HashSet},
    iter::successors,
};

const MAX_WORK: usize = 1 << 21;
const NONE: usize = usize::MAX;
type NodeId = usize;

/// Host semantics assumed by both slice directions.
#[derive(Clone, Copy, Debug, Default)]
pub enum MemoryPolicy<'a> {
    /// Assume memory reads, memory writes, and input reads can all observe and mutate a
    /// shared bus state, including hidden state such as FIFO contents or callback counters.
    #[default]
    Generic,
    /// Ordinary memory is byte RAM: a load inspects only its addressed byte range, a
    /// store changes only that range, and neither records history visible to the host.
    /// Input reads may share ordered external state, but neither observe RAM nor change
    /// it. Explicit opaque events can interact with both states, including modifying RAM.
    PlainRam {
        /// Frame metadata for this exact function and entry ABI enables strong updates
        /// for proven disjoint stack slots. Supplying an ABI-private frame adopts its
        /// [`FrameContract::AbiPrivateLocals`] assumptions: conforming calls and unrelated
        /// stores do not clobber proved private slots. Do not supply it for arbitrary
        /// call handlers or flat-memory aliasing. Other opaque effects remain conservative.
        /// Without frame metadata, stores are weak updates.
        frame: Option<&'a Frame>,
    },
}

#[derive(Clone, Copy, Debug)]
pub enum Seed<'a> {
    Value(ValueId),
    /// A named SSA operand, or an immediate with no dependencies or uses of its own.
    /// Use a site seed to query an occurrence that consumes an immediate.
    Operand(&'a Operand),
    /// The condition and its evaluation point, not the outgoing edge arguments.
    BranchCondition(BlockId),
    /// An instruction (including a register or memory write), or a terminator. An
    /// ordinary terminator describes its explicit action, not an implicit state snapshot.
    Site(Site),
    /// An indirect transfer's evaluated operands, before any opaque call effect.
    TransferTarget(BlockId),
    /// The external input cell, not a read reached after a local write.
    EntryRegister(RegId),
    /// Register state before the block terminator (not after a call).
    RegisterAtExit(BlockId, RegId),
    /// Register state before the effect of this instruction or terminator.
    RegisterBefore(Site, RegId),
}

/// The nodes reached in the requested direction, projected to public IR locations and inputs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Slice {
    pub sites: BTreeSet<Site>,
    pub blocks: BTreeSet<BlockId>,
    pub input_regs: BTreeSet<RegId>,
    pub memory_reads: BTreeSet<Site>,
    pub input_reads: BTreeSet<Site>,
    pub opaque_sites: BTreeSet<Site>,
    /// Explicit function parameters, by SSA identifier.
    pub params: BTreeSet<ValueId>,
    pub block_params: BTreeSet<(BlockId, ValueId)>,
    /// Some memory bytes may come from the function entry, not a reaching store.
    pub entry_memory: bool,
    /// An opaque effect may observe entry registers not named in this function.
    pub other_input_regs: bool,
    /// Ordered host input or an opaque effect may depend on external state at entry.
    pub entry_host_state: bool,
}

#[derive(Clone, Copy, Debug)]
enum SiteKind {
    Plain,
    RegisterRead(RegId),
    MemoryRead,
    InputRead,
    Opaque,
}

#[derive(Clone, Copy, Debug)]
enum Label {
    Site(Site, SiteKind),
    Block(BlockId),
    BlockParam(BlockId, ValueId),
    Param(ValueId),
    Input(Cell),
    Internal,
}

#[derive(Debug)]
struct Node {
    label: Label,
    deps: usize,
    users: usize,
}

// Store each edge once, with separate intrusive lists for both directions.
#[derive(Debug)]
struct Link {
    user: NodeId,
    dep: NodeId,
    next_dep: usize,
    next_user: usize,
}

#[derive(Debug)]
struct BlockNodes {
    first: NodeId,
    term: NodeId,
    control: NodeId,
    branch: bool,
    call: bool,
    target: Option<NodeId>,
}

/// An immutable graph reusable for both directions. Forward traversal follows exactly the
/// reverse dependence edges of the backward traversal (including control and opaque effects).
#[derive(Debug)]
pub struct SliceGraph {
    nodes: Vec<Node>,
    links: Vec<Link>,
    values: HashMap<ValueId, NodeId>,
    blocks: Vec<BlockNodes>,
    register_inputs: HashMap<RegId, NodeId>,
    observed_registers: HashMap<(Site, RegId), NodeId>,
}

impl SliceGraph {
    /// Build a graph for a verified L1 function with a conservative generic bus.
    pub fn new(f: &Function) -> Result<Self, String> {
        Self::with_policy(f, MemoryPolicy::Generic)
    }

    /// Build a graph for a verified L1 function with the selected host semantics.
    pub fn with_policy(f: &Function, policy: MemoryPolicy<'_>) -> Result<Self, String> {
        Self::build_bounded(f, policy, MAX_WORK)
    }

    /// As [`Self::with_policy`], with a caller-supplied limit on construction work. In particular,
    /// CFG iterations, state joins, and opaque register snapshots are charged even when
    /// little output is produced. Exhaustion returns an error, never a partial graph.
    pub fn build_bounded(
        f: &Function,
        policy: MemoryPolicy<'_>,
        max_work: usize,
    ) -> Result<Self, String> {
        Builder::build(f, policy, &[], Budget(max_work))
    }

    /// Include additional observation roots in a caller-bounded graph.
    pub fn build_bounded_with_seeds(
        f: &Function, policy: MemoryPolicy<'_>, seeds: &[Seed<'_>], max_work: usize,
    ) -> Result<Self, String> {
        Builder::build(f, policy, seeds, Budget(max_work))
    }

    /// Include additional register roots in the bounded graph. Other seeds need no preparation.
    pub fn with_policy_and_seeds(
        f: &Function, policy: MemoryPolicy<'_>, seeds: &[Seed<'_>],
    ) -> Result<Self, String> {
        Builder::build(f, policy, seeds, Budget(MAX_WORK))
    }

    pub fn backward(&self, seed: Seed<'_>) -> Result<Slice, String> {
        self.walk(seed, false)
    }

    /// The union of the backward slices of `seeds`, in one walk over the graph.
    pub fn backward_all<'s>(&self, seeds: impl IntoIterator<Item = Seed<'s>>) -> Result<Slice, String> {
        self.walk_all(seeds, false)
    }

    pub fn forward(&self, seed: Seed<'_>) -> Result<Slice, String> {
        self.walk(seed, true)
    }

    /// The union of the forward slices of `seeds`, in one walk over the graph.
    pub fn forward_all<'s>(&self, seeds: impl IntoIterator<Item = Seed<'s>>) -> Result<Slice, String> {
        self.walk_all(seeds, true)
    }

    fn walk_all<'s>(&self, seeds: impl IntoIterator<Item = Seed<'s>>, forward: bool) -> Result<Slice, String> {
        let roots = seeds.into_iter().map(|seed| self.root(seed)).collect::<Result<Vec<_>, _>>()?;
        Ok(self.walk_roots(roots.into_iter().flatten().collect(), forward))
    }

    /// The first explicit reads directly reached by the external register value.
    /// Stop at opaque effects and other instructions; their subsequent uses belong
    /// in the slice, not in this list of resolved input-read sites.
    pub fn entry_reads(&self, reg: RegId) -> Result<BTreeSet<Site>, String> {
        let mut sites = BTreeSet::new();
        let mut pending: Vec<_> = self.root(Seed::EntryRegister(reg))?.into_iter().collect();
        let mut visited = HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node) { continue; }
            match self.nodes[node].label {
                Label::Site(site, SiteKind::RegisterRead(read)) if read == reg => { sites.insert(site); }
                Label::Input(_) | Label::Internal => {
                    let mut link = self.nodes[node].users;
                    while link != NONE {
                        pending.push(self.links[link].user);
                        link = self.links[link].next_user;
                    }
                }
                Label::Site(..) | Label::Block(_) | Label::BlockParam(..) | Label::Param(_) => {}
            }
        }
        Ok(sites)
    }

    fn root(&self, seed: Seed<'_>) -> Result<Option<NodeId>, String> {
        let node = match seed {
            Seed::Operand(Operand::Imm(_)) => return Ok(None),
            Seed::Value(id) => self.values.get(&id).copied(),
            Seed::Operand(Operand::Value(id)) => self.values.get(id).copied(),
            Seed::TransferTarget(block) => self.blocks.get(block.0 as usize).and_then(|b| b.target),
            Seed::EntryRegister(reg) => self.register_inputs.get(&reg).copied(),
            Seed::RegisterAtExit(block, reg) => self.observed_registers.get(&(Site::Term(block), reg)).copied(),
            Seed::RegisterBefore(site, reg) => self.observed_registers.get(&(site, reg)).copied(),
            Seed::BranchCondition(block) => self
                .blocks
                .get(block.0 as usize)
                .filter(|b| b.branch)
                .map(|b| b.term),
            Seed::Site(Site::Term(block)) => self.blocks.get(block.0 as usize).map(|b| b.term),
            Seed::Site(Site::Inst(block, index)) => self
                .blocks
                .get(block.0 as usize)
                .filter(|b| index < b.term - b.first)
                .map(|b| b.first + index),
        };
        node.map(Some)
            .ok_or_else(|| format!("unknown slice seed {seed:?}"))
    }

    fn walk(&self, seed: Seed<'_>, forward: bool) -> Result<Slice, String> {
        Ok(self.walk_roots(self.root(seed)?.into_iter().collect(), forward))
    }

    fn walk_roots(&self, roots: Vec<NodeId>, forward: bool) -> Slice {
        let mut slice = Slice::default();
        let mut seen: HashSet<NodeId> = HashSet::with_capacity(roots.len());
        let mut todo: Vec<NodeId> = roots.into_iter().filter(|&root| seen.insert(root)).collect();
        while let Some(id) = todo.pop() {
            let node = &self.nodes[id];
            match node.label {
                Label::Site(site, kind) => {
                    slice.sites.insert(site);
                    slice.blocks.insert(match site {
                        Site::Inst(block, _) | Site::Term(block) => block,
                    });
                    match kind {
                        SiteKind::Plain | SiteKind::RegisterRead(_) => (),
                        SiteKind::MemoryRead => {
                            slice.memory_reads.insert(site);
                        }
                        SiteKind::InputRead => {
                            slice.input_reads.insert(site);
                        }
                        SiteKind::Opaque => {
                            slice.opaque_sites.insert(site);
                        }
                    }
                }
                Label::Block(block) => {
                    slice.blocks.insert(block);
                }
                Label::BlockParam(block, param) => {
                    slice.blocks.insert(block);
                    slice.block_params.insert((block, param));
                }
                Label::Param(param) => {
                    slice.params.insert(param);
                }
                Label::Input(Cell::Reg(reg)) => {
                    slice.input_regs.insert(reg);
                }
                Label::Input(Cell::Memory | Cell::Slot(_)) => slice.entry_memory = true,
                Label::Input(Cell::OtherRegs) => slice.other_input_regs = true,
                Label::Input(Cell::Host) => slice.entry_host_state = true,
                Label::Input(Cell::Bus) => {
                    slice.entry_memory = true;
                    slice.entry_host_state = true;
                }
                Label::Internal => (),
            }
            let mut cursor = if forward { node.users } else { node.deps };
            while cursor != NONE {
                let link = &self.links[cursor];
                let (next, rest) = if forward {
                    (link.user, link.next_user)
                } else {
                    (link.dep, link.next_dep)
                };
                if seen.insert(next) {
                    todo.push(next);
                }
                cursor = rest;
            }
        }
        slice
    }
}

struct Budget(usize);

impl Budget {
    fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("slice graph exceeds work budget")?;
        Ok(())
    }
}

struct Predecessor {
    block: usize,
    next: usize,
}

struct Cfg {
    first: Vec<usize>,
    incoming: Vec<Predecessor>,
}

impl Cfg {
    fn new(f: &Function, budget: &mut Budget) -> Result<Self, String> {
        budget.spend(f.blocks.len())?;
        let mut first = vec![NONE; f.blocks.len()];
        let mut incoming = Vec::new();
        for (block, body) in f.blocks.iter().enumerate() {
            for edge in body.term.edges() {
                budget.spend(1)?;
                let head = first
                    .get_mut(edge.block.0 as usize)
                    .ok_or("invalid L1 edge target")?;
                incoming.push(Predecessor { block, next: *head });
                *head = incoming.len() - 1;
            }
        }
        Ok(Self { first, incoming })
    }

    fn predecessors(&self, block: usize) -> impl Iterator<Item = usize> + '_ {
        successors(
            (self.first[block] != NONE).then_some(self.first[block]),
            |&index| {
                let next = self.incoming[index].next;
                (next != NONE).then_some(next)
            },
        )
        .map(|i| self.incoming[i].block)
    }

    fn has_join(&self, block: usize) -> bool {
        let first = self.first[block];
        first != NONE && (block == 0 || self.incoming[first].next != NONE)
    }

    /// Immediate postdominators in the CFG augmented with a synthetic exit. A block
    /// that cannot reach a real exit has its own synthetic exit edge, so a no-exit SCC
    /// cannot make its other blocks appear to postdominate an entering branch.
    fn postdom(
        &self,
        f: &Function,
        budget: &mut Budget,
    ) -> Result<(Vec<usize>, Vec<bool>), String> {
        let n = f.blocks.len();
        budget.spend(n)?;
        let mut exits: Vec<_> = f
            .blocks
            .iter()
            .map(|b| b.term.edges().next().is_none())
            .collect();
        let mut reaches_exit = exits.clone();
        let mut todo: Vec<_> = (0..n).filter(|&b| exits[b]).collect();
        while let Some(block) = todo.pop() {
            for pred in self.predecessors(block) {
                budget.spend(1)?;
                if !std::mem::replace(&mut reaches_exit[pred], true) {
                    todo.push(pred);
                }
            }
        }
        for (end, &reachable) in exits.iter_mut().zip(&reaches_exit) {
            *end |= !reachable;
        }

        let mut order = Vec::with_capacity(n);
        let mut seen = vec![false; n];
        let mut stack = Vec::new();
        for start in (0..n).filter(|&b| exits[b]) {
            if std::mem::replace(&mut seen[start], true) {
                continue;
            }
            stack.push((start, self.first[start]));
            while let Some((block, edge)) = stack.last_mut() {
                budget.spend(1)?;
                if *edge == NONE {
                    order.push(*block);
                    stack.pop();
                } else {
                    let pred = &self.incoming[*edge];
                    *edge = pred.next;
                    if !std::mem::replace(&mut seen[pred.block], true) {
                        stack.push((pred.block, self.first[pred.block]));
                    }
                }
            }
        }
        let mut rank = vec![0; n + 1];
        for (index, &block) in order.iter().rev().enumerate() {
            rank[block] = index + 1;
        }
        let mut dom = vec![NONE; n + 1];
        dom[n] = n;
        loop {
            let mut changed = false;
            for &block in order.iter().rev() {
                budget.spend(1)?;
                let parent = if exits[block] {
                    n
                } else {
                    let mut known = f.blocks[block]
                        .term
                        .edges()
                        .map(|edge| edge.block.0 as usize)
                        .filter(|&to| dom[to] != NONE);
                    let Some(mut a) = known.next() else { continue };
                    if let Some(mut b) = known.next() {
                        while a != b {
                            budget.spend(1)?;
                            if rank[a] > rank[b] {
                                a = dom[a];
                            } else {
                                b = dom[b];
                            }
                        }
                    }
                    a
                };
                changed |= dom[block] != parent;
                dom[block] = parent;
            }
            if !changed {
                return Ok((dom, reaches_exit));
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Cell {
    Reg(RegId),
    OtherRegs,
    Memory,
    Slot(usize),
    Host,
    Bus,
}

#[derive(Clone, Copy)]
enum InstructionEffect {
    ReadReg(RegId),
    WriteReg(RegId),
    ReadMem,
    WriteMem,
    ReadInput,
    Opaque,
    Plain,
}

impl InstructionEffect {
    fn of(op: &Op) -> Self {
        match *op {
            Op::ReadReg(reg, _) => Self::ReadReg(reg),
            Op::WriteReg(reg, _) => Self::WriteReg(reg),
            Op::ReadMem(_) => Self::ReadMem,
            Op::WriteMem(_) => Self::WriteMem,
            Op::ReadInput(..) => Self::ReadInput,
            Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => Self::Opaque,
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
            | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
            | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::Havoc(_) => Self::Plain,
        }
    }
}

#[derive(Clone, Copy)]
struct Definition {
    point: usize,
    node: NodeId,
}

struct Builder {
    graph: SliceGraph,
    budget: Budget,
    // Sorted local definitions and universal instruction clobbers per block. A call
    // terminator is also a clobber, except on cells proved private across ABI calls.
    writes: HashMap<(usize, Cell), Vec<Definition>>,
    clobbers: Vec<Vec<Definition>>,
    private_slots: bool,
    // Build entry-state phis lazily, once per demanded (block, cell), not once per
    // reaching definition. Cyclic CFGs become cyclic graph edges, with no path expansion.
    entries: HashMap<(usize, Cell), NodeId>,
    inputs: HashMap<Cell, NodeId>,
    pending: Vec<(usize, Cell, NodeId)>,
}

impl Builder {
    fn build(
        f: &Function,
        policy: MemoryPolicy<'_>,
        seeds: &[Seed<'_>],
        mut budget: Budget,
    ) -> Result<SliceGraph, String> {
        if f.blocks.is_empty() {
            return Err("slice graph requires an L1 entry block".into());
        }
        let cfg = Cfg::new(f, &mut budget)?;
        let (postdom, reaches_exit) = cfg.postdom(f, &mut budget)?;
        let (generic, slots, host_cells, private_slots): (_, _, &[Cell], _) = match policy {
            MemoryPolicy::Generic => (true, HashMap::new(), &[Cell::Bus], false),
            MemoryPolicy::PlainRam { frame } => (
                false,
                exact_slots(f, frame, &mut budget)?,
                &[Cell::Memory, Cell::Host],
                frame.is_some_and(|frame| frame.contract == FrameContract::AbiPrivateLocals),
            ),
        };
        let mut b = Self {
            graph: SliceGraph {
                nodes: Vec::new(),
                links: Vec::new(),
                values: HashMap::new(),
                blocks: Vec::with_capacity(f.blocks.len()),
                register_inputs: HashMap::new(),
                observed_registers: HashMap::new(),
            },
            budget,
            writes: HashMap::new(),
            clobbers: vec![Vec::new(); f.blocks.len()],
            private_slots,
            entries: HashMap::new(),
            inputs: HashMap::new(),
            pending: Vec::new(),
        };
        let mut regs = BTreeSet::new();
        for (index, body) in f.blocks.iter().enumerate() {
            let block = BlockId(u32::try_from(index).map_err(|_| "too many L1 blocks")?);
            let first = b.graph.nodes.len();
            for (point, inst) in body.insts.iter().enumerate() {
                let site = Site::Inst(block, point);
                use InstructionEffect::*;
                let kind = match InstructionEffect::of(&inst.op) {
                    Opaque => SiteKind::Opaque,
                    ReadMem => SiteKind::MemoryRead,
                    ReadInput => SiteKind::InputRead,
                    ReadReg(reg) => {
                        regs.insert(reg);
                        SiteKind::RegisterRead(reg)
                    }
                    WriteReg(reg) => {
                        regs.insert(reg);
                        SiteKind::Plain
                    }
                    WriteMem | Plain => SiteKind::Plain,
                };
                b.node(Label::Site(site, kind))?;
            }
            let (kind, branch, call) = match body.term {
                Term::Call { .. } => (SiteKind::Opaque, false, true),
                Term::BranchIf { .. } => (SiteKind::Plain, true, false),
                Term::TrapExit(_) => (SiteKind::Opaque, false, false),
                Term::Jump(_) | Term::IndirectJump { .. } | Term::Return(_) => {
                    (SiteKind::Plain, false, false)
                }
            };
            let term = b.node(Label::Site(Site::Term(block), kind))?;
            let control = b.node(Label::Block(block))?;
            let target = if matches!(body.term, Term::Call { .. } | Term::IndirectJump { .. }) {
                Some(b.node(Label::Site(Site::Term(block), SiteKind::Plain))?)
            } else {
                None
            };
            b.graph.blocks.push(BlockNodes {
                first,
                term,
                control,
                branch,
                call,
                target,
            });
        }
        regs.extend(seeds.iter().filter_map(|seed| match seed {
            Seed::EntryRegister(reg) | Seed::RegisterAtExit(_, reg) | Seed::RegisterBefore(_, reg) => Some(*reg),
            Seed::Value(_) | Seed::Operand(_) | Seed::BranchCondition(_) | Seed::Site(_)
            | Seed::TransferTarget(_) => None,
        }));
        for param in &f.params {
            let node = b.node(Label::Param(param.id))?;
            b.graph.values.insert(param.id, node);
        }
        for (block, body) in f.blocks.iter().enumerate() {
            let id = BlockId(block as u32);
            let BlockNodes {
                first,
                term,
                control,
                ..
            } = b.graph.blocks[block];
            for param in &body.params {
                let node = b.node(Label::BlockParam(id, param.id))?;
                b.graph.values.insert(param.id, node);
                b.edge(node, control)?;
            }
            for (point, inst) in body.insts.iter().enumerate() {
                let node = first + point;
                b.edge(node, control)?;
                for result in &inst.results {
                    // Separate results so a forward value seed does not seed a sibling result.
                    let value = b.node(b.graph.nodes[node].label)?;
                    b.graph.values.insert(result.id, value);
                    b.edge(value, node)?;
                }
                use InstructionEffect::*;
                match InstructionEffect::of(&inst.op) {
                    WriteReg(reg) => b.define(block, point, Cell::Reg(reg), node)?,
                    Opaque => b.clobbers[block].push(Definition { point, node }),
                    ReadMem | WriteMem | ReadInput if generic => {
                        b.define(block, point, Cell::Bus, node)?;
                    }
                    WriteMem => {
                        // The state after a weak store also depends on the state before it;
                        // the store action itself depends only on its operands and control.
                        let state = b.node(Label::Internal)?;
                        b.edge(state, node)?;
                        b.define(block, point, Cell::Memory, state)?;
                        if let Some(&slot) = slots.get(&Site::Inst(id, point)) {
                            b.define(block, point, Cell::Slot(slot), node)?;
                        }
                    }
                    ReadInput => b.define(block, point, Cell::Host, node)?,
                    ReadReg(_) | ReadMem | Plain => {}
                }
            }
            b.edge(term, control)?;
        }
        for (block, body) in f.blocks.iter().enumerate() {
            let BlockNodes { first, term, target: transfer, control, .. } = b.graph.blocks[block];
            let mut store_index = 0;
            for (point, inst) in body.insts.iter().enumerate() {
                let node = first + point;
                for arg in &inst.args {
                    b.operand(node, arg)?;
                }
                use InstructionEffect::*;
                match InstructionEffect::of(&inst.op) {
                    ReadReg(reg) => b.observe(node, block, point, Cell::Reg(reg))?,
                    ReadMem | WriteMem | ReadInput if generic => {
                        b.observe(node, block, point, Cell::Bus)?;
                    }
                    ReadMem => {
                        let cell = slots
                            .get(&Site::Inst(BlockId(block as u32), point))
                            .map_or(Cell::Memory, |&slot| Cell::Slot(slot));
                        b.observe(node, block, point, cell)?;
                    }
                    WriteMem => {
                        let state = b.writes[&(block, Cell::Memory)][store_index].node;
                        store_index += 1;
                        b.observe(state, block, point, Cell::Memory)?;
                    }
                    ReadInput => b.observe(node, block, point, Cell::Host)?,
                    Opaque => b.opaque(node, block, point, &regs, host_cells)?,
                    WriteReg(_) | Plain => {}
                }
            }
            match &body.term {
                Term::BranchIf { cond, .. } => {
                    b.operand(term, cond)?;
                    // Standard postdominator control dependence; each step is budgeted.
                    for edge in body.term.edges() {
                        let mut runner = edge.block.0 as usize;
                        while runner != postdom[block] && runner < f.blocks.len() {
                            b.edge(b.graph.blocks[runner].control, term)?;
                            runner = postdom[runner];
                        }
                    }
                }
                Term::Call { context, target, .. } | Term::IndirectJump { context, target } => {
                    let transfer = transfer.expect("transfer node for target-bearing term");
                    b.edge(term, transfer)?;
                    b.edge(transfer, control)?;
                    b.operand(transfer, context)?;
                    b.operand(transfer, target)?;
                    if matches!(body.term, Term::Call { .. }) {
                        b.opaque(term, block, body.insts.len(), &regs, host_cells)?;
                    }
                }
                Term::Return(args) => {
                    for arg in args {
                        b.operand(term, arg)?;
                    }
                }
                Term::TrapExit(_) => b.opaque(term, block, body.insts.len(), &regs, host_cells)?,
                Term::Jump(_) => (),
            }
            let selector = b.selector(block);
            // Passing a value is a use at the transfer itself, but does not
            // make sibling edge arguments dependencies of a branch condition.
            let mut edge_use = None;
            for edge in body.term.edges() {
                let dest = edge.block.0 as usize;
                if !reaches_exit[dest] {
                    // Synthetic exit edges can hide actual control inside non-exiting
                    // regions. Follow their incoming edges conservatively instead.
                    b.edge(b.graph.blocks[dest].control, selector)?;
                }
                let params = &f.blocks[dest].params;
                if params.len() != edge.args.len() {
                    return Err("invalid L1 edge arity".into());
                }
                for (param, arg) in params.iter().zip(&edge.args) {
                    let node = b.graph.values[&param.id];
                    b.operand(node, arg)?;
                    if matches!(arg, Operand::Value(_)) {
                        let observation = match edge_use {
                            Some(id) => id,
                            None => {
                                let id = b.node(Label::Site(Site::Term(BlockId(block as u32)), SiteKind::Plain))?;
                                edge_use = Some(id);
                                id
                            }
                        };
                        b.operand(observation, arg)?;
                    }
                    // Selecting this argument depends on the predecessor edge, even if
                    // the arm contains no instructions and the join postdominates it.
                    b.edge(node, selector)?;
                }
            }
        }
        for &seed in seeds {
            match seed {
                Seed::EntryRegister(reg) => {
                    let input = b.input(Cell::Reg(reg))?;
                    b.graph.register_inputs.insert(reg, input);
                }
                Seed::RegisterAtExit(block, reg) => b.observe_register(f, Site::Term(block), reg)?,
                Seed::RegisterBefore(site, reg) => b.observe_register(f, site, reg)?,
                Seed::Value(_) | Seed::Operand(_) | Seed::BranchCondition(_) | Seed::Site(_)
                | Seed::TransferTarget(_) => {}
            }
        }
        while let Some((block, cell, entry)) = b.pending.pop() {
            // Entry has an implicit external predecessor even when it has a backedge.
            if block == 0 {
                let input = b.input(cell)?;
                b.edge(entry, input)?;
            }
            let join = cfg.has_join(block);
            for pred in cfg.predecessors(block) {
                let def = b.reaching(pred, usize::MAX, cell)?;
                b.edge(entry, def)?;
                if join {
                    b.edge(entry, b.selector(pred))?;
                }
            }
        }
        Ok(b.graph)
    }

    fn node(&mut self, label: Label) -> Result<NodeId, String> {
        self.budget.spend(1)?;
        let node = self.graph.nodes.len();
        self.graph.nodes.push(Node {
            label,
            deps: NONE,
            users: NONE,
        });
        Ok(node)
    }

    fn edge(&mut self, user: NodeId, dep: NodeId) -> Result<(), String> {
        self.budget.spend(1)?;
        if user != dep {
            let i = self.graph.links.len();
            self.graph.links.push(Link {
                user,
                dep,
                next_dep: std::mem::replace(&mut self.graph.nodes[user].deps, i),
                next_user: std::mem::replace(&mut self.graph.nodes[dep].users, i),
            });
        }
        Ok(())
    }

    fn operand(&mut self, user: NodeId, arg: &Operand) -> Result<(), String> {
        match arg {
            Operand::Value(id) => {
                let dep = *self.graph.values.get(id).ok_or("undefined L1 operand")?;
                self.edge(user, dep)?;
            }
            Operand::Imm(_) => self.budget.spend(1)?,
        }
        Ok(())
    }

    fn selector(&self, block: usize) -> NodeId {
        let nodes = &self.graph.blocks[block];
        // On normal return the single continuation is not selected by the call's data.
        if nodes.call {
            nodes.control
        } else {
            nodes.term
        }
    }

    fn define(
        &mut self,
        block: usize,
        point: usize,
        cell: Cell,
        node: NodeId,
    ) -> Result<(), String> {
        self.budget.spend(1)?;
        self.writes
            .entry((block, cell))
            .or_default()
            .push(Definition { point, node });
        Ok(())
    }

    fn reaching(&mut self, block: usize, point: usize, cell: Cell) -> Result<NodeId, String> {
        let local = self
            .writes
            .get(&(block, cell))
            .map_or(&[][..], Vec::as_slice);
        let other = self.clobbers[block].as_slice();
        let latest = |defs: &[Definition]| {
            if point == usize::MAX {
                defs.last().copied()
            } else {
                let index = defs.partition_point(|def| def.point < point);
                index.checked_sub(1).map(|i| defs[i])
            }
        };
        self.budget.spend(
            1 + if point == usize::MAX {
                0
            } else {
                local.len().checked_ilog2().unwrap_or(0) as usize
                    + other.len().checked_ilog2().unwrap_or(0) as usize
            },
        )?;
        let nodes = &self.graph.blocks[block];
        if point == usize::MAX
            && nodes.call
            && !(self.private_slots && matches!(cell, Cell::Slot(_)))
        {
            return Ok(nodes.term);
        }
        if let Some(def) = latest(local)
            .into_iter()
            .chain(latest(other))
            .max_by_key(|d| d.point)
        {
            return Ok(def.node);
        }
        if let Some(&entry) = self.entries.get(&(block, cell)) {
            return Ok(entry);
        }
        let entry = self.node(Label::Internal)?;
        self.entries.insert((block, cell), entry);
        self.pending.push((block, cell, entry));
        Ok(entry)
    }

    fn input(&mut self, cell: Cell) -> Result<NodeId, String> {
        if let Some(&input) = self.inputs.get(&cell) {
            return Ok(input);
        }
        let input = self.node(Label::Input(cell))?;
        self.inputs.insert(cell, input);
        Ok(input)
    }

    fn observe(
        &mut self,
        node: NodeId,
        block: usize,
        point: usize,
        cell: Cell,
    ) -> Result<(), String> {
        let dep = self.reaching(block, point, cell)?;
        self.edge(node, dep)
    }

    fn observe_register(&mut self, f: &Function, site: Site, reg: RegId) -> Result<(), String> {
        let block = match site { Site::Inst(block, _) | Site::Term(block) => block.0 as usize };
        let body = f.blocks.get(block).ok_or("register seed names an unknown block")?;
        let point = match site {
            Site::Inst(_, i) if i < body.insts.len() => i,
            Site::Inst(..) => return Err("register seed names an unknown instruction".into()),
            Site::Term(_) => body.insts.len(),
        };
        let state = self.node(Label::Site(site, SiteKind::Plain))?;
        self.observe(state, block, point, Cell::Reg(reg))?;
        self.edge(state, self.graph.blocks[block].control)?;
        self.graph.observed_registers.insert((site, reg), state);
        Ok(())
    }

    fn opaque(
        &mut self,
        node: NodeId,
        block: usize,
        point: usize,
        regs: &BTreeSet<RegId>,
        host_cells: &[Cell],
    ) -> Result<(), String> {
        for cell in regs
            .iter()
            .copied()
            .map(Cell::Reg)
            .chain([Cell::OtherRegs])
            .chain(host_cells.iter().copied())
        {
            self.observe(node, block, point, cell)?;
        }
        Ok(())
    }
}

fn exact_slots(
    f: &Function,
    frame: Option<&Frame>,
    budget: &mut Budget,
) -> Result<HashMap<Site, usize>, String> {
    let mut exact = HashMap::new();
    let Some(frame) = frame else { return Ok(exact) };
    budget.spend(frame.slots.len().saturating_add(frame.realigned_slots.len()))?;
    let mut stores = HashSet::new();
    for (index, slot) in frame.slots.values().chain(frame.realigned_slots.values()).enumerate() {
        budget.spend(slot.writes.len())?;
        stores.extend(slot.writes.iter().copied());
        if slot.lifetime == SlotLifetime::NonEscaping {
            budget.spend(slot.reads.len().saturating_add(slot.writes.len()))?;
            exact.extend(
                slot.reads
                    .iter()
                    .chain(&slot.writes)
                    .map(|&site| (site, index)),
            );
        }
    }
    budget.spend(frame.disjoint_writes.len())?;
    stores.extend(frame.disjoint_writes.iter().copied());
    // Frame recovery can prune a constant branch, while this graph follows both CFG arms.
    // Keep an exact cell only if every store is accounted for, including any store we
    // cannot classify as a stack access but that the frame contract proves disjoint.
    if !exact.is_empty() {
        for (block, body) in f.blocks.iter().enumerate() {
            budget.spend(1usize.saturating_add(body.insts.len()))?;
            for (point, inst) in body.insts.iter().enumerate() {
                if matches!(inst.op, Op::WriteMem(_))
                    && !stores.contains(&Site::Inst(BlockId(block as u32), point))
                {
                    return Ok(HashMap::new());
                }
            }
        }
    }
    Ok(exact)
}
