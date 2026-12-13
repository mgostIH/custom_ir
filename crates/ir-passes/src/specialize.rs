//! Bounded executable specialization of verified L1. The input function is the
//! general program, not a proof slice. Residual paths execute the same events.
use std::{collections::{BTreeMap, HashMap}, sync::Arc};

use ir_core::{
    MemoryContract,
    ast::*,
    memory::RegisterEffect,
    provenance::{Address, Provenance, Site},
    verify::verify,
};
use ir_eval::pure::eval_pure;

use crate::ReadOnlyImage;

mod control;
mod facts;
mod forward;
mod leaf;
use facts::{Fact, Frame, Scope, State};

#[derive(Clone, Copy, Debug)]
pub struct Budget {
    /// Number of specialized blocks, in addition to the general fallback CFG.
    pub max_blocks: usize,
    /// Number of specialized operations and terminators visited.
    pub max_ops: usize,
    /// Total specialized copies of any one original block.
    pub max_visits_per_block: usize,
    /// Liveness planning work and expansion work (including edge arguments).
    pub max_steps: usize,
}

impl Default for Budget {
    fn default() -> Self {
        Self { max_blocks: 512, max_ops: 16_384, max_visits_per_block: 64, max_steps: 524_288 }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub specialized_blocks: usize,
    pub general_blocks: usize,
    pub folded_branches: usize,
    pub folded_reads: usize,
    pub folded_targets: usize,
    pub memo_hits: usize,
    pub widened: usize,
    pub split_edges: usize,
    pub summarized_calls: usize,
    pub inlined_calls: usize,
    pub pruned_reads: usize,
    pub forwarded_slots: usize,
    pub budget_hit: bool,
}

pub struct Residual {
    pub function: Function,
    pub provenance: Provenance,
    /// Origin block for each emitted block; the same origin can occur repeatedly.
    pub blocks: Vec<BlockId>,
    pub stats: Stats,
}

/// The supplied bytes must match memory at entry. Within admitted ranges, an
/// ordinary successful memory access has byte-RAM semantics, and accesses to
/// disjoint addresses cannot change those bytes. Calls, devices, barriers, traps,
/// input callbacks and potentially aliasing stores invalidate the byte facts.
/// Reads themselves are retained, including their faults and ordering. The
/// register bindings are entry preconditions, not writes injected into the IR.
pub fn specialize(
    f: &Function, source: &Provenance, bindings: &BTreeMap<RegId, Bits>, image: &ReadOnlyImage<'_>,
    memory: MemoryContract, budget: Budget,
) -> Result<Residual, String> {
    specialize_impl(f, source, bindings, image, budget, Policy { memory, closed: Closed::default(), resolve: None, replay: false })
}

/// Exact installed machine body and the call site's architectural resume point.
/// A normal exit must be a machine jump to this point; not an ABI prediction.
pub struct Leaf {
    pub function: Arc<Function>,
    pub provenance: Arc<Provenance>,
    pub resume: Address,
}

pub type ResolveLeaf<'a> = dyn FnMut(BlockId, Address) -> Option<Leaf> + 'a;

#[derive(Default)]
pub struct Closed<'a> {
    /// Track native 32- or 64-bit entry pointers without assuming alignment.
    pub stack_pointer: Option<RegId>,
    /// Permanently mapped, immutable, fault-free byte RAM, without observable
    /// read callbacks. Never include initial writable data here.
    pub immutable: Option<ReadOnlyImage<'a>>,
    pub inline_leaves: bool,
    /// Integer and FP result banks checked for opaque values on each
    /// machine return. Neither bank may hold opaque tokens at entry.
    pub result_regs: [&'a [RegId]; 2],
    /// Additional machine call premises. Absent for generic L1.
    pub leaf_abi: Option<LeafAbi<'a>>,
}

#[derive(Clone, Copy)]
pub struct LeafAbi<'a> {
    /// [entry SP - bytes, entry SP) is nonwrapping and disjoint from the image.
    pub private_bytes: u64,
    /// At root entry these registers cannot carry opaque save/restore tokens.
    pub arguments: &'a [RegId],
    /// Partial reads of an opaque spill fault, never produce a narrower token.
    pub min_token_width: Width,
    /// Reserved validity source handled identically in root and leaf replay.
    pub status_input: (u32, Width),
}

struct Policy<'a, 'i, 'r> {
    memory: MemoryContract,
    closed: Closed<'i>,
    resolve: Option<&'a mut ResolveLeaf<'r>>,
    replay: bool,
}

/// Additional closed-image premises: ordinary accesses use flat, unaliased
/// byte RAM; input events do not change memory; each resolved call executes
/// exactly the supplied verified body (no interposition or implicit effects).
/// Stores are forwarded only on successful paths, byte for byte. Unknown
/// writes kill all mutable facts. Calls stay opaque unless a verified leaf
/// has been explored completely, including its architectural return target.
pub fn specialize_closed<'i>(
    f: &Function, source: &Provenance, bindings: &BTreeMap<RegId, Bits>, image: &ReadOnlyImage<'i>,
    budget: Budget, closed: Closed<'i>, resolve: &mut ResolveLeaf<'_>,
) -> Result<Residual, String> {
    specialize_impl(f, source, bindings, image, budget, Policy {
        memory: MemoryContract::PreciseFaults, closed, resolve: Some(resolve), replay: false,
    })
}

/// Private observation registers for machine replay. Writes commit the
/// current bank without modeling a host call or changing architectural
/// state. One disjoint register per supported opaque-token width.
pub fn use_register(width: Width) -> Option<RegId> {
    matches!(width.bits(), 32 | 64 | 128).then(|| RegId(0xf000 + width.bits()))
}

pub(crate) fn use_check(op: &Op) -> bool {
    matches!(*op, Op::WriteReg(reg, width) if Some(reg) == use_register(width))
}

/// The caller reserves the observation registers in all supplied machine
/// bodies and lowers the checks after the last optimizing pass.
pub fn specialize_replay<'i>(
    f: &Function, source: &Provenance, bindings: &BTreeMap<RegId, Bits>, image: &ReadOnlyImage<'i>,
    budget: Budget, calls: Option<(Closed<'i>, &mut ResolveLeaf<'_>)>,
) -> Result<Residual, String> {
    let (closed, resolve) = calls.map_or_else(|| (Closed::default(), None), |(c, r)| (c, Some(r)));
    specialize_impl(f, source, bindings, image, budget, Policy {
        memory: MemoryContract::PreciseFaults, closed, resolve, replay: true,
    })
}

fn specialize_impl<'i>(
    f: &Function, source: &Provenance, bindings: &BTreeMap<RegId, Bits>, image: &ReadOnlyImage<'i>,
    budget: Budget, policy: Policy<'_, 'i, '_>,
) -> Result<Residual, String> {
    verify(f)?;
    let mut stack_width = None;
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op
            && Some(reg) == policy.closed.stack_pointer && matches!(width, Width::B32 | Width::B64)
        {
            stack_width = Some(width);
        }
        if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op
            && bindings.get(&reg).is_some_and(|bits| bits.width() != width)
        {
            return Err(format!("entry binding for register {} must have width {width}", reg.0));
        }
    }
    let mut steps = budget.max_steps;
    let unchanged = || Residual {
        function: f.clone(), provenance: source.clone(),
        blocks: (0..f.blocks.len()).map(|i| BlockId(i as u32)).collect(),
        stats: Stats { general_blocks: f.blocks.len(), budget_hit: true, ..Stats::default() },
    };
    let Some(live) = live_ins(f, &mut steps) else { return Ok(unchanged()) };
    let mut initial = State { image: !image.is_empty(), ..Default::default() };
    if let Some(abi) = policy.closed.leaf_abi {
        initial.regs.extend(abi.arguments.iter().map(|&reg| (reg, Fact::Defined)));
    }
    initial.regs.extend(bindings.iter().map(|(&reg, bits)| (reg, Fact::Constant(bits.clone()))));
    if let Some((sp, width)) = policy.closed.stack_pointer.zip(stack_width) {
        // Preserve the frame identity across calls, even when the caller
        // supplied a concrete stack address. Use its bits for alignment tests.
        if policy.closed.leaf_abi.is_some() && let Some(base) = bindings.get(&sp) {
            initial.low = (width.bits(), base.low_u64());
        }
        if policy.closed.leaf_abi.is_some() || !bindings.contains_key(&sp) {
            initial.regs.insert(sp, Fact::Frame(Frame::entry(width)));
        }
    }
    let caller_copies = if policy.closed.inline_leaves {
        leaf::copied_results(f, policy.closed.result_regs)
    } else { Default::default() };
    let mut builder = Builder {
        input: f, source, image, policy, budget, steps,
        caller_copies, leaf_visits: HashMap::new(),
        params: HashMap::with_capacity(f.params.len()),
        blocks: Vec::new(), provenance: Provenance::new(), pending: Vec::new(),
        general: vec![None; f.blocks.len()], variants: (0..f.blocks.len()).map(|_| Vec::new()).collect(),
        selectors: f.blocks.iter().zip(&live).map(|(b, uses)| control::selectors(b, uses)).collect(), live,
        stats: Stats::default(), ops: 0, next: 0, scratch: Vec::new(),
    };
    let mut params = Vec::with_capacity(f.params.len());
    for &param in &f.params {
        let output = builder.binding(param.width)?;
        builder.params.insert(param.id, Operand::Value(output.id));
        params.push(output);
    }
    let entry = builder.admit(BlockId(0), Some(initial), Vec::new(), 0)?;
    if entry.0 != 0 || builder.stats.budget_hit { return Ok(unchanged()); }
    while let Some(pending) = builder.pending.pop() { builder.emit(pending)?; }
    let (blocks, origins) = builder.blocks.into_iter().map(|(origin, block)| {
        (block.expect("each allocated residual block was emitted"), origin)
    }).unzip();
    let mut function = Function { name: f.name.clone(), params, returns: f.returns.clone(), blocks };
    if let Some(sp) = builder.policy.closed.stack_pointer && !builder.stats.budget_hit {
        (builder.stats.forwarded_slots, builder.stats.budget_hit) = forward::forward(&mut function, sp,
            builder.policy.closed.leaf_abi, &mut builder.steps);
    }
    verify(&function)?;
    Ok(Residual { function, provenance: builder.provenance, blocks: origins, stats: builder.stats })
}

/// Make every cross-block SSA use explicit at each clone boundary. A general
/// block can therefore share code between any number of specialized predecessors
/// without relying on an original definition that no longer dominates it.
fn live_ins(f: &Function, steps: &mut usize) -> Option<Vec<BTreeMap<ValueId, Width>>> {
    let mut defs = HashMap::new();
    let mut pred = vec![Vec::new(); f.blocks.len()];
    for (i, block) in f.blocks.iter().enumerate() {
        spend(steps, 1 + block.params.len())?;
        defs.extend(block.params.iter().map(|b| (b.id, (i, b.width))));
        for inst in &block.insts {
            spend(steps, 1 + inst.results.len())?;
            defs.extend(inst.results.iter().map(|b| (b.id, (i, b.width))));
        }
        for edge in block.term.edges() { pred[edge.block.0 as usize].push(i); }
    }
    let mut live = vec![BTreeMap::new(); f.blocks.len()];
    let mut todo = Vec::new();
    for (i, block) in f.blocks.iter().enumerate() {
        let mut ok = Some(());
        let mut use_arg = |arg: &Operand| {
            if ok.is_none() { return; }
            ok = spend(steps, 1);
            if let Operand::Value(id) = arg && let Some(&(def, width)) = defs.get(id) && def != i
                && live[i].insert(*id, width).is_none()
            {
                todo.push((i, *id, def, width));
            }
        };
        for inst in &block.insts { inst.args.iter().for_each(&mut use_arg); }
        block.term.visit_operands(use_arg);
        ok?;
    }
    while let Some((i, id, def, width)) = todo.pop() {
        spend(steps, 1 + pred[i].len())?;
        for &p in &pred[i] {
            if p != def && live[p].insert(id, width).is_none() {
                todo.push((p, id, def, width));
            }
        }
    }
    // Reserve room for explicit cross-block uses even on the general CFG.
    for (i, predecessors) in pred.iter().enumerate() {
        spend(steps, live[i].len().checked_mul(predecessors.len())?)?;
    }
    Some(live)
}

fn spend(steps: &mut usize, work: usize) -> Option<()> {
    let remaining = steps.checked_sub(work);
    *steps = remaining.unwrap_or(0);
    remaining?;
    Some(())
}

// Ordered by admission, never by hash iteration. Dynamic arguments are holes,
// not residual SSA names; they still travel on every predecessor edge.
struct Variant {
    id: BlockId,
    state: State,
    incoming: Vec<Option<Fact>>,
    forks: usize,
    dynamic_branch: bool,
}

struct Pending {
    id: BlockId,
    variant: Option<usize>,
}

struct Builder<'a, 'i, 'r> {
    input: &'a Function,
    source: &'a Provenance,
    image: &'a ReadOnlyImage<'i>,
    policy: Policy<'a, 'i, 'r>,
    budget: Budget,
    steps: usize,
    caller_copies: std::collections::BTreeSet<RegId>,
    leaf_visits: HashMap<(Address, BlockId), usize>,
    live: Vec<BTreeMap<ValueId, Width>>,
    params: HashMap<ValueId, Operand>,
    blocks: Vec<(BlockId, Option<Block>)>,
    provenance: Provenance,
    pending: Vec<Pending>,
    general: Vec<Option<BlockId>>,
    variants: Vec<Vec<Variant>>,
    selectors: Vec<Vec<usize>>,
    stats: Stats,
    ops: usize,
    next: u64,
    scratch: Vec<Bits>,
}

impl Builder<'_, '_, '_> {
    fn binding(&mut self, width: Width) -> Result<Binding, String> {
        let id = ValueId(u32::try_from(self.next).map_err(|_| "residual has too many SSA definitions")?);
        self.next += 1;
        Ok(Binding { id, width })
    }

    fn admit(&mut self, origin: BlockId, state: Option<State>, mut incoming: Vec<Option<Fact>>, forks: usize) -> Result<BlockId, String> {
        let i = origin.0 as usize;
        let block = &self.input.blocks[i];
        let ops = block.insts.len() + 1;
        let mut candidate = None;
        if let Some(mut state) = state {
            let variants = &self.variants[i];
            let selectors = &self.selectors[i];
            let cost = state.cost() + incoming.len();
            let mut widen = None;
            // Look up pending blocks too. In particular, a backedge can close
            // a loop even when admitting another variant would exceed a cap.
            for prior in variants {
                if spend(&mut self.steps, 1 + incoming.len()).is_none() { break; }
                if prior.incoming == incoming {
                    if spend(&mut self.steps, cost).is_none() { break; }
                    if prior.state == state {
                        self.stats.memo_hits += 1;
                        return Ok(prior.id);
                    }
                }
                // Preserve selectors that resolved a branch (distinct switch
                // states). If the test stayed dynamic, a changing selector
                // can itself be the induction variable, as in i < input.
                if forks > prior.forks && matches!(block.term, Term::BranchIf { .. })
                    && (prior.dynamic_branch || selectors.iter().all(|&n| incoming[n] == prior.incoming[n]))
                    && spend(&mut self.steps, cost).is_some()
                    && prior.state.image == state.image && prior.state.ram == state.ram
                    && (prior.dynamic_branch || prior.state.frame == state.frame)
                {
                    widen = Some(prior);
                }
            }
            if let Some(prior) = widen {
                for (value, old) in incoming.iter_mut().zip(&prior.incoming) {
                    if value != old { *value = None; }
                }
                state.intersect(&prior.state);
                self.stats.widened += 1;
                for prior in variants {
                    if spend(&mut self.steps, cost).is_none() { break; }
                    if prior.incoming == incoming && prior.state == state {
                        self.stats.memo_hits += 1;
                        return Ok(prior.id);
                    }
                }
            }
            let mut work = ops + cost + block.insts.iter().map(|inst| inst.args.len() + inst.results.len()).sum::<usize>()
                + block.term.edges().map(|e| self.live[e.block.0 as usize].len()).sum::<usize>();
            block.term.visit_operands(|_| work += 1);
            if self.stats.specialized_blocks >= self.budget.max_blocks
                || variants.len() >= self.budget.max_visits_per_block
                || ops > self.budget.max_ops - self.ops || spend(&mut self.steps, work).is_none()
            {
                self.stats.budget_hit = true;
            } else {
                self.stats.specialized_blocks += 1;
                self.ops += ops;
                candidate = Some(state);
            }
        }
        if candidate.is_none() && let Some(id) = self.general[i] { return Ok(id); }
        let id = BlockId(u32::try_from(self.blocks.len()).map_err(|_| "residual has too many blocks")?);
        let variant = if let Some(state) = candidate {
            let n = self.variants[i].len();
            self.variants[i].push(Variant { id, state, incoming, forks, dynamic_branch: false });
            Some(n)
        } else {
            self.stats.general_blocks += 1;
            self.general[i] = Some(id);
            None
        };
        self.blocks.push((origin, None));
        self.pending.push(Pending { id, variant });
        Ok(id)
    }

    fn operand(&self, arg: &Operand, vars: &HashMap<ValueId, Operand>) -> Operand {
        match arg {
            Operand::Imm(_) => arg.clone(),
            Operand::Value(v) => vars.get(v).unwrap_or_else(|| &self.params[v]).clone(),
        }
    }

    fn edge(&mut self, edge: &mut Edge, scope: &Scope, state: Option<State>, forks: usize) -> Result<(), String> {
        let origin = edge.block;
        edge.args.extend(self.live[origin.0 as usize].keys().map(|v| self.operand(&Operand::Value(*v), &scope.vars)));
        let incoming = if state.is_some() { edge.args.iter().map(|arg| scope.fact(arg)).collect() } else { Vec::new() };
        edge.block = self.admit(origin, state, incoming, forks)?;
        Ok(())
    }

    /// Shared by root clones and leaf paths. A frame hit changes only uses
    /// *after* the access; the check, memory operation and PC remain intact.
    fn instruction(&mut self, inst: &Inst, scope: &mut Scope, state: Option<&mut State>) -> Result<Option<Inst>, String> {
        let args: Vec<_> = inst.args.iter().map(|arg| self.operand(arg, &scope.vars)).collect();
        let op = &inst.op;
        let mut replace = None;
        if let Some(s) = state {
            if self.policy.replay && use_check(op) {
                if scope.non_opaque(&args[0]) { return Ok(None); }
                return Ok(Some(Inst { results: Vec::new(), op: op.clone(), args }));
            }
            if !op.is_total_pure() {
                if let Op::ReadMem(access) = op && let Some(addr) = imm(&args[0])
                    && matches!(addr.width(), Width::B32 | Width::B64)
                    && let Some(bits) = self.policy.closed.immutable.as_ref().and_then(|m| m.read(addr.low_u64(), *access))
                {
                    scope.vars.insert(inst.results[0].id, Operand::Imm(bits));
                    self.stats.folded_reads += 1;
                    self.stats.pruned_reads += 1;
                    return Ok(None);
                }
                replace = s.event(op, scope, &args, self.image, &self.policy);
                self.stats.folded_reads += usize::from(matches!(op, Op::ReadMem(_)) && matches!(replace, Some(Fact::Constant(_))));
            } else if matches!(op, Op::Select) && let Some(test) = imm(&args[0]) {
                scope.vars.insert(inst.results[0].id, args[if test.low_u64() == 0 { 2 } else { 1 }].clone());
                return Ok(None);
            } else if let Op::Extract { lo: 0, width } = op && width.bits() <= s.low.0
                && let Some(offset) = scope.frame(&args[0])
                && width.bits() <= offset.low_bits()
            {
                scope.vars.insert(inst.results[0].id, Operand::Imm(Bits::from_u64(*width, offset.offset.wrapping_add(s.low.1))));
                return Ok(None);
            } else if let Some(offset) = scope.relative(op, &args) {
                replace = Some(Fact::Frame(offset));
            } else {
                let mut concrete = [None; 3];
                if args.len() <= concrete.len() && args.iter().zip(&mut concrete).all(|(arg, out)| {
                    *out = imm(arg);
                    out.is_some()
                }) {
                    let zero = Bits::from_u64(Width::B1, 0);
                    let refs = concrete.map(|v| v.unwrap_or(&zero));
                    eval_pure(op, &refs[..args.len()], &mut self.scratch).map_err(String::from)?;
                    for (result, value) in inst.results.iter().zip(self.scratch.drain(..)) {
                        scope.vars.insert(result.id, Operand::Imm(value));
                    }
                    return Ok(None);
                }
            }
        }
        let mut results = Vec::with_capacity(inst.results.len());
        for result in &inst.results {
            let binding = self.binding(result.width)?;
            scope.bind(result.id, binding.id, replace.take().as_ref());
            results.push(binding);
        }
        Ok(Some(Inst { results, op: op.clone(), args }))
    }

    fn emit(&mut self, pending: Pending) -> Result<(), String> {
        let Pending { id, variant } = pending;
        let origin = self.blocks[id.0 as usize].0;
        let input = self.input;
        let i = origin.0 as usize;
        let block = &input.blocks[i];
        let variant = variant.map(|n| &self.variants[i][n]);
        let mut state = variant.map(|v| v.state.clone());
        let forks = variant.map_or(0, |v| v.forks);
        let mut choices = control::Choices::default();
        let track_choices = state.is_some() && self.ops < self.budget.max_ops
            && block.term.edges().any(|e| !self.selectors[e.block.0 as usize].is_empty());
        let mut scope = Scope::default();
        let mut params = Vec::with_capacity(block.params.len() + self.live[i].len());
        let live = std::mem::take(&mut self.live[i]);
        for (n, (key, width)) in block.params.iter().map(|b| (b.id, b.width)).chain(live.iter().map(|(&id, &w)| (id, w))).enumerate() {
            let param = self.binding(width)?;
            scope.bind(key, param.id, pending.variant.and_then(|v| self.variants[i][v].incoming[n].as_ref()));
            params.push(param);
        }
        self.live[i] = live;
        let mut insts = Vec::with_capacity(block.insts.len());
        for (point, inst) in block.insts.iter().enumerate() {
            let Some(output) = self.instruction(inst, &mut scope, state.as_mut())? else { continue };
            if let Some(bundle) = self.source.get(&Site::Inst(origin, point)) {
                self.provenance.insert(Site::Inst(id, insts.len()), bundle.clone());
            }
            if track_choices { choices.record(&output, &mut self.scratch)?; }
            insts.push(output);
        }
        let mut term = block.term.clone();
        term.visit_operands_mut(|arg| {
            if matches!(arg, Operand::Value(_)) { *arg = self.operand(arg, &scope.vars); }
        });
        let decision = if let Term::BranchIf { cond: Operand::Imm(cond), .. } = &term && state.is_some() {
            Some(cond.low_u64() != 0)
        } else { None };
        if let Some(taken) = decision && let Term::BranchIf { yes, no, .. } = term {
            self.stats.folded_branches += 1;
            term = Term::Jump(if taken { yes } else { no });
        }
        if matches!(term, Term::BranchIf { .. }) && let Some(n) = pending.variant {
            self.variants[i][n].dynamic_branch = true;
        }
        if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &term
            && matches!(&block.term, Term::Call { target: Operand::Value(_), .. } | Term::IndirectJump { target: Operand::Value(_), .. })
            && matches!(target, Operand::Imm(_))
        {
            self.stats.folded_targets += 1;
        }
        let mut connected = false;
        if let Term::Call { context, target, .. } = &term && let Some(s) = &mut state {
            let before = std::mem::take(s);
            if let (Some(resolve), Some(context), Some(target)) = (&mut self.policy.resolve, imm(context), imm(target))
                && spend(&mut self.steps, 1).is_some()
            {
                let address = Address { context: ContextId(context.low_u64() as u32), pc: target.low_u64() };
                if let Some(leaf) = resolve(origin, address)
                    && leaf::reserve_verification(&leaf.function, &mut self.steps).is_some()
                {
                    verify(&leaf.function)?;
                    connected = self.link_leaf(origin, address, &leaf, before, &scope, &mut term, forks)?;
                }
            }
        }
        if !connected && track_choices && let Term::Jump(edge) = &mut term {
            let dest = edge.block.0 as usize;
            if spend(&mut self.steps, 1 + edge.args.len() + self.live[dest].len()).is_some()
                && let Some((source, mut no)) = choices.split(edge, &self.selectors[dest])
            {
                let Term::Jump(mut yes) = term else { unreachable!() };
                let cond = if source.width == Width::B1 { source.id } else {
                    let test = self.binding(Width::B1)?;
                    insts.push(Inst { results: vec![test], op: Op::Binary(Binary::Eq),
                        args: vec![Operand::Value(source.id), Operand::Imm(Bits::from_u64(source.width, 0))] });
                    self.ops += 1;
                    std::mem::swap(&mut yes, &mut no);
                    test.id
                };
                term = Term::BranchIf { cond: Operand::Value(cond), yes, no };
                self.stats.split_edges += 1;
            }
        }
        if !connected {
            let guard = control::alignment(&term, &insts, &scope);
            let forks = forks + usize::from(matches!(term, Term::BranchIf { .. }));
            let mut edges = term.edges_mut().peekable();
            while let Some(edge) = edges.next() {
                let yes = edges.peek().is_some();
                let mut next = if yes { state.clone() } else { state.take() };
                if let (Some(s), Some((taken, low))) = (&mut next, guard) && yes == taken { s.low = low; }
                self.edge(edge, &scope, next, forks)?;
            }
        }
        if let Some(bundle) = self.source.get(&Site::Term(origin)) {
            self.provenance.insert(Site::Term(id), bundle.clone());
        }
        self.blocks[id.0 as usize].1 = Some(Block { params, insts, term });
        Ok(())
    }
}

fn imm(arg: &Operand) -> Option<&Bits> {
    if let Operand::Imm(bits) = arg { Some(bits) } else { None }
}

#[cfg(test)]
mod tests;
