//! Bounded executable specialization of verified L1. The input function is the
//! general program, not a proof slice. Residual paths execute the same events.
use std::collections::{BTreeMap, HashMap};

use ir_core::{
    MemoryContract,
    ast::*,
    memory::RegisterEffect,
    provenance::{Provenance, Site},
    verify::verify,
};
use ir_eval::pure::eval_pure;

use crate::ReadOnlyImage;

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
        Self { max_blocks: 256, max_ops: 16_384, max_visits_per_block: 32, max_steps: 65_536 }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Stats {
    pub specialized_blocks: usize,
    pub general_blocks: usize,
    pub folded_branches: usize,
    pub folded_reads: usize,
    pub folded_targets: usize,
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
    verify(f)?;
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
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
    let mut builder = Builder {
        input: f, source, image, memory, budget, steps, live,
        params: HashMap::with_capacity(f.params.len()),
        blocks: Vec::new(), provenance: Provenance::new(), pending: Vec::new(),
        general: vec![None; f.blocks.len()], visits: vec![0; f.blocks.len()],
        stats: Stats::default(), ops: 0, next: 0, scratch: Vec::new(),
    };
    let mut params = Vec::with_capacity(f.params.len());
    for &param in &f.params {
        let output = builder.binding(param.width)?;
        builder.params.insert(param.id, Operand::Value(output.id));
        params.push(output);
    }
    let entry = builder.admit(BlockId(0), Some(State { regs: bindings.clone(), bytes: !image.is_empty() }), Vec::new())?;
    if entry.0 != 0 || builder.stats.budget_hit { return Ok(unchanged()); }
    while let Some(pending) = builder.pending.pop() { builder.emit(pending)?; }
    let (blocks, origins) = builder.blocks.into_iter().map(|(origin, block)| {
        (block.expect("each allocated residual block was emitted"), origin)
    }).unzip();
    let function = Function { name: f.name.clone(), params, returns: f.returns.clone(), blocks };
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
    Some(live)
}

fn spend(steps: &mut usize, work: usize) -> Option<()> {
    *steps = steps.checked_sub(work)?;
    Some(())
}

#[derive(Clone)]
struct State {
    regs: BTreeMap<RegId, Bits>,
    bytes: bool,
}

struct Pending {
    id: BlockId,
    state: Option<State>,
    incoming: Vec<Option<Bits>>,
}

struct Builder<'a, 'i> {
    input: &'a Function,
    source: &'a Provenance,
    image: &'a ReadOnlyImage<'i>,
    memory: MemoryContract,
    budget: Budget,
    steps: usize,
    live: Vec<BTreeMap<ValueId, Width>>,
    params: HashMap<ValueId, Operand>,
    blocks: Vec<(BlockId, Option<Block>)>,
    provenance: Provenance,
    pending: Vec<Pending>,
    general: Vec<Option<BlockId>>,
    visits: Vec<usize>,
    stats: Stats,
    ops: usize,
    next: u64,
    scratch: Vec<Bits>,
}

impl Builder<'_, '_> {
    fn binding(&mut self, width: Width) -> Result<Binding, String> {
        let id = ValueId(u32::try_from(self.next).map_err(|_| "residual has too many SSA definitions")?);
        self.next += 1;
        Ok(Binding { id, width })
    }

    fn admit(&mut self, origin: BlockId, mut state: Option<State>, mut incoming: Vec<Option<Bits>>) -> Result<BlockId, String> {
        let i = origin.0 as usize;
        let ops = self.input.blocks[i].insts.len() + 1;
        if let Some(s) = &state {
            if self.stats.specialized_blocks >= self.budget.max_blocks
                || self.visits[i] >= self.budget.max_visits_per_block
                || ops > self.budget.max_ops - self.ops
                || spend(&mut self.steps, ops.saturating_add(incoming.len()).saturating_add(s.regs.len())).is_none()
            {
                self.stats.budget_hit = true;
                state = None;
                incoming = Vec::new();
            } else {
                self.stats.specialized_blocks += 1;
                self.ops += ops;
                self.visits[i] += 1;
            }
        }
        if state.is_none() && let Some(id) = self.general[i] { return Ok(id); }
        let id = BlockId(u32::try_from(self.blocks.len()).map_err(|_| "residual has too many blocks")?);
        if state.is_none() {
            self.stats.general_blocks += 1;
            self.general[i] = Some(id);
        }
        self.blocks.push((origin, None));
        self.pending.push(Pending { id, state, incoming });
        Ok(id)
    }

    fn operand(&self, arg: &Operand, vars: &HashMap<ValueId, Operand>) -> Operand {
        match arg {
            Operand::Imm(_) => arg.clone(),
            Operand::Value(v) => vars.get(v).unwrap_or_else(|| &self.params[v]).clone(),
        }
    }

    fn edge(&mut self, edge: &mut Edge, vars: &HashMap<ValueId, Operand>, state: Option<State>) -> Result<(), String> {
        let origin = edge.block;
        edge.args.extend(self.live[origin.0 as usize].keys().map(|v| self.operand(&Operand::Value(*v), vars)));
        let incoming = if state.is_some() { edge.args.iter().map(|arg| imm(arg).cloned()).collect() } else { Vec::new() };
        edge.block = self.admit(origin, state, incoming)?;
        Ok(())
    }

    fn emit(&mut self, pending: Pending) -> Result<(), String> {
        let Pending { id, mut state, incoming } = pending;
        let origin = self.blocks[id.0 as usize].0;
        let input = self.input;
        let i = origin.0 as usize;
        let block = &input.blocks[i];
        let mut vars = HashMap::new();
        let mut params = Vec::with_capacity(block.params.len() + self.live[i].len());
        let live = std::mem::take(&mut self.live[i]);
        for (n, (key, width)) in block.params.iter().map(|b| (b.id, b.width)).chain(live.iter().map(|(&id, &w)| (id, w))).enumerate() {
            let param = self.binding(width)?;
            let arg = incoming.get(n).and_then(|b| b.as_ref()).map_or(Operand::Value(param.id), |b| Operand::Imm(b.clone()));
            vars.insert(key, arg);
            params.push(param);
        }
        self.live[i] = live;
        let mut insts = Vec::with_capacity(block.insts.len());
        let zero = Bits::from_u64(Width::B1, 0);
        for (point, inst) in block.insts.iter().enumerate() {
            let args: Vec<_> = inst.args.iter().map(|arg| self.operand(arg, &vars)).collect();
            let mut replace = None;
            if let Some(s) = &mut state {
                let op = &inst.op;
                if self.memory.register_effect(op) == RegisterEffect::Clobber {
                    s.regs.clear();
                    s.bytes = false;
                } else if let Op::ReadReg(reg, _) = op {
                    replace = s.regs.get(reg).cloned();
                } else if let Op::WriteReg(reg, _) = op {
                    if let Some(value) = imm(&args[0]) { s.regs.insert(*reg, value.clone()); }
                    else { s.regs.remove(reg); }
                } else if let Op::ReadMem(access) = op {
                    if s.bytes {
                        replace = imm(&args[0]).and_then(|addr| self.image.read(addr.low_u64(), *access));
                        self.stats.folded_reads += usize::from(replace.is_some());
                    }
                } else if let Op::WriteMem(access) = op {
                    s.bytes &= imm(&args[0]).is_some_and(|addr| disjoint_store(self.image, addr, *access));
                } else if matches!(op, Op::ReadInput(..)) {
                    s.bytes = false;
                } else if op.is_total_pure() {
                    // L1 total pure operations have at most three operands.
                    let mut concrete = [None; 3];
                    if args.len() <= concrete.len() && args.iter().zip(&mut concrete).all(|(arg, out)| {
                        *out = imm(arg);
                        out.is_some()
                    }) {
                        let refs = concrete.map(|v| v.unwrap_or(&zero));
                        eval_pure(op, &refs[..args.len()], &mut self.scratch).map_err(String::from)?;
                        for (result, value) in inst.results.iter().zip(self.scratch.drain(..)) {
                            vars.insert(result.id, Operand::Imm(value));
                        }
                        continue;
                    }
                }
            }
            let results = inst.results.iter().map(|result| {
                let binding = self.binding(result.width)?;
                vars.insert(result.id, replace.as_ref().map_or(Operand::Value(binding.id), |b| Operand::Imm(b.clone())));
                Ok(binding)
            }).collect::<Result<_, String>>()?;
            if let Some(bundle) = self.source.get(&Site::Inst(origin, point)) {
                self.provenance.insert(Site::Inst(id, insts.len()), bundle.clone());
            }
            insts.push(Inst { results, op: inst.op.clone(), args });
        }
        let mut term = block.term.clone();
        term.visit_operands_mut(|arg| {
            if matches!(arg, Operand::Value(_)) { *arg = self.operand(arg, &vars); }
        });
        let decision = if let Term::BranchIf { cond: Operand::Imm(cond), .. } = &term && state.is_some() {
            Some(cond.low_u64() != 0)
        } else { None };
        if let Some(taken) = decision && let Term::BranchIf { yes, no, .. } = term {
            self.stats.folded_branches += 1;
            term = Term::Jump(if taken { yes } else { no });
        }
        if let Term::Call { target, .. } | Term::IndirectJump { target, .. } = &term {
            if matches!(&block.term, Term::Call { target: Operand::Value(_), .. } | Term::IndirectJump { target: Operand::Value(_), .. })
                && matches!(target, Operand::Imm(_))
            {
                self.stats.folded_targets += 1;
            }
            if matches!(term, Term::Call { .. }) && let Some(s) = &mut state {
                s.regs.clear();
                s.bytes = false;
            }
        }
        {
            let mut edges = term.edges_mut().peekable();
            while let Some(edge) = edges.next() {
                self.edge(edge, &vars, if edges.peek().is_some() { state.clone() } else { state.take() })?;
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

fn disjoint_store(image: &ReadOnlyImage<'_>, addr: &Bits, access: Access) -> bool {
    let start = addr.low_u64();
    let width = u64::from(access.width.bits() / 8);
    if !start.is_multiple_of(width) || !start.is_multiple_of(u64::from(access.align)) { return false; }
    let Some(last) = start.checked_add(width - 1) else { return false };
    if addr.width().bits() < 64 && last >> addr.width().bits() != 0 { return false; }
    let ranges = image.ranges();
    let i = ranges.partition_point(|&(base, bytes)| base + (bytes.len() as u64 - 1) < start);
    ranges.get(i).is_none_or(|&(base, _)| last < base)
}

#[cfg(test)]
mod tests;
