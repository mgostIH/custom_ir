//! Bounded projection at a block terminator, on normal executions from entry.

use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

use ir_analysis::{
    frame::{Frame, FrameContract},
    slice::{MemoryPolicy, Seed, Slice, SliceGraph},
    value::{AbsVal, ValueAnalysis},
};
use ir_core::{
    ast::{Access, Binary, BlockId, Edge, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::Site,
};
use ir_passes::ReadOnlyImage;

use crate::{Aig, Lit, Word, blast};

mod cfg;
mod constraints;
mod memory;
#[cfg(test)]
mod tests;

/// Resource caps for a projected slice and the SAT queries made against it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_blocks: usize,
    pub max_ops: usize,
    pub max_gates: usize,
    pub max_calls: usize,
    pub max_conflicts: u64,
    pub max_table_cells: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_blocks: 64,
            max_ops: 512,
            max_gates: 100_000,
            max_calls: 512,
            max_conflicts: 50_000,
            max_table_cells: 256,
        }
    }
}

pub(crate) struct Projection {
    pub aig: Aig,
    pub guard: Lit,
    pub outputs: Vec<Word>,
    /// If true, every output tuple under `guard` has a successful execution
    /// under the supplied contract (including immutable ranges and any private
    /// frame). This does not certify unobserved values in a satisfying assignment.
    /// This is existential over conforming hosts, not a claim about a fixed
    /// callback, trace, or RAM layout. Entry parameters, initialized registers,
    /// and successful ordered ReadInput replies are free. An unused generic
    /// read may complete with any reply consistent with the immutable image.
    /// If false, `guard` still overapproximates concrete reachability, but SAT
    /// alone is not evidence that an output tuple is reachable.
    pub exact: bool,
    /// The part of `guard` that may depend on an unmodeled operation, address, or byte.
    /// UNSAT here is sufficient to recover exactness for the whole projection.
    pub imprecise: Lit,
}

pub(crate) enum Encode {
    Projected(Projection),
    Unsupported,
    Limit,
}

enum Stop {
    Unsupported,
    Limit,
    Invalid(String),
}

type ResultOf<T> = Result<T, Stop>;

/// `f` must be verified, and `facts` and `frame` must describe this exact IR.
/// Supplying a private frame asserts the stack and ordinary RAM contracts of
/// `Frame`; the encoder cannot validate these against an arbitrary caller/host.
pub(crate) fn encode(
    f: &Function,
    facts: &ValueAnalysis,
    at: BlockId,
    outputs: &[&Operand],
    readonly: &ReadOnlyImage<'_>,
    frame: Option<&Frame>,
    limits: Limits,
) -> Result<Option<Projection>, String> {
    Ok(match encode_detailed(f, facts, at, outputs, readonly, frame, limits)? {
        Encode::Projected(projection) => Some(projection),
        Encode::Unsupported | Encode::Limit => None,
    })
}

pub(crate) fn encode_detailed(
    f: &Function,
    facts: &ValueAnalysis,
    at: BlockId,
    outputs: &[&Operand],
    readonly: &ReadOnlyImage<'_>,
    frame: Option<&Frame>,
    limits: Limits,
) -> Result<Encode, String> {
    match build(f, facts, at, outputs, memory::Memory::new(readonly, frame, limits), frame, limits) {
        Ok(projection) => Ok(Encode::Projected(projection)),
        Err(Stop::Unsupported) => Ok(Encode::Unsupported),
        Err(Stop::Limit) => Ok(Encode::Limit),
        Err(Stop::Invalid(error)) => Err(error),
    }
}

struct Work(usize);

impl Work {
    fn charge(&mut self, n: usize) -> ResultOf<()> {
        self.0 = self.0.checked_sub(n).ok_or(Stop::Limit)?;
        Ok(())
    }
}

fn build(
    f: &Function,
    facts: &ValueAnalysis,
    at: BlockId,
    outputs: &[&Operand],
    memory: memory::Memory<'_, '_>,
    frame: Option<&Frame>,
    limits: Limits,
) -> ResultOf<Projection> {
    if memory.exhausted() {
        return Err(Stop::Limit);
    }
    // SliceGraph includes the whole function. Bound its construction separately
    // from the number of instructions actually encoded and from the AIG nodes.
    let graph_work = limits.max_ops.saturating_mul(128)
        .saturating_add(limits.max_blocks.saturating_mul(64));
    if f.blocks.len() > graph_work || outputs.len() > limits.max_ops {
        // This cap is checked before allocating CFG and slice-graph storage.
        return Err(Stop::Limit);
    }
    let plan = cfg::Plan::new(f, at, limits.max_blocks)?;
    if !facts.reachable(at) || outputs.iter().any(|arg| facts.operand(at, arg).is_none()) {
        return Err(Stop::Unsupported);
    }
    let frame = frame.filter(|f| f.contract() == FrameContract::AbiPrivateLocals);
    let needed = dependencies(f, at, outputs, &plan, frame, graph_work)?;
    let mut enc = Encoder {
        aig: Aig::bounded(limits.max_gates),
        // Bound time and total allocated word bits even when folding/hash-consing
        // means the AIG grows slowly (e.g. const-wide multiply or repeated copies).
        work: Work(limits.max_gates.saturating_mul(8).saturating_add(limits.max_ops)),
        remaining_ops: Work(limits.max_ops),
        words: Vec::new(),
        values: BTreeMap::new(),
        regs: BTreeMap::new(),
        stack: frame.and_then(Stack::new),
        plain_ram: frame.is_some(),
        stack_words: BTreeSet::new(),
        memory,
        lost: Lit::FALSE,
    };
    for &param in &f.params {
        if needed.params.contains(&param.id) {
            let word = enc.fresh(param.width)?;
            enc.values.insert(param.id, word);
        }
    }
    // Only track registers whose value some instruction in the slice observes.
    for &block in &plan.order {
        let id = BlockId(block as u32);
        let body = &f.blocks[block];
        for (i, inst) in body.insts.iter().enumerate() {
            if let Op::ReadReg(reg, width) = inst.op
                && needed.sites.contains(&Site::Inst(id, i))
                && !enc.regs.contains_key(&reg)
            {
                let index = enc.regs.len();
                enc.regs.insert(reg, (index, width));
            }
        }
    }
    enc.lower(f, facts, at, outputs, &plan, &needed)
}

fn dependencies(
    f: &Function,
    at: BlockId,
    outputs: &[&Operand],
    plan: &cfg::Plan<'_>,
    frame: Option<&Frame>,
    graph_work: usize,
) -> ResultOf<Slice> {
    let policy = if frame.is_some() {
        MemoryPolicy::PlainRam { frame }
    } else {
        MemoryPolicy::Generic
    };
    let graph = SliceGraph::build_bounded(f, policy, graph_work).map_err(|_| Stop::Limit)?;
    let mut needed = Slice::default();
    let mut work = Work(graph_work);
    let mut extend = |needed: &mut Slice, seed| -> ResultOf<()> {
        let slice = graph.backward(seed).map_err(|_| Stop::Unsupported)?;
        work.charge(slice.sites.len() + slice.block_params.len() + slice.params.len() + 1)?;
        needed.sites.extend(slice.sites);
        needed.block_params.extend(slice.block_params);
        needed.params.extend(slice.params);
        Ok(())
    };
    let mut seen = BTreeSet::new();
    for &arg in outputs {
        if let Operand::Value(id) = arg && seen.insert(*id) {
            extend(&mut needed, Seed::Operand(arg))?;
        }
    }
    // Postdominance-based control dependencies need not include a branch whose
    // arms reconverge. Those branches still select incoming phi and register
    // values. Seed every predicate in the complete entry-to-site CFG as well.
    for &block in &plan.order {
        let block_id = BlockId(block as u32);
        if block_id != at
            && matches!(f.blocks[block].term, Term::BranchIf { .. })
            && !needed.sites.contains(&Site::Term(block_id))
        {
            extend(&mut needed, Seed::BranchCondition(block_id))?;
        }
    }
    Ok(needed)
}

type WordId = usize;

#[derive(Default)]
struct State {
    regs: Vec<WordId>,
    memory: memory::State,
}

struct Exit {
    guards: [Lit; 2],
    state: State,
}

type Live<'a> = (Lit, &'a Edge, &'a State);

struct Stack {
    reg: RegId,
    aligned_bits: usize,
    signed_bits: Option<usize>,
    entry: Option<WordId>,
}

impl Stack {
    fn new(frame: &Frame) -> Option<Self> {
        Some(Self {
            reg: frame.stack_pointer()?,
            aligned_bits: frame.stack_alignment()?.trailing_zeros() as usize,
            signed_bits: frame.stack_word_width().map(|w| usize::from(w.bits())),
            entry: None,
        })
    }

    fn fresh(&self, aig: &mut Aig, width: usize) -> Word {
        let bits = self.signed_bits.map_or(width, |bits| bits.min(width));
        let zeros = self.aligned_bits.min(bits);
        let mut word = Vec::with_capacity(width);
        word.resize(zeros, Lit::FALSE);
        word.extend((zeros..bits).map(|_| aig.input()));
        word.resize(width, word[bits - 1]);
        word
    }
}

struct Encoder<'a, 'i> {
    aig: Aig,
    work: Work,
    remaining_ops: Work,
    words: Vec<Word>,
    values: BTreeMap<ValueId, WordId>,
    regs: BTreeMap<RegId, (usize, Width)>,
    stack: Option<Stack>,
    plain_ram: bool,
    stack_words: BTreeSet<WordId>,
    memory: memory::Memory<'a, 'i>,
    lost: Lit,
}

impl Encoder<'_, '_> {
    fn save(&mut self, word: Word) -> WordId {
        let id = self.words.len();
        self.words.push(word);
        id
    }

    fn fresh(&mut self, width: Width) -> ResultOf<WordId> {
        self.work.charge(usize::from(width.bits()))?;
        let word = self.aig.fresh(width);
        self.check_gates()?;
        Ok(self.save(word))
    }

    fn check_gates(&self) -> ResultOf<()> {
        if self.aig.exhausted() || self.memory.exhausted() {
            Err(Stop::Limit)
        } else {
            Ok(())
        }
    }

    fn lower(
        mut self,
        f: &Function,
        facts: &ValueAnalysis,
        at: BlockId,
        outputs: &[&Operand],
        plan: &cfg::Plan<'_>,
        needed: &Slice,
    ) -> ResultOf<Projection> {
        let mut exits: Vec<Option<Exit>> = (0..f.blocks.len()).map(|_| None).collect();
        for &block in &plan.order {
            let id = BlockId(block as u32);
            let body = &f.blocks[block];
            let mut live = Vec::new();
            for pred in &plan.incoming[block] {
                if let Some(exit) = &exits[pred.from] {
                    let guard = exit.guards[pred.arm];
                    if guard != Lit::FALSE {
                        live.push((guard, pred.edge, &exit.state));
                    }
                }
            }
            let (mut reach, mut state) = if block == 0 {
                let mut state = State::default();
                self.clobber_regs(&mut state, true)?;
                (Lit::TRUE, state)
            } else if live.is_empty() || !facts.reachable(id) {
                (Lit::FALSE, State::default())
            } else {
                let reach = live.iter().fold(Lit::FALSE, |reach, (guard, _, _)| {
                    self.aig.or(reach, *guard)
                });
                for (p, param) in body.params.iter().enumerate() {
                    if needed.block_params.contains(&(id, param.id)) {
                        let word = self.phi(live.iter().map(|(guard, edge, _)| (*guard, &edge.args[p])))?;
                        self.values.insert(param.id, word);
                    }
                }
                let state = self.merge_state(&live)?;
                (reach, state)
            };

            if reach != Lit::FALSE {
                for (i, inst) in body.insts.iter().enumerate() {
                    let selected = needed.sites.contains(&Site::Inst(id, i));
                    self.inst(facts, (id, i), inst, selected, &mut reach, &mut state)?;
                    if reach == Lit::FALSE { break; }
                }
                // Facts describe the terminator, not the block before successful
                // execution. Conjoin them into this reach only, never globally.
                reach = self.facts(facts, id, reach)?;
            }
            if id == at {
                return self.finish(facts, at, outputs, reach);
            }
            if reach == Lit::FALSE {
                continue;
            }
            let guards = match &body.term {
                Term::Jump(_) => [reach, Lit::FALSE],
                Term::BranchIf { cond, yes, no } => {
                    if self.uses_stack(cond) {
                        self.lose(reach);
                    }
                    let cond = bits(&self.words, &self.values, &mut self.work, cond)?[0];
                    let then = if plan.included[yes.block.0 as usize] {
                        self.aig.and(reach, cond)
                    } else { Lit::FALSE };
                    let otherwise = if plan.included[no.block.0 as usize] {
                        self.aig.and(reach, !cond)
                    } else { Lit::FALSE };
                    [then, otherwise]
                }
                Term::Call { .. } => {
                    self.lose(reach);
                    self.clobber_regs(&mut state, false)?;
                    state.memory.clear();
                    [reach, Lit::FALSE]
                }
                Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {
                    return Err(Stop::Unsupported);
                }
            };
            self.check_gates()?;
            exits[block] = Some(Exit { guards, state });
        }
        Err(Stop::Unsupported)
    }

    fn phi<'a>(&mut self, mut incoming: impl Iterator<Item = (Lit, &'a Operand)>) -> ResultOf<WordId> {
        let (_, first) = incoming.next().ok_or(Stop::Unsupported)?;
        let mut word = self.operand(first)?;
        for (guard, arg) in incoming {
            let incoming = self.operand(arg)?;
            word = self.select(guard, incoming, word)?;
        }
        Ok(word)
    }

    fn operand(&mut self, arg: &Operand) -> ResultOf<WordId> {
        match arg {
            Operand::Value(id) => self.values.get(id).copied().ok_or(Stop::Unsupported),
            Operand::Imm(bits) => {
                self.work.charge(usize::from(bits.width().bits()))?;
                let word = Aig::constant(bits);
                Ok(self.save(word))
            }
        }
    }

    fn merge_state(&mut self, live: &[Live<'_>]) -> ResultOf<State> {
        let (_, _, first) = live[0];
        self.work.charge(live.len().saturating_mul(first.regs.len()))?;
        let mut regs = first.regs.clone();
        for &(guard, _, state) in &live[1..] {
            for (out, &incoming) in regs.iter_mut().zip(&state.regs) {
                *out = self.select(guard, incoming, *out)?;
            }
        }
        let memory = if live.len() == 1 {
            first.memory.clone()
        } else {
            let states: Vec<_> = live.iter().map(|(guard, _, state)| (*guard, &state.memory)).collect();
            self.memory.merge(&mut self.aig, &states).ok_or(Stop::Limit)?
        };
        self.check_gates()?;
        Ok(State { regs, memory })
    }

    fn clobber_regs(&mut self, state: &mut State, entry: bool) -> ResultOf<()> {
        state.regs.resize(self.regs.len(), 0);
        for (&reg, &(index, width)) in &self.regs {
            let bits = usize::from(width.bits());
            self.work.charge(bits)?;
            let id = self.words.len();
            let word = if entry && let Some(stack) = self.stack.as_mut().filter(|s| s.reg == reg) {
                stack.entry = Some(id);
                self.stack_words.insert(id);
                stack.fresh(&mut self.aig, bits)
            } else {
                self.aig.fresh(width)
            };
            self.check_gates()?;
            self.words.push(word);
            state.regs[index] = id;
        }
        Ok(())
    }

    fn select(&mut self, guard: Lit, yes: WordId, no: WordId) -> ResultOf<WordId> {
        if yes == no || guard == Lit::TRUE { return Ok(yes); }
        if guard == Lit::FALSE { return Ok(no); }
        let stack = self.stack_words.contains(&yes) || self.stack_words.contains(&no);
        let (yes, no) = (&self.words[yes], &self.words[no]);
        self.work.charge(yes.len())?;
        let word = yes.iter().zip(no).map(|(&y, &n)| self.aig.mux(guard, y, n)).collect();
        self.check_gates()?;
        Ok(self.save_derived(word, stack))
    }

    fn save_derived(&mut self, word: Word, stack: bool) -> WordId {
        // Alignment can fold an SP-derived rotate count (or a real branch
        // condition) to a constant; it no longer depends on the chosen SP.
        let stack = stack && word.iter().any(|bit| bit.as_const().is_none());
        let id = self.save(word);
        if stack {
            self.stack_words.insert(id);
        }
        id
    }

    fn uses_stack(&self, arg: &Operand) -> bool {
        match arg {
            Operand::Imm(_) => false,
            Operand::Value(id) => self.values.get(id).is_some_and(|id| self.stack_words.contains(id)),
        }
    }

    fn guard_stack(&mut self, offset: i64, arg: &Operand, reach: &mut Lit) -> ResultOf<()> {
        let Some(stack) = &self.stack else {
            self.lose(*reach);
            return Ok(());
        };
        let Some(entry) = stack.entry else {
            self.lose(*reach);
            return Ok(());
        };
        let addr = match bits(&self.words, &self.values, &mut self.work, arg) {
            Ok(addr) => addr,
            Err(Stop::Unsupported) => {
                self.lose(*reach);
                return Ok(());
            }
            Err(error) => return Err(error),
        };
        let sp = &self.words[entry];
        if sp.len() != addr.len() || sp.len() > 64 {
            self.lose(*reach);
            return Ok(());
        }
        self.work.charge(sp.len())?;
        // A private frame lies below entry SP without crossing the end of the
        // address space or the hole between sign-extended canonical halves.
        // Check the actual IR address as well: mixed-width arithmetic must not
        // replace an affine access by one across that hole.
        let room = stack.signed_bits.map_or(sp.len(), |bits| (bits - 1).min(sp.len()));
        let no_wrap = constraints::unsigned_at_least(&mut self.aig, &sp[..room], offset.unsigned_abs());
        let matches = constraints::offset_eq(&mut self.aig, sp, &addr, offset);
        let valid = self.aig.and(no_wrap, matches);
        *reach = self.aig.and(*reach, valid);
        self.check_gates()
    }

    fn lose(&mut self, reach: Lit) {
        self.lost = self.aig.or(self.lost, reach);
    }

    fn inst(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        inst: &Inst,
        selected: bool,
        reach: &mut Lit,
        state: &mut State,
    ) -> ResultOf<()> {
        if selected { self.remaining_ops.charge(1)?; }
        match &inst.op {
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
            | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
            | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect => {
                if selected { self.pure(inst)?; }
            }
            Op::ReadReg(reg, _) => {
                if selected {
                    let index = self.regs[reg].0;
                    self.values.insert(inst.results[0].id, state.regs[index]);
                }
            }
            Op::WriteReg(reg, _) => {
                if selected && let Some(&(index, _)) = self.regs.get(reg) {
                    state.regs[index] = self.operand(&inst.args[0])?;
                }
            }
            Op::ReadInput(..) => {
                if selected { self.opaque_results(inst)?; }
            }
            Op::ReadMem(access) => {
                if selected {
                    self.load(facts, site, inst, *access, state, reach)?;
                } else if self.plain_ram {
                    // Its omitted address may fault under the RAM contract.
                    self.lose(*reach);
                }
            }
            Op::WriteMem(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                if matches!(inst.op, Op::WriteMem(_)) {
                    let offset = self.memory.stack_offset(site);
                    if self.uses_stack(&inst.args[1])
                        || (offset.is_none() && self.uses_stack(&inst.args[0]))
                    {
                        self.lose(*reach);
                    }
                    if let Some(offset) = offset {
                        self.guard_stack(offset, &inst.args[0], reach)?;
                    }
                }
                let mut exhausted = false;
                let effect = self.memory.effect(&mut self.aig, &mut state.memory, site, inst, |_, arg| {
                    let word = match bits(&self.words, &self.values, &mut self.work, arg) {
                        Ok(word) => word,
                        Err(Stop::Limit) => {
                            exhausted = true;
                            return None;
                        }
                        Err(Stop::Unsupported | Stop::Invalid(_)) => return None,
                    };
                    if matches!(word, Cow::Borrowed(_)) && self.work.charge(word.len()).is_err() {
                        exhausted = true;
                        return None;
                    }
                    Some(word.into_owned())
                });
                if exhausted {
                    return Err(Stop::Limit);
                }
                if let Some(valid) = effect {
                    *reach = self.aig.and(*reach, valid);
                } else {
                    self.lose(*reach);
                }
                if !matches!(inst.op, Op::WriteMem(_)) {
                    self.clobber_regs(state, false)?;
                    if selected { self.opaque_results(inst)?; }
                }
            }
            // FP results have no bit-blaster; even an unused FP op may trap.
            Op::Fp(_) => {
                self.lose(*reach);
                if selected { self.opaque_results(inst)?; }
            }
        }
        self.check_gates()
    }

    fn pure(&mut self, inst: &Inst) -> ResultOf<()> {
        let stack = inst.args.iter().any(|arg| self.uses_stack(arg));
        let mut args = [const { Cow::Borrowed(&[] as &[Lit]) }; 3];
        for (dst, arg) in args.iter_mut().zip(&inst.args) {
            *dst = bits(&self.words, &self.values, &mut self.work, arg)?;
        }
        let refs = args.each_ref().map(Cow::as_ref);
        let args = &refs[..inst.args.len()];
        let count = args.first().map_or(0, |arg| arg.len());
        let work = match inst.op {
            Op::Binary(op) => binary_work(op, count, count),
            Op::LaneMap { lane, op } => binary_work(op, count, usize::from(lane.bits())),
            Op::ByteSelect => count.saturating_mul((count / 8).min(256)),
            Op::Const(_) | Op::Unary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
            | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => 0,
            Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_)
            | Op::ReadInput(..) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => return Err(Stop::Unsupported),
        };
        self.work.charge(work)?;
        for result in &inst.results { self.work.charge(usize::from(result.width.bits()))?; }
        let words = blast(&mut self.aig, &inst.op, args).map_err(Stop::Invalid)?;
        self.check_gates()?;
        for (binding, word) in inst.results.iter().zip(words) {
            let word = self.save_derived(word, stack);
            self.values.insert(binding.id, word);
        }
        Ok(())
    }

    fn opaque_results(&mut self, inst: &Inst) -> ResultOf<()> {
        for binding in &inst.results {
            let word = self.fresh(binding.width)?;
            self.values.insert(binding.id, word);
        }
        Ok(())
    }

    fn load(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        inst: &Inst,
        access: Access,
        state: &State,
        reach: &mut Lit,
    ) -> ResultOf<()> {
        let addr = &inst.args[0];
        if let Some(offset) = self.memory.stack_offset(site) {
            self.guard_stack(offset, addr, reach)?;
        } else if self.uses_stack(addr) {
            self.lose(*reach);
        }
        let addr_fact = facts.operand(site.0, addr);
        let addr = bits(&self.words, &self.values, &mut self.work, addr)?;
        let result = &inst.results[0];
        self.work.charge(usize::from(result.width.bits()))?;
        let load = self.memory.load(&mut self.aig, &state.memory, site, access, &addr, addr_fact);
        self.check_gates()?;
        let word = match load {
            Some(load) if load.complete => {
                *reach = self.aig.and(*reach, load.covered);
                self.save(load.word)
            }
            Some(load) => {
                // A missing ROM cell may be impossible under the actual path
                // guard. Otherwise its value is unknown, not a candidate target.
                let missing = self.aig.and(*reach, !load.covered);
                self.lose(missing);
                let known = self.save(load.word);
                let unknown = self.fresh(result.width)?;
                self.select(load.covered, known, unknown)?
            }
            None => {
                self.lose(*reach);
                self.fresh(result.width)?
            }
        };
        self.values.insert(result.id, word);
        Ok(())
    }

    fn facts(&mut self, facts: &ValueAnalysis, block: BlockId, mut reach: Lit) -> ResultOf<Lit> {
        self.work.charge(self.values.len())?;
        for (&id, &index) in &self.values {
            if reach == Lit::FALSE { return Ok(reach); }
            if let Some(fact) = facts.operand(block, &Operand::Value(id))
                && fact != AbsVal::top(fact.width())
            {
                let word = &self.words[index];
                self.work.charge(word.len())?;
                let fact = constraints::scalar(&mut self.aig, word, fact);
                reach = self.aig.and(reach, fact);
            }
        }
        for (lhs, rhs, rel) in facts.relations(block) {
            if reach == Lit::FALSE { return Ok(reach); }
            self.work.charge(1)?;
            if let (Some(&lhs), Some(&rhs)) = (self.values.get(&lhs), self.values.get(&rhs)) {
                let (lhs, rhs) = (&self.words[lhs], &self.words[rhs]);
                self.work.charge(lhs.len())?;
                let fact = constraints::relation(&mut self.aig, lhs, rhs, rel);
                reach = self.aig.and(reach, fact);
            }
        }
        self.check_gates()?;
        Ok(reach)
    }

    fn finish(
        mut self,
        facts: &ValueAnalysis,
        at: BlockId,
        outputs: &[&Operand],
        guard: Lit,
    ) -> ResultOf<Projection> {
        // Frame metadata doesn't encode the caller's concrete ABI-valid stack
        // pointer domain. Independence from that pointer permits an ABI-valid
        // realization of the modeled private storage, not a witness for an
        // arbitrary observable or tested stack address.
        if outputs.iter().any(|arg| self.uses_stack(arg)) {
            self.lose(guard);
        }
        let outputs = outputs.iter().map(|arg| {
            if guard == Lit::FALSE {
                // No value is observed; preserve the output arity and widths.
                let width = facts.operand(at, arg).ok_or(Stop::Unsupported)?.width();
                let width = usize::from(width.bits());
                self.work.charge(width)?;
                Ok(vec![Lit::FALSE; width])
            } else {
                let word = bits(&self.words, &self.values, &mut self.work, arg)?;
                if matches!(word, Cow::Borrowed(_)) { self.work.charge(word.len())?; }
                Ok(word.into_owned())
            }
        }).collect::<ResultOf<Vec<_>>>()?;
        let imprecise = self.aig.and(guard, self.lost);
        self.check_gates()?;
        Ok(Projection { aig: self.aig, guard, outputs, exact: imprecise == Lit::FALSE, imprecise })
    }
}

fn bits<'a>(
    words: &'a [Word],
    values: &BTreeMap<ValueId, WordId>,
    work: &mut Work,
    arg: &Operand,
) -> ResultOf<Cow<'a, [Lit]>> {
    Ok(match arg {
        Operand::Value(id) => Cow::Borrowed(&words[*values.get(id).ok_or(Stop::Unsupported)?]),
        Operand::Imm(bits) => {
            work.charge(usize::from(bits.width().bits()))?;
            Cow::Owned(Aig::constant(bits))
        }
    })
}

fn binary_work(op: Binary, width: usize, lane: usize) -> usize {
    match op {
        Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem => {
            width.saturating_mul(lane)
        }
        Binary::Shl | Binary::LShr | Binary::AShr | Binary::Rol | Binary::Ror => {
            width.saturating_mul(1 + lane.checked_ilog2().unwrap_or(0) as usize)
        }
        Binary::Add | Binary::Sub | Binary::And | Binary::Or | Binary::Xor | Binary::Eq
        | Binary::Ne | Binary::ULt | Binary::ULe | Binary::SLt | Binary::SLe => width,
    }
}
