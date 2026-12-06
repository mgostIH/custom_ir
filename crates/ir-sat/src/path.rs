//! Bounded projection at a block terminator, on normal executions from entry, as
//! `sat-smt` terms. Immutable-image loads are ROM-table reads (no row expansion).

use std::collections::{BTreeMap, BTreeSet, HashMap};

use ir_analysis::{
    frame::{Frame, FrameContract},
    slice::{MemoryPolicy, Seed, Slice, SliceGraph},
    value::{AbsVal, ValueAnalysis},
};
use ir_core::{
    ast::{Access, Binary, Block, BlockId, Edge, Endian, FpInst, Function, Inst, Op, Operand, RegId, Term, TrapReason, ValueId, Width},
    provenance::Site,
};
use ir_passes::ReadOnlyImage;
use sat_smt::{Config, Solver, Term as Expr, Terms};

use crate::word;
use crate::check::Scope;
use query::QueryBudget;

mod cfg;
mod constraints;
mod memory;
pub(crate) mod query;
#[cfg(test)]
mod tests;

/// Resource caps for a projected slice and the SAT queries made against it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_blocks: usize,
    pub max_ops: usize,
    /// Bit-blasted gates for the whole query family.
    pub max_gates: usize,
    pub max_calls: usize,
    /// Deterministic SAT work for the whole query family (CDCL ticks, plus four per gate).
    pub max_ticks: u64,
    /// Immutable image bytes a projection may expose to its ROM-table loads.
    pub max_table_cells: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_blocks: 64,
            max_ops: 512,
            max_gates: 100_000,
            max_calls: 512,
            max_ticks: 200_000_000,
            max_table_cells: 1 << 16,
        }
    }
}

pub(crate) struct Projection {
    /// The projection's terms; queries solve over it.
    pub solver: Solver,
    pub query_budget: QueryBudget,
    pub guard: Expr,
    pub outputs: Vec<Expr>,
    /// If true, every output tuple under `guard` has a successful execution
    /// under the supplied contract (including immutable ranges and any private
    /// frame). This does not certify unobserved values in a satisfying assignment.
    /// This is existential over conforming hosts, not a claim about a fixed
    /// callback, trace, or RAM layout. Entry parameters, initialized registers,
    /// and successful ordered ReadInput replies are free. An unused generic
    /// read may complete with any reply consistent with the immutable image.
    /// Discovery mode can abstract a successful unknown read as an independent
    /// reply, so its outputs need not be witnesses for concrete executions.
    /// If false, `guard` still overapproximates concrete reachability, but SAT
    /// alone is not evidence that an output tuple is reachable.
    pub exact: bool,
    /// The part of `guard` that may depend on an unmodeled operation, address, or byte.
    /// UNSAT here is sufficient to recover exactness for the whole projection.
    pub imprecise: Expr,
    /// Entry values of the registers the slice reads, in register order.
    pub entry: Vec<(RegId, Expr)>,
    /// The selected `ReadInput` replies: instruction site, source and reply.
    pub inputs: Vec<((BlockId, usize), u32, Expr)>,
    /// Symbolic entry bytes for read-only ordinary RAM in dependence queries.
    pub entry_memory: BTreeMap<u64, Expr>,
    /// `imprecise` splits into `capped`, where a ROM-table read of mapped bytes stayed
    /// unmodeled only because its table needed more than `max_table_cells` bytes, and
    /// `uncapped`, where something else is unmodeled (they may overlap).
    pub capped: Expr,
    pub uncapped: Expr,
}

/// A resource cap of a projection ([`Limits`]) or of the queries made against it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Budget {
    /// `max_blocks`: the blocks on entry-to-site paths.
    Blocks,
    /// `max_ops`: instructions in the slice, slice-graph work, or the frame's sites.
    Ops,
    /// `max_gates`: term work while encoding, or bit-blasted gates while solving.
    Gates,
    /// `max_table_cells`: immutable bytes exposed to ROM-table loads.
    TableBytes,
    /// `max_calls`: solver calls of the query family.
    Calls,
    /// `max_ticks`: deterministic SAT work of the query family.
    Ticks,
    /// The solver's refinement rounds.
    Refinements,
    /// The solver's term store (`sat_smt::Config::term_limit`).
    Terms,
}

impl std::fmt::Display for Budget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Blocks => "block limit",
            Self::Ops => "op limit",
            Self::Gates => "gate limit",
            Self::TableBytes => "table byte limit",
            Self::Calls => "call limit",
            Self::Ticks => "tick limit",
            Self::Refinements => "refinement limit",
            Self::Terms => "term limit",
        })
    }
}

/// Why a projection or a query over it has no answer. Never a proof or a refutation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Unknown {
    /// A resource cap ran out.
    Budget(Budget),
    /// The slice needs semantics the projection does not model.
    Unsupported,
    /// Only executions through an unmodeled operation, address or byte satisfy it.
    Imprecise,
    /// `sat-smt` cannot decide the query (the message says why).
    Incomplete(String),
    /// A model did not survive concrete replay of the checked observation.
    Replay(String),
}

impl std::fmt::Display for Unknown {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Budget(budget) => budget.fmt(f),
            Self::Unsupported => f.write_str("unsupported semantics in the slice"),
            Self::Imprecise => f.write_str("imprecise path: only an inexact part of the projection satisfies the query"),
            Self::Incomplete(why) => write!(f, "solver incomplete: {why}"),
            Self::Replay(why) => write!(f, "witness replay: {why}"),
        }
    }
}

pub(crate) enum Encode {
    Projected(Box<Projection>),
    Unsupported,
    Limit(Budget),
}

impl Encode {
    /// Why no projection was built, if none was.
    pub(crate) fn unknown(&self) -> Option<Unknown> {
        match self {
            Self::Projected(_) => None,
            Self::Unsupported => Some(Unknown::Unsupported),
            Self::Limit(budget) => Some(Unknown::Budget(*budget)),
        }
    }
}

enum Stop {
    Unsupported,
    Limit(Budget),
    Solver(String),
}

type ResultOf<T> = Result<T, Stop>;

pub(crate) struct EncodeOptions {
    limits: Limits,
    discovery: bool,
    coupled_ram: bool,
}

impl EncodeOptions {
    pub(crate) fn discovery(limits: Limits) -> Self {
        Self { limits, discovery: true, coupled_ram: false }
    }
}

impl From<Limits> for EncodeOptions {
    fn from(limits: Limits) -> Self {
        Self { limits, discovery: false, coupled_ram: false }
    }
}

struct Target<'a> {
    block: BlockId,
    before: Option<usize>,
    outputs: &'a [&'a Operand],
}

impl Target<'_> {
    fn prefix<'a>(&self, block: BlockId, body: &'a Block) -> &'a [Inst] {
        let count = self.before.filter(|_| block == self.block).unwrap_or(body.insts.len());
        &body.insts[..count]
    }
}

/// Use the same path encoder at a concrete instruction (before its effect), or
/// resume it for the second half of a dependence query in the same SMT solver.
pub(crate) fn encode_site(
    scope: &Scope<'_, '_>,
    site: Site,
    outputs: &[&Operand],
    coupled_ram: bool,
    resume: Option<(Solver, QueryBudget)>,
) -> Result<Encode, String> {
    let (block, before) = match site {
        Site::Inst(block, index) => (block, Some(index)),
        Site::Term(block) => (block, None),
    };
    if scope.function.blocks.get(block.0 as usize).is_none_or(|body| before.is_some_and(|i| i >= body.insts.len())) {
        return Err(format!("invalid projection site {site:?}"));
    }
    let options = EncodeOptions { coupled_ram, ..scope.limits.into() };
    encode_target(scope, Target { block, before, outputs }, options, resume)
}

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
    options: impl Into<EncodeOptions>,
) -> Result<Encode, String> {
    let options = options.into();
    let scope = Scope { function: f, facts, readonly, frame, ordinary_ram: false, limits: options.limits };
    encode_target(&scope, Target { block: at, before: None, outputs }, options, None)
}

fn encode_target(
    scope: &Scope<'_, '_>,
    target: Target<'_>,
    options: EncodeOptions,
    resume: Option<(Solver, QueryBudget)>,
) -> Result<Encode, String> {
    match build(scope, &target, options, resume) {
        Ok(projection) => Ok(Encode::Projected(Box::new(projection))),
        Err(Stop::Unsupported) => Ok(Encode::Unsupported),
        Err(Stop::Limit(budget)) => Ok(Encode::Limit(budget)),
        Err(Stop::Solver(message)) => Err(message),
    }
}

/// Remaining work, and the budget it comes from.
struct Work(usize, Budget);

impl Work {
    fn charge(&mut self, n: usize) -> ResultOf<()> {
        self.0 = self.0.checked_sub(n).ok_or(Stop::Limit(self.1))?;
        Ok(())
    }
}

fn build(
    scope: &Scope<'_, '_>,
    target: &Target<'_>,
    options: EncodeOptions,
    resume: Option<(Solver, QueryBudget)>,
) -> ResultOf<Projection> {
    let &Scope { function: f, facts, readonly, frame, ordinary_ram, .. } = scope;
    let EncodeOptions { limits, discovery, coupled_ram } = options;
    let mut memory = memory::Memory::new(readonly, frame, limits);
    let at = target.block;
    if let Some(budget) = memory.exhausted() {
        return Err(Stop::Limit(budget));
    }
    // SliceGraph includes the whole function. Bound its construction separately
    // from the number of instructions actually encoded and from the terms.
    let graph_work = limits.max_ops.saturating_mul(128)
        .saturating_add(limits.max_blocks.saturating_mul(64));
    if f.blocks.len() > graph_work || target.outputs.len() > limits.max_ops {
        // This cap is checked before allocating CFG and slice-graph storage.
        return Err(Stop::Limit(Budget::Ops));
    }
    // A literal rounding mode above 3 traps before the block's terminator: such a
    // block is never left, so nothing past it needs its operands.
    let traps: Vec<bool> = f.blocks.iter().enumerate().map(|(index, body)| {
        target.prefix(BlockId(index as u32), body).iter().any(traps_by_literal_mode)
    }).collect();
    let plan = cfg::Plan::new(f, at, limits.max_blocks, &traps)?;
    if target.before.is_none() && (!facts.reachable(at) || target.outputs.iter().any(|arg| facts.operand(at, arg).is_none())) {
        return Err(Stop::Unsupported);
    }
    let frame = frame.filter(|f| f.contract() == FrameContract::AbiPrivateLocals);
    let needed = if plan.vacuous {
        Slice::default()
    } else {
        dependencies(f, target, &plan, frame.map(|frame| (frame, &memory)), graph_work)?
    };
    let (mut s, query_budget) = resume.unwrap_or_else(|| {
        let config = Config { gate_limit: u64::try_from(limits.max_gates).unwrap_or(u64::MAX), ..Config::default() };
        (Solver::with_config(config), QueryBudget::new(limits.max_calls, limits.max_ticks))
    });
    // A resumed encoding (the second run of a dependence query) shares the first
    // one's ROM table budget: the solver keeps both runs' tables.
    if let Some(left) = query_budget.table_bytes_left() {
        memory.limit_table_bytes(left);
    }
    // Sharing fixed-address entry bytes assumes ordinary RAM, which the scope or its
    // private frame contract must assert (a generic bus may answer each read
    // differently), and is valid only where no operation may overwrite them (an
    // input callback may write RAM). Other reads keep the existing model.
    let readonly_ram = coupled_ram && (ordinary_ram || frame.is_some()) && plan.order.iter().all(|&block| {
        let id = BlockId(block as u32);
        let body = &f.blocks[block];
        (id == at || !matches!(body.term, Term::Call { .. }))
            && target.prefix(id, body).iter().all(|inst| !matches!(inst.op,
                Op::WriteMem(_) | Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Trap(_) | Op::Barrier(_)))
    });
    let lost = s.ff();
    let mut enc = Encoder {
        s,
        query_budget,
        discovery,
        // Bound time and total word bits even when folding/hash-consing means the
        // term graph grows slowly (e.g. const-wide multiply or repeated copies).
        work: Work(limits.max_gates.saturating_mul(8).saturating_add(limits.max_ops), Budget::Gates),
        remaining_ops: Work(limits.max_ops, Budget::Ops),
        values: BTreeMap::new(),
        regs: BTreeMap::new(),
        stack: frame.and_then(Stack::new),
        plain_ram: frame.is_some(),
        derived: HashMap::new(),
        memory,
        lost,
        capped: lost,
        uncapped: lost,
        fresh: 0,
        entry: Vec::new(),
        inputs: Vec::new(),
        readonly_ram: readonly_ram.then_some(readonly),
        entry_memory: BTreeMap::new(),
        prefix_of: target.before.map(|_| at),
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
        for (i, inst) in target.prefix(id, body).iter().enumerate() {
            if let Op::ReadReg(reg, width) = inst.op
                && needed.sites.contains(&Site::Inst(id, i))
                && !enc.regs.contains_key(&reg)
            {
                let index = enc.regs.len();
                enc.regs.insert(reg, (index, width));
            }
        }
    }
    if plan.vacuous {
        let never = enc.s.ff();
        return enc.finish(f, facts, target, never);
    }
    enc.lower(f, facts, target, &plan, &needed)
}

fn dependencies(
    f: &Function,
    target: &Target<'_>,
    plan: &cfg::Plan<'_>,
    frame: Option<(&Frame, &memory::Memory<'_, '_>)>,
    graph_work: usize,
) -> ResultOf<Slice> {
    let at = target.block;
    let policy = match frame {
        Some((frame, _)) => MemoryPolicy::PlainRam { frame: Some(frame) },
        None => MemoryPolicy::Generic,
    };
    // Slices follow only edges that can be taken. No execution reaching the site enters
    // a block that traps or is reached only past one, so in the sliced view such a
    // block is an empty trap exit: nothing flows out of it (phi inputs, state, control),
    // and its body costs no graph work.
    let view;
    let sliced = if plan.completes.contains(&false) {
        let blocks = f.blocks.iter().zip(&plan.completes).map(|(body, &completes)| {
            if completes {
                body.clone()
            } else {
                Block { params: body.params.clone(), insts: Vec::new(), term: Term::TrapExit(TrapReason::FpRoundingMode) }
            }
        });
        view = Function { name: f.name.clone(), params: f.params.clone(), returns: f.returns.clone(), blocks: blocks.collect() };
        &view
    } else {
        f
    };
    let graph = SliceGraph::build_bounded(sliced, policy, graph_work).map_err(|_| Stop::Limit(Budget::Ops))?;
    let mut needed = Slice::default();
    let mut work = Work(graph_work, Budget::Ops);
    let mut extend = |needed: &mut Slice, seed| -> ResultOf<()> {
        let slice = graph.backward(seed).map_err(|_| Stop::Unsupported)?;
        work.charge(slice.sites.len() + slice.block_params.len() + slice.params.len() + 1)?;
        needed.sites.extend(slice.sites);
        needed.block_params.extend(slice.block_params);
        needed.params.extend(slice.params);
        Ok(())
    };
    let mut seen = BTreeSet::new();
    for &arg in target.outputs {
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
    // An FP operation may trap, which ends the path: what decides that is needed even
    // when no output reads its results (the rounding mode, and the data operands when
    // they can trap; see `word::fp_data_traps`).
    for &block in &plan.order {
        for inst in target.prefix(BlockId(block as u32), &f.blocks[block]) {
            let Op::Fp(fp) = inst.op else { continue };
            let first = if word::fp_data_traps(fp) { 0 } else { inst.args.len().saturating_sub(1) };
            let deciding = &inst.args[first..];
            for arg in deciding {
                if let Operand::Value(id) = arg && seen.insert(*id) {
                    extend(&mut needed, Seed::Operand(arg))?;
                }
            }
        }
    }
    // A store to the private frame narrows the path by its address and replaces a
    // frame cell: its address is needed even when no output reads the stored value.
    if let Some((_, memory)) = frame {
        for &block in &plan.order {
            let block_id = BlockId(block as u32);
            for (i, inst) in target.prefix(block_id, &f.blocks[block]).iter().enumerate() {
                if let (Op::WriteMem(_), Some(address @ Operand::Value(id))) = (&inst.op, inst.args.first())
                    && memory.stack_offset((block_id, i)).is_some()
                    && seen.insert(*id)
                {
                    extend(&mut needed, Seed::Operand(address))?;
                }
            }
        }
    }
    Ok(needed)
}

#[derive(Default)]
struct State {
    regs: Vec<Expr>,
    memory: memory::State,
}

struct Exit {
    guards: [Expr; 2],
    state: State,
}

type Live<'a> = (Expr, &'a Edge, &'a State);

struct Stack {
    reg: RegId,
    aligned_bits: u32,
    signed_bits: Option<u32>,
    /// The entry stack pointer and its free part, once created.
    entry: Option<(Expr, Expr)>,
}

impl Stack {
    fn new(frame: &Frame) -> Option<Self> {
        Some(Self {
            reg: frame.stack_pointer()?,
            aligned_bits: frame.stack_alignment()?.trailing_zeros(),
            signed_bits: frame.stack_word_width().map(|w| u32::from(w.bits())),
            entry: None,
        })
    }

    /// An ABI-aligned, sign-extended entry stack pointer of `width` bits, and its free part.
    fn fresh(&self, s: &mut Terms, width: u32) -> (Expr, Option<Expr>) {
        let bits = self.signed_bits.map_or(width, |bits| bits.min(width));
        let zeros = self.aligned_bits.min(bits);
        if zeros == bits {
            return (s.bv_zero(width), None);
        }
        let free = s.declare_bv("entry_sp", bits - zeros);
        let low = s.bv_zero(zeros.max(1));
        let word = if zeros == 0 { free } else { s.concat(free, low) };
        (s.sext(word, width - bits), Some(free))
    }
}

fn is_false(s: &Terms, t: Expr) -> bool {
    s.bool_value(t) == Some(false)
}

/// An FP instruction whose rounding-mode operand is a literal above 3: it traps
/// (`TrapReason::FpRoundingMode`) before reading anything else.
fn traps_by_literal_mode(inst: &Inst) -> bool {
    matches!(inst.op, Op::Fp(_)) && matches!(inst.args.last(), Some(Operand::Imm(mode)) if mode.low_u64() >= 4)
}

/// A final notification immediately followed by the same trap exit can complete
/// under an accepting host. No instruction or terminator operand observes any
/// changes the host may make while accepting it.
pub(crate) fn terminal_trap(body: &Block, index: usize) -> bool {
    index + 1 == body.insts.len()
        && matches!((&body.insts[index].op, &body.term),
            (Op::Trap(event), Term::TrapExit(exit)) if event == exit)
}

struct Encoder<'a, 'i> {
    s: Solver,
    query_budget: QueryBudget,
    discovery: bool,
    work: Work,
    remaining_ops: Work,
    values: BTreeMap<ValueId, Expr>,
    regs: BTreeMap<RegId, (usize, Width)>,
    stack: Option<Stack>,
    plain_ram: bool,
    /// Whether a term depends on the free part of the entry stack pointer.
    derived: HashMap<Expr, bool>,
    memory: memory::Memory<'a, 'i>,
    lost: Expr,
    /// The reads of mapped bytes only the table byte budget left unmodeled, and every
    /// other loss; together they are `lost`.
    capped: Expr,
    uncapped: Expr,
    fresh: usize,
    entry: Vec<(RegId, Expr)>,
    inputs: Vec<((BlockId, usize), u32, Expr)>,
    readonly_ram: Option<&'a ReadOnlyImage<'i>>,
    entry_memory: BTreeMap<u64, Expr>,
    prefix_of: Option<BlockId>,
}

impl Encoder<'_, '_> {
    fn fresh(&mut self, width: Width) -> ResultOf<Expr> {
        self.work.charge(usize::from(width.bits()))?;
        self.fresh += 1;
        Ok(self.s.declare_bv(&format!("v{}", self.fresh), u32::from(width.bits())))
    }

    fn check(&self) -> ResultOf<()> {
        self.memory.exhausted().map_or(Ok(()), |budget| Err(Stop::Limit(budget)))
    }

    fn lower(
        mut self,
        f: &Function,
        facts: &ValueAnalysis,
        target: &Target<'_>,
        plan: &cfg::Plan<'_>,
        needed: &Slice,
    ) -> ResultOf<Projection> {
        let at = target.block;
        let mut exits: Vec<Option<Exit>> = (0..f.blocks.len()).map(|_| None).collect();
        for &block in &plan.order {
            let id = BlockId(block as u32);
            let body = &f.blocks[block];
            let mut live = Vec::new();
            for pred in &plan.incoming[block] {
                if let Some(exit) = &exits[pred.from] {
                    let guard = exit.guards[pred.arm];
                    if !is_false(&self.s, guard) {
                        live.push((guard, pred.edge, &exit.state));
                    }
                }
            }
            let (mut reach, mut state) = if block == 0 {
                let mut state = State::default();
                self.clobber_regs(&mut state, true)?;
                self.entry = self.regs.iter().map(|(&reg, &(index, _))| (reg, state.regs[index])).collect();
                (self.s.tt(), state)
            } else if live.is_empty() || ((id != at || target.before.is_none()) && !facts.reachable(id)) {
                (self.s.ff(), State::default())
            } else {
                let guards: Vec<Expr> = live.iter().map(|(guard, _, _)| *guard).collect();
                let reach = self.s.or(&guards);
                for (p, param) in body.params.iter().enumerate() {
                    if needed.block_params.contains(&(id, param.id)) {
                        let word = self.phi(live.iter().map(|(guard, edge, _)| (*guard, &edge.args[p])))?;
                        self.values.insert(param.id, word);
                    }
                }
                let state = self.merge_state(&live)?;
                (reach, state)
            };

            if !is_false(&self.s, reach) {
                for (i, inst) in target.prefix(id, body).iter().enumerate() {
                    if id == at && target.before.is_none() && terminal_trap(body, i) {
                        continue;
                    }
                    let selected = needed.sites.contains(&Site::Inst(id, i));
                    self.inst(facts, (id, i), inst, selected, &mut reach, &mut state)?;
                    if is_false(&self.s, reach) { break; }
                }
                // Facts describe the terminator, not an instruction before it.
                if id != at || target.before.is_none() {
                    reach = self.facts(facts, id, reach)?;
                }
            }
            if id == at {
                return self.finish(f, facts, target, reach);
            }
            if is_false(&self.s, reach) {
                continue;
            }
            let none = self.s.ff();
            let guards = match &body.term {
                Term::Jump(_) => [reach, none],
                Term::BranchIf { cond, yes, no } => {
                    if self.uses_stack(cond) {
                        self.lose(reach);
                    }
                    let cond = self.operand(cond)?;
                    let cond = word::is_set(&mut self.s, cond);
                    let then = if plan.included[yes.block.0 as usize] {
                        self.s.and2(reach, cond)
                    } else { none };
                    let otherwise = if plan.included[no.block.0 as usize] {
                        let not = self.s.not(cond);
                        self.s.and2(reach, not)
                    } else { none };
                    [then, otherwise]
                }
                Term::Call { .. } => {
                    self.lose(reach);
                    self.clobber_regs(&mut state, false)?;
                    state.memory.clear();
                    [reach, none]
                }
                Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {
                    return Err(Stop::Unsupported);
                }
            };
            self.check()?;
            exits[block] = Some(Exit { guards, state });
        }
        Err(Stop::Unsupported)
    }

    fn phi<'a>(&mut self, mut incoming: impl Iterator<Item = (Expr, &'a Operand)>) -> ResultOf<Expr> {
        let (_, first) = incoming.next().ok_or(Stop::Unsupported)?;
        let mut word = self.operand(first)?;
        for (guard, arg) in incoming {
            let incoming = self.operand(arg)?;
            word = self.select(guard, incoming, word)?;
        }
        Ok(word)
    }

    fn operand(&mut self, arg: &Operand) -> ResultOf<Expr> {
        match arg {
            Operand::Value(id) => self.values.get(id).copied().ok_or(Stop::Unsupported),
            Operand::Imm(bits) => {
                self.work.charge(usize::from(bits.width().bits()))?;
                Ok(word::constant(&mut self.s, bits))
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
            self.memory.merge(&mut self.s, &states)
        };
        self.check()?;
        Ok(State { regs, memory })
    }

    fn clobber_regs(&mut self, state: &mut State, entry: bool) -> ResultOf<()> {
        let mut regs: Vec<(usize, RegId, Width)> = self.regs.iter().map(|(&reg, &(index, width))| (index, reg, width)).collect();
        regs.sort_unstable_by_key(|&(index, _, _)| index);
        let mut words = Vec::with_capacity(regs.len());
        for (_, reg, width) in regs {
            words.push(if entry && let Some(stack) = self.stack.as_ref().filter(|s| s.reg == reg) {
                self.work.charge(usize::from(width.bits()))?;
                let (word, free) = stack.fresh(&mut self.s, u32::from(width.bits()));
                if let (Some(stack), Some(free)) = (self.stack.as_mut(), free) {
                    stack.entry = Some((word, free));
                }
                word
            } else {
                self.fresh(width)?
            });
        }
        // Indices are dense: 0..regs.len() in insertion order.
        state.regs = words;
        Ok(())
    }

    fn select(&mut self, guard: Expr, yes: Expr, no: Expr) -> ResultOf<Expr> {
        self.work.charge(self.s.width(yes) as usize)?;
        Ok(self.s.ite(guard, yes, no))
    }

    /// Whether `t` depends on the chosen entry stack pointer. Alignment can fold an
    /// SP-derived rotate count (or a real branch condition) to a constant.
    fn stack_derived(&mut self, t: Expr) -> bool {
        let Some((_, sp)) = self.stack.as_ref().and_then(|s| s.entry) else { return false };
        let mut pending = vec![t];
        while let Some(&x) = pending.last() {
            if self.derived.contains_key(&x) {
                pending.pop();
                continue;
            }
            if x == sp {
                self.derived.insert(x, true);
                pending.pop();
                continue;
            }
            let args = self.s.args(x);
            let missing: Vec<Expr> = args.iter().copied().filter(|a| !self.derived.contains_key(a)).collect();
            if missing.is_empty() {
                let derived = args.iter().any(|a| self.derived[a]);
                self.derived.insert(x, derived);
                pending.pop();
            } else {
                pending.extend(missing);
            }
        }
        self.derived[&t]
    }

    fn uses_stack(&mut self, arg: &Operand) -> bool {
        match arg {
            Operand::Imm(_) => false,
            Operand::Value(id) => self.values.get(id).copied().is_some_and(|t| self.stack_derived(t)),
        }
    }

    fn guard_stack(&mut self, offset: i64, arg: &Operand, reach: &mut Expr) -> ResultOf<()> {
        let Some((sp, room)) = self.stack.as_ref().and_then(|stack| {
            let (sp, _) = stack.entry?;
            Some((sp, stack.signed_bits))
        }) else {
            self.lose(*reach);
            return Ok(());
        };
        let addr = match self.operand(arg) {
            Ok(addr) => addr,
            Err(Stop::Unsupported) => {
                self.lose(*reach);
                return Ok(());
            }
            Err(error) => return Err(error),
        };
        let width = self.s.width(sp);
        if width != self.s.width(addr) || width > 64 {
            self.lose(*reach);
            return Ok(());
        }
        self.work.charge(width as usize)?;
        // A private frame lies below entry SP without crossing the end of the
        // address space or the hole between sign-extended canonical halves.
        // Check the actual IR address as well: mixed-width arithmetic must not
        // replace an affine access by one across that hole.
        let room = room.map_or(width, |bits| (bits - 1).min(width));
        let no_wrap = constraints::unsigned_at_least(&mut self.s, sp, room, offset.unsigned_abs());
        let matches = constraints::offset_eq(&mut self.s, sp, addr, offset);
        *reach = self.s.and(&[*reach, no_wrap, matches]);
        self.check()
    }

    /// Narrows `reach` to where an ordinary RAM access completes (see
    /// [`memory::valid_ram_access`]): by its `address` term when encoded, otherwise by
    /// the address facts; neither deciding it makes the path imprecise.
    fn complete_in_ram(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        arg: &Operand,
        address: Option<Expr>,
        access: Access,
        reach: &mut Expr,
    ) {
        let valid = match address {
            Some(address) => memory::valid_ram_access(&mut self.s, address, access),
            None => self.operand_fact(facts, site.0, arg).filter(|&fact| memory::never_faults(fact, access)).map(|_| self.s.tt()),
        };
        match valid {
            Some(valid) => *reach = self.s.and2(*reach, valid),
            None => self.lose(*reach),
        }
    }

    fn lose(&mut self, reach: Expr) {
        self.uncapped = self.s.or2(self.uncapped, reach);
        self.lost = self.s.or2(self.lost, reach);
    }

    fn inst(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        inst: &Inst,
        selected: bool,
        reach: &mut Expr,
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
            Op::ReadInput(source, _) => {
                if selected {
                    self.opaque_results(inst)?;
                    if let Some(&reply) = self.values.get(&inst.results[0].id) {
                        self.inputs.push((site, *source, reply));
                    }
                }
            }
            Op::ReadMem(access) => {
                // Under the RAM contract an ordinary access may fault whether or not its
                // value is used: the path goes on only where it does not. (A selected
                // access to the private frame is guarded by its frame cell instead.)
                let mut lowered = None;
                if self.plain_ram && (!selected || self.memory.stack_offset(site).is_none()) {
                    lowered = match self.operand(&inst.args[0]) {
                        Ok(address) => Some(address),
                        Err(error @ (Stop::Limit(_) | Stop::Solver(_))) => return Err(error),
                        Err(Stop::Unsupported) => None,
                    };
                    self.complete_in_ram(facts, site, &inst.args[0], lowered, *access, reach);
                }
                // A load that cannot complete here is not modeled (nor its table bytes):
                // the block stops at a false guard, so nothing reads its result.
                if selected && !is_false(&self.s, *reach) {
                    self.load(facts, site, inst, *access, lowered, state, reach)?;
                }
            }
            Op::WriteMem(access) => {
                let offset = self.memory.stack_offset(site);
                if self.uses_stack(&inst.args[1])
                    || (offset.is_none() && self.uses_stack(&inst.args[0]))
                {
                    self.lose(*reach);
                }
                if let Some(offset) = offset {
                    self.guard_stack(offset, &inst.args[0], reach)?;
                }
                let mut operands = Vec::with_capacity(inst.args.len());
                for arg in &inst.args {
                    operands.push(match self.operand(arg) {
                        Ok(word) => Some(word),
                        Err(error @ (Stop::Limit(_) | Stop::Solver(_))) => return Err(error),
                        Err(Stop::Unsupported) => None,
                    });
                }
                let effect = self.memory.store(&mut self.s, &mut state.memory, site, *access, &operands);
                if let Some(valid) = effect {
                    *reach = self.s.and2(*reach, valid);
                } else {
                    self.lose(*reach);
                }
                // A store to a tracked cell carries its own validity in `effect`.
                if self.plain_ram && offset.is_none() {
                    self.complete_in_ram(facts, site, &inst.args[0], operands[0], *access, reach);
                }
            }
            Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                state.memory.clear();
                self.lose(*reach);
                self.clobber_regs(state, false)?;
                if selected { self.opaque_results(inst)?; }
            }
            // Even an unused FP op may trap: the path goes on only where it does not.
            Op::Fp(fp) => self.fp(inst, *fp, selected, reach)?,
        }
        self.check()
    }

    fn pure(&mut self, inst: &Inst) -> ResultOf<()> {
        let args = inst.args.iter().map(|arg| self.operand(arg)).collect::<ResultOf<Vec<_>>>()?;
        let count = args.first().map_or(0, |&arg| self.s.width(arg) as usize);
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
        // Operations that reach here always lower, except carry chains too wide to lower.
        let words = word::lower(&mut self.s, &inst.op, &args).map_err(|_| Stop::Unsupported)?;
        for (binding, word) in inst.results.iter().zip(words) {
            self.values.insert(binding.id, word);
        }
        Ok(())
    }

    /// An FP instruction: lowered for its results when selected, otherwise only for
    /// whether it completes, which its rounding mode decides (and its data operands
    /// when they can trap, `word::fp_data_traps`).
    fn fp(&mut self, inst: &Inst, fp: FpInst, selected: bool, reach: &mut Expr) -> ResultOf<()> {
        if !selected {
            self.remaining_ops.charge(1)?;
        }
        let completion_only = !selected && !word::fp_data_traps(fp);
        let first = if completion_only { inst.args.len().saturating_sub(1) } else { 0 };
        let needed = &inst.args[first..];
        let mut args = Vec::with_capacity(needed.len());
        for arg in needed {
            match self.operand(arg) {
                Ok(word) => args.push(word),
                Err(error @ (Stop::Limit(_) | Stop::Solver(_))) => return Err(error),
                Err(Stop::Unsupported) => {
                    self.lose(*reach);
                    return if selected { self.opaque_results(inst) } else { Ok(()) };
                }
            }
        }
        let trap = if completion_only {
            self.work.charge(3)?;
            word::fp_rounding_trap(&mut self.s, args[0])
        } else {
            self.work.charge(word::fp_work(fp))?;
            let Ok(lowered) = word::lower_fp(&mut self.s, fp, &args) else {
                self.lose(*reach);
                return if selected { self.opaque_results(inst) } else { Ok(()) };
            };
            if selected {
                for (binding, word) in inst.results.iter().zip(lowered.results) {
                    self.values.insert(binding.id, word);
                }
            }
            self.s.or2(lowered.rounding_trap, lowered.subnormal_trap)
        };
        // As for a branch condition: completion that depends on the stack pointer is no
        // exact guard (the private frame stands for any ABI-valid stack).
        if self.stack_derived(trap) {
            self.lose(*reach);
        }
        let completes = self.s.not(trap);
        *reach = self.s.and2(*reach, completes);
        Ok(())
    }

    fn opaque_results(&mut self, inst: &Inst) -> ResultOf<()> {
        for binding in &inst.results {
            let word = self.fresh(binding.width)?;
            self.values.insert(binding.id, word);
        }
        Ok(())
    }

    /// `inst` loading through `address`, the lowered address operand when the caller
    /// already has it.
    #[allow(clippy::too_many_arguments)]
    fn load(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        inst: &Inst,
        access: Access,
        address: Option<Expr>,
        state: &State,
        reach: &mut Expr,
    ) -> ResultOf<()> {
        let addr = &inst.args[0];
        if let Some(offset) = self.memory.stack_offset(site) {
            self.guard_stack(offset, addr, reach)?;
        } else if self.uses_stack(addr) {
            self.lose(*reach);
        }
        let addr_fact = self.operand_fact(facts, site.0, addr);
        let addr = match address {
            Some(address) => address,
            None => self.operand(addr)?,
        };
        let result = &inst.results[0];
        self.work.charge(usize::from(result.width.bits()))?;
        if self.memory.stack_offset(site).is_none()
            && let Some((word, valid)) = self.fixed_ram(addr, access)?
        {
            *reach = self.s.and2(*reach, valid);
            self.values.insert(result.id, word);
            return Ok(());
        }
        let load = self.memory.load(&mut self.s, &state.memory, site, access, addr, addr_fact);
        self.check()?;
        // A wide abstract address need not imply a wide table on paths that reach
        // this load. Prove coverage before exposing a smaller immutable window.
        let load = if self.discovery
            && self.memory.stack_offset(site).is_none()
            && load.as_ref().is_none_or(|load| load.capped)
        {
            self.memory.prove_table_window(&mut self.s, &mut self.query_budget, access, addr, *reach,
                load.as_ref().map(|load| load.covered))?.or(load)
        } else {
            load
        };
        let word = match load {
            // Only the table byte budget keeps a read of mapped bytes unmodeled.
            Some(load) if load.capped => {
                let mapped = self.s.and2(*reach, load.covered);
                self.lost = self.s.or2(self.lost, mapped);
                self.capped = self.s.or2(self.capped, mapped);
                let unmapped = self.s.not(load.covered);
                let unmapped = self.s.and2(*reach, unmapped);
                self.lose(unmapped);
                self.fresh(result.width)?
            }
            Some(load) if load.complete => {
                *reach = self.s.and2(*reach, load.covered);
                load.word
            }
            Some(load) => {
                // Where immutable coverage is absent, a generic successful host read
                // can be overapproximated by an unconstrained reply for target closure.
                // Other clients still need exact execution witnesses.
                if !self.discovery {
                    let uncovered = self.s.not(load.covered);
                    let missing = self.s.and2(*reach, uncovered);
                    self.lose(missing);
                }
                let unknown = self.fresh(result.width)?;
                self.select(load.covered, load.word, unknown)?
            }
            None => {
                if !self.discovery || self.memory.stack_offset(site).is_some() {
                    self.lose(*reach);
                }
                self.fresh(result.width)?
            }
        };
        self.values.insert(result.id, word);
        Ok(())
    }

    /// Concrete-address ordinary RAM reads share byte cells, including across
    /// differently sized or ordered accesses. ROM reads keep the usual table
    /// model and budget; a partially mapped read is not modeled as RAM.
    fn fixed_ram(&mut self, addr: Expr, access: Access) -> ResultOf<Option<(Expr, Expr)>> {
        let Some(image) = self.readonly_ram else { return Ok(None) };
        let Some(base) = self.s.bv_value(addr).filter(|v| v.width() <= 64).map(sat_smt::BvVal::low_u64) else {
            return Ok(None);
        };
        let width = access.width.bits();
        if !width.is_multiple_of(8) { return Ok(None); }
        let bytes = u64::from(width / 8);
        let Some(last) = base.checked_add(bytes - 1) else { return Ok(None) };
        if image.ranges().iter().any(|(start, data)| *start <= last && *start + (data.len() as u64 - 1) >= base) {
            return Ok(None);
        }
        let Some(valid) = memory::valid_ram_access(&mut self.s, addr, access) else { return Ok(None) };
        let byte = |enc: &mut Self, slot: u64| -> ResultOf<Expr> {
            if let Some(&v) = enc.entry_memory.get(&slot) { return Ok(v); }
            let v = enc.fresh(Width::new(8).expect("byte width"))?;
            enc.entry_memory.insert(slot, v);
            Ok(v)
        };
        let address = |i| if access.endian == Endian::Little { last - i } else { base + i };
        let mut word = byte(self, address(0))?;
        for i in 1..bytes {
            let lo = byte(self, address(i))?;
            word = self.s.concat(word, lo);
        }
        Ok(Some((word, valid)))
    }

    fn operand_fact(&self, facts: &ValueAnalysis, block: BlockId, arg: &Operand) -> Option<AbsVal> {
        if self.prefix_of == Some(block) { return None; }
        facts.operand(block, arg)
    }

    fn facts(&mut self, facts: &ValueAnalysis, block: BlockId, mut reach: Expr) -> ResultOf<Expr> {
        self.work.charge(self.values.len())?;
        let values: Vec<(ValueId, Expr)> = self.values.iter().map(|(&id, &t)| (id, t)).collect();
        for (id, word) in values {
            if is_false(&self.s, reach) { return Ok(reach); }
            if let Some(fact) = facts.operand(block, &Operand::Value(id))
                && fact != AbsVal::top(fact.width())
            {
                self.work.charge(self.s.width(word) as usize)?;
                let fact = constraints::scalar(&mut self.s, word, fact);
                reach = self.s.and2(reach, fact);
            }
        }
        for (lhs, rhs, rel) in facts.relations(block) {
            if is_false(&self.s, reach) { return Ok(reach); }
            self.work.charge(1)?;
            if let (Some(&lhs), Some(&rhs)) = (self.values.get(&lhs), self.values.get(&rhs)) {
                self.work.charge(self.s.width(lhs) as usize)?;
                let fact = constraints::relation(&mut self.s, lhs, rhs, rel);
                reach = self.s.and2(reach, fact);
            }
        }
        self.check()?;
        Ok(reach)
    }

    fn finish(
        mut self,
        f: &Function,
        facts: &ValueAnalysis,
        target: &Target<'_>,
        guard: Expr,
    ) -> ResultOf<Projection> {
        // Frame metadata doesn't encode the caller's concrete ABI-valid stack
        // pointer domain. Independence from that pointer permits an ABI-valid
        // realization of the modeled private storage, not a witness for an
        // arbitrary observable or tested stack address.
        if target.outputs.iter().any(|arg| self.uses_stack(arg)) {
            self.lose(guard);
        }
        let outputs = target.outputs.iter().map(|arg| {
            if is_false(&self.s, guard) {
                // No value is observed; preserve the output arity and widths.
                let at = target.block;
                let width = if let Some(fact) = facts.operand(at, arg) {
                    fact.width()
                } else {
                    ir_core::verify::width_at_terminator(f, arg, at).map_err(Stop::Solver)?.ok_or(Stop::Unsupported)?
                };
                self.work.charge(usize::from(width.bits()))?;
                Ok(self.s.bv_zero(u32::from(width.bits())))
            } else {
                self.operand(arg)
            }
        }).collect::<ResultOf<Vec<_>>>()?;
        let imprecise = self.s.and2(guard, self.lost);
        let capped = self.s.and2(guard, self.capped);
        let uncapped = self.s.and2(guard, self.uncapped);
        self.check()?;
        let exact = is_false(&self.s, imprecise);
        let inputs = self.inputs;
        let mut query_budget = self.query_budget;
        query_budget.set_table_bytes_left(self.memory.table_bytes_left());
        Ok(Projection { solver: self.s, query_budget,
            guard, outputs, exact, imprecise, capped, uncapped, entry: self.entry, inputs, entry_memory: self.entry_memory })
    }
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
