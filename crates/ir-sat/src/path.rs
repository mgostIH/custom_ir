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
use crate::{check::Scope, receipt::{PathPlan, PathState}};
use query::QueryBudget;
pub use query::SolverBudget;

mod cfg;
mod constraints;
pub(crate) mod memory;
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

pub(crate) type InputTerm = ((BlockId, usize), u32, Expr, Expr, crate::receipt::InvocationPath);

pub(crate) struct Projection<'a> {
    /// The projection's terms; queries solve over it.
    pub solver: Solver,
    pub query_budget: QueryBudget<'a>,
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
    pub inputs: Vec<InputTerm>,
    pub initial_array: Option<Expr>,
    /// Symbolic entry bytes for read-only ordinary RAM in dependence queries.
    pub entry_memory: BTreeMap<u64, Expr>,
    /// Symbolically addressed initial bytes a single-run RAM witness may need.
    pub ram_reads: Vec<(Expr, Expr)>,
    /// `imprecise` splits into `capped`, where a ROM-table read of mapped bytes stayed
    /// unmodeled only because its table needed more than `max_table_cells` bytes, and
    /// `uncapped`, where something else is unmodeled (they may overlap).
    pub capped: Expr,
    pub uncapped: Expr,
    /// Every point where `uncapped` grew, in encoding order, with the path reaching it.
    pub losses: Vec<(Expr, Loss)>,
}

/// Where and why a projection stopped being exact on some path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Loss {
    pub site: Site,
    pub cause: Cause,
}

/// What a projection does not model at a [`Loss`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cause {
    /// A call: its effects on registers and memory.
    Call,
    /// A checked predicate covers normal returns but leaves other outputs abstract.
    NormalRelation,
    /// A feasible original-body residual could not be represented exactly.
    OriginalResidual,
    /// An indirect exit: its continuation is not resolved.
    IndirectExit,
    /// A device access, barrier or trap event, which may change registers and memory.
    Event,
    /// A load of bytes that are not (provably) immutable image bytes.
    Load,
    /// A fixed-address RAM load of bytes a call, event, input callback or store may
    /// have changed to values the projection does not model.
    OverwrittenRam,
    /// A store whose effect on the tracked private frame is not modeled.
    Store,
    /// An access whose completion in ordinary RAM is not decided.
    RamAccess,
    /// A private-frame access that cannot be tied to the entry stack pointer.
    Frame,
    /// A branch, address, value or completion depending on the entry stack pointer,
    /// which the private frame leaves abstract.
    StackPointer,
    /// A floating-point operation the projection does not lower.
    Fp,
}

impl std::fmt::Display for Loss {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self.cause {
            Cause::Call => "call (effects not modeled)",
            Cause::NormalRelation => "checked normal-return relation (abstract countermodel only)",
            Cause::OriginalResidual => "original call residual (incomplete execution)",
            Cause::IndirectExit => "indirect exit (continuation unresolved)",
            Cause::Event => "device access, barrier or trap event (effects not modeled)",
            Cause::Load => "load of bytes that are not immutable image bytes",
            Cause::OverwrittenRam => "fixed-address RAM load of bytes a call, event, input callback or store may have changed to unmodeled values",
            Cause::Store => "store not modeled in the private frame",
            Cause::RamAccess => "RAM access whose completion is not decided",
            Cause::Frame => "private-frame access not tied to the entry stack pointer",
            Cause::StackPointer => "dependence on the abstract entry stack pointer",
            Cause::Fp => "floating-point operation not lowered",
        })?;
        match self.site {
            Site::Inst(block, index) => write!(f, " at bb{}[{index}]", block.0),
            Site::Term(block) => write!(f, " at the terminator of bb{}", block.0),
        }
    }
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
            Self::Ops => "op limit (raise with --max-ops N)",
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
    /// An entry-to-site path repeats a block: the projection is acyclic.
    Loop,
    /// Only executions through an unmodeled operation, address or byte satisfy it; the
    /// first loss on such an execution, when one is identified.
    Imprecise(Option<Loss>),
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
            Self::Loop => f.write_str("loop: an entry-to-site path repeats a block, and the projection is acyclic"),
            Self::Imprecise(loss) => {
                f.write_str("imprecise path: only an inexact part of the projection satisfies the query")?;
                loss.as_ref().map_or(Ok(()), |loss| write!(f, "; first loss: {loss}"))
            }
            Self::Incomplete(why) => write!(f, "solver incomplete: {why}"),
            Self::Replay(why) => write!(f, "witness replay: {why}"),
        }
    }
}

pub(crate) enum Encode<'a> {
    Projected(Box<Projection<'a>>),
    Unsupported,
    Loop,
    Limit(Budget),
}

impl Encode<'_> {
    /// Why no projection was built, if none was.
    pub(crate) fn unknown(&self) -> Option<Unknown> {
        match self {
            Self::Projected(_) => None,
            Self::Unsupported => Some(Unknown::Unsupported),
            Self::Loop => Some(Unknown::Loop),
            Self::Limit(budget) => Some(Unknown::Budget(*budget)),
        }
    }
}

enum Stop {
    Unsupported,
    Loop,
    Limit(Budget),
    Solver(String),
}

type ResultOf<T> = Result<T, Stop>;

pub(crate) struct EncodeOptions<'a> {
    limits: Limits,
    discovery: bool,
    coupled_ram: bool,
    pub(crate) budget: Option<&'a SolverBudget>,
}

impl EncodeOptions<'_> {
    pub(crate) fn discovery(limits: Limits) -> Self {
        Self { limits, discovery: true, coupled_ram: false, budget: None }
    }
}

impl From<Limits> for EncodeOptions<'_> {
    fn from(limits: Limits) -> Self {
        Self { limits, discovery: false, coupled_ram: false, budget: None }
    }
}

struct Target<'a> {
    block: BlockId,
    before: Option<usize>,
    outputs: &'a [&'a Operand],
    register_outputs: &'a [(RegId, Width)],
    bypass: bool,
    first_visit: bool,
    selected_register: Option<(RegId, Width)>,
}

impl Target<'_> {
    fn prefix<'a>(&self, block: BlockId, body: &'a Block) -> &'a [Inst] {
        let count = self.before.filter(|_| block == self.block).unwrap_or(body.insts.len());
        &body.insts[..count]
    }
}

/// Private encoder inputs, also used by discovery before a proof subject exists.
struct Inputs<'a, 'i> {
    entry_ranges: &'a [(RegId, AbsVal)],
    continuation_ranges: &'a [(BlockId,RegId,AbsVal)],
    calls: Option<&'a PathPlan>,
    function: &'a Function,
    facts: &'a ValueAnalysis,
    readonly: &'a ReadOnlyImage<'i>,
    frame: Option<&'a Frame>,
    ordinary_ram: bool,
    check_completion: bool,
}

/// Project a terminator or an instruction before its effect.
pub(crate) fn encode_site<'a>(
    scope: &Scope<'a, '_>,
    site: Site,
    outputs: &[&Operand],
    coupled_ram: bool,
    resume: Option<(Solver, QueryBudget<'a>)>,
) -> Result<Encode<'a>, String> {
    encode_observation(scope, site, outputs, &[], coupled_ram, resume)
}

pub(crate) fn encode_observation<'a>(
    scope: &Scope<'a, '_>,
    site: Site,
    outputs: &[&Operand],
    register_outputs: &[(RegId, Width)],
    coupled_ram: bool,
    resume: Option<(Solver, QueryBudget<'a>)>,
) -> Result<Encode<'a>, String> {
    let (block, before) = match site {
        Site::Inst(block, index) => (block, Some(index)),
        Site::Term(block) => (block, None),
    };
    if scope.function().blocks.get(block.0 as usize).is_none_or(|body| before.is_some_and(|i| i >= body.insts.len())) {
        return Err(format!("invalid projection site {site:?}"));
    }
    encode_scope(scope, Target { block, before, outputs, register_outputs, bypass: false, first_visit: false, selected_register: None }, coupled_ram, resume)
}

/// Entry-to-first-visit projection for witness search only. Never use as a
/// projection of values across all visits to a loop.
pub(crate) fn first_visit<'a>(scope: &Scope<'a, '_>, site: Site, params: &[&Operand]) -> Result<Encode<'a>, String> {
    let (block, before) = match site {
        Site::Inst(block, index) => (block, Some(index)),
        Site::Term(block) => (block, None),
    };
    encode_scope(scope, Target { block, before, outputs: params, register_outputs: &[], bypass: false,
        first_visit: true, selected_register: None }, false, None)
}

/// Project the selected observation, or returns whose prefixes avoid its block.
/// A proved machine return is a possible (not replay-certified) bypass; other
/// unresolved transfers in the bypass CFG are reported separately as losses.
/// Keep the selected register in both entry states.
pub(crate) fn encode_dependence<'a>(
    scope: &Scope<'a, '_>, at: BlockId, outputs: &[&Operand], bypass: bool, selected_register: Option<(RegId, Width)>,
    resume: Option<(Solver, QueryBudget<'a>)>,
) -> Result<Encode<'a>, String> {
    encode_scope(scope, Target { block: at, before: None, outputs, register_outputs: &[], bypass, first_visit: false, selected_register }, true, resume)
}

/// Exits that do not establish either a normal return or the end of execution.
pub(crate) fn unresolved_exit(term: &Term, block: BlockId, calls: Option<&PathPlan>) -> Option<Cause> {
    match term {
        Term::Call { .. } => (!matches!(calls.and_then(|p| p.site(block)).map(|s| s.control()),
            Some(crate::receipt::ControlEffect::Closed(_)))).then_some(Cause::Call),
        Term::IndirectJump { .. } => Some(Cause::IndirectExit),
        Term::TrapExit(reason) if !matches!(reason, TrapReason::Arch(_)) => Some(Cause::Event),
        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => None,
    }
}

pub(crate) fn machine_return(frame: Option<&Frame>, block: BlockId) -> bool {
    frame.is_some_and(|frame| frame.machine_returns.contains_key(&block))
}

fn encode_scope<'a>(
    scope: &Scope<'a, '_>, target: Target<'_>, coupled_ram: bool, resume: Option<(Solver, QueryBudget<'a>)>,
) -> Result<Encode<'a>, String> {
    let options = EncodeOptions { coupled_ram, budget: scope.budget, ..scope.limits().into() };
    let inputs = Inputs {
        function: scope.function(), facts: scope.facts(), readonly: scope.readonly(),
        // A first-visit hint can choose a concrete byte-RAM host even when
        // the general contract permits other replies. Never use it to prove absence.
        frame: scope.frame(), ordinary_ram: target.first_visit || scope.ordinary_ram() && (coupled_ram || scope.model_ram_values),
        check_completion: true,
        calls: scope.calls,
        entry_ranges: scope.entry_ranges,
        continuation_ranges: scope.continuation_ranges,
    };
    encode_target(inputs, target, options, resume)
}

/// `f` must be verified, and `facts` and `frame` must describe this exact IR.
/// Supplying a private frame asserts the stack and ordinary RAM contracts of
/// `Frame`; the encoder cannot validate these against an arbitrary caller/host.
pub(crate) fn encode<'a>(
    f: &Function,
    facts: &ValueAnalysis,
    at: BlockId,
    outputs: &[&Operand],
    readonly: &ReadOnlyImage<'_>,
    frame: Option<&Frame>,
    options: impl Into<EncodeOptions<'a>>,
) -> Result<Encode<'a>, String> {
    let options = options.into();
    let inputs = Inputs { function: f, facts, readonly, frame, ordinary_ram: false, check_completion: false, calls: None, entry_ranges: &[],
        continuation_ranges:&[] };
    encode_target(inputs, Target { block: at, before: None, outputs, register_outputs: &[], bypass: false, first_visit: false, selected_register: None }, options, None)
}

fn encode_target<'a>(
    inputs: Inputs<'_, '_>,
    target: Target<'_>,
    options: EncodeOptions<'a>,
    resume: Option<(Solver, QueryBudget<'a>)>,
) -> Result<Encode<'a>, String> {
    match build(inputs, &target, options, resume) {
        Ok(projection) => Ok(Encode::Projected(Box::new(projection))),
        Err(Stop::Unsupported) => Ok(Encode::Unsupported),
        Err(Stop::Loop) => Ok(Encode::Loop),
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

fn build<'a>(
    inputs: Inputs<'_, '_>,
    target: &Target<'_>,
    options: EncodeOptions<'a>,
    resume: Option<(Solver, QueryBudget<'a>)>,
) -> ResultOf<Projection<'a>> {
    let Inputs { function: f, facts, readonly, frame, ordinary_ram, check_completion, calls, entry_ranges, .. } = inputs;
    let EncodeOptions { limits, discovery, coupled_ram, budget } = options;
    if let Some(budget) = budget {
        let (calls, ticks) = budget.remaining();
        if calls == 0 { return Err(Stop::Limit(Budget::Calls)); }
        if ticks == 0 { return Err(Stop::Limit(Budget::Ticks)); }
    }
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
    let plan = cfg::Plan::new(f, at, limits.max_blocks, &traps, target.bypass, target.first_visit, calls)?;
    if !target.bypass && target.before.is_none() && (!facts.reachable(at) || target.outputs.iter().any(|arg| facts.operand(at, arg).is_none())) {
        return Err(Stop::Unsupported);
    }
    let frame = frame.filter(|f| f.contract() == FrameContract::AbiPrivateLocals);
    // Check/replay interprets raw IR addresses as byte addresses with declared
    // alignment and a 64-bit span, even without coupling reads as ordinary RAM.
    let check_completion = check_completion || ordinary_ram || frame.is_some();
    let needed = if plan.vacuous {
        Slice::default()
    } else {
        dependencies(f, target, &plan, facts, frame.map(|frame| (frame, &memory)), check_completion,
            ordinary_ram && !coupled_ram && !discovery, graph_work, calls)?
    };
    let (mut s, query_budget) = resume.unwrap_or_else(|| {
        let config = Config { gate_limit: u64::try_from(limits.max_gates).unwrap_or(u64::MAX), ..Config::default() };
        (Solver::with_config(config), QueryBudget::new(limits.max_calls, limits.max_ticks).with_shared(budget))
    });
    // A resumed encoding (the second run of a dependence query) shares the first
    // one's ROM table budget: the solver keeps both runs' tables.
    if let Some(left) = query_budget.table_bytes_left() {
        memory.limit_table_bytes(left);
    }
    // Sharing fixed-address entry bytes assumes ordinary RAM, which the scope or its
    // private frame contract must assert (a generic bus may answer each read
    // differently). Each path then tracks the fixed-address bytes it writes, and where
    // a call, event, input callback or non-fixed store may have overwritten the others
    // (`Ram`). Other reads keep the existing model.
    let coupled_ram = coupled_ram && calls.is_none() && (ordinary_ram || frame.is_some());
    let array = (calls.is_some() || ordinary_ram && !coupled_ram && !discovery).then(|| s.declare_array("entry_ram", 64, 8));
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
        check_completion,
        shared_frame: calls.is_some(),
        derived: HashMap::new(),
        memory,
        lost,
        capped: lost,
        uncapped: lost,
        losses: Vec::new(),
        fresh: 0,
        entry: Vec::new(),
        inputs: Vec::new(),
        coupled_ram: coupled_ram.then_some(readonly),
        initial_array: array,
        image: readonly,
        ram_reads: Vec::new(),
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
    if let Some(calls) = calls {
        for (reg, width) in calls.registers() {
            let index = enc.regs.len();
            if enc.regs.entry(reg).or_insert((index, width)).1 != width { return Err(Stop::Unsupported); }
        }
    }
    for &(reg, width) in target.register_outputs {
        let index = enc.regs.len();
        enc.regs.entry(reg).or_insert((index, width));
    }
    if let Some((reg, width)) = target.selected_register {
        let index = enc.regs.len();
        enc.regs.entry(reg).or_insert((index, width));
    }
    for &(reg, value) in entry_ranges {
        let index = enc.regs.len();
        if enc.regs.entry(reg).or_insert((index, value.width())).1 != value.width() {
            return Err(Stop::Unsupported);
        }
    }
    if plan.vacuous {
        let never = enc.s.ff();
        return enc.finish(f, facts, target, never, &[]);
    }
    enc.lower(inputs, target, &plan, &needed)
}

#[allow(clippy::too_many_arguments)]
fn dependencies(
    f: &Function,
    target: &Target<'_>,
    plan: &cfg::Plan<'_>,
    facts: &ValueAnalysis,
    frame: Option<(&Frame, &memory::Memory<'_, '_>)>,
    check_completion: bool,
    track_stores: bool,
    graph_work: usize,
    calls: Option<&PathPlan>,
) -> ResultOf<Slice> {
    let at = target.block;
    // A call can read a register or alias a store even if the caller's local
    // slice has no read. Preserve all effects feeding the invocation snapshot.
    if let Some(calls) = calls {
        let mut slice = Slice::default();
        let mut work = Work(graph_work, Budget::Ops);
        slice.params.extend(f.params.iter().map(|p| p.id));
        for &n in &plan.order {
            let b = &f.blocks[n];
            let id = BlockId(n as u32);
            let count = target.prefix(id, b).len();
            work.charge(count + b.params.len())?;
            slice.block_params.extend(b.params.iter().map(|p| (id, p.id)));
            let original = calls.original().blocks[n].insts.len();
            slice.sites.extend((0..count.min(original)).map(|i| Site::Inst(id,i)));
            if id == at && count > original {
                for (i,probe) in b.insts[original..count].iter().enumerate() {
                    if target.outputs.iter().any(|op| **op == Operand::Value(probe.results[0].id)) {
                        slice.sites.insert(Site::Inst(id,original+i));
                    }
                }
            }
        }
        return Ok(slice);
    }
    let policy = match frame {
        Some((frame, _)) => MemoryPolicy::PlainRam { frame: Some(frame) },
        None => MemoryPolicy::Generic,
    };
    // Nothing flows out of an excluded or trapping block (phi inputs, state,
    // control). Represent it with an empty body to omit its graph work.
    let view;
    let sliced = if plan.completes.contains(&false) {
        let blocks = f.blocks.iter().zip(&plan.completes).enumerate().map(|(n,(body, &completes))| {
            if completes {
                let mut body = body.clone();
                // A bypass stops at the first unresolved transfer.
                if target.bypass && matches!(body.term, Term::Call { .. }) && calls.and_then(|p| p.site(BlockId(n as u32))).is_none() {
                    body.term = Term::TrapExit(TrapReason::FpRoundingMode);
                }
                body
            } else {
                Block { params: body.params.clone(), insts: Vec::new(), term: Term::TrapExit(TrapReason::FpRoundingMode) }
            }
        });
        view = Function { name: f.name.clone(), params: f.params.clone(), returns: f.returns.clone(), blocks: blocks.collect() };
        &view
    } else {
        f
    };
    let site = target.before.map_or(Site::Term(at), |i| Site::Inst(at, i));
    let seeds: Vec<_> = target.register_outputs.iter().map(|&(reg, _)| Seed::RegisterBefore(site, reg)).collect();
    let graph = SliceGraph::build_bounded_with_seeds(sliced, policy, &seeds, graph_work).map_err(|_| Stop::Limit(Budget::Ops))?;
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
    for seed in seeds { extend(&mut needed, seed)?; }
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
    // A memory effect must complete even if its result (or stored value) is
    // dead. Only slice the address when completion needs more than value facts.
    if check_completion {
        for &block in &plan.order {
            let id = BlockId(block as u32);
            for (i, inst) in target.prefix(id, &f.blocks[block]).iter().enumerate() {
                if track_stores && matches!(inst.op, Op::WriteMem(_)) {
                    for arg in &inst.args {
                        if let Operand::Value(id) = arg && seen.insert(*id) { extend(&mut needed, Seed::Operand(arg))?; }
                    }
                }
                if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op
                    && let address @ Operand::Value(value) = &inst.args[0]
                    && !seen.contains(value)
                    && (frame.is_some_and(|(_, memory)| memory.stack_offset((id, i)).is_some())
                        || !completion_fact(facts, id, address, id == at && target.before.is_some())
                            .is_some_and(|fact| memory::never_faults(fact, access)))
                {
                    extend(&mut needed, Seed::Operand(address))?;
                    seen.insert(*value);
                }
            }
        }
    }
    Ok(needed)
}

fn completion_fact(facts: &ValueAnalysis, block: BlockId, arg: &Operand, prefix_only: bool) -> Option<AbsVal> {
    // At an instruction observation, end-of-block facts may reflect effects
    // after the site. Only the statically declared address width still applies.
    let fact = facts.operand(block, arg)?;
    Some(if prefix_only { AbsVal::top(fact.width()) } else { fact })
}

#[derive(Default)]
struct State {
    regs: Vec<Expr>,
    memory: memory::State,
    ram: Ram,
    array: Option<Expr>,
}

/// Fixed-address ordinary RAM on a path, under the coupled dependence contract.
/// `written` holds the bytes fixed-address stores wrote (with every later store
/// applied); any other byte holds its entry value, except where `clobbered` (a call,
/// event, input callback or store with an unencoded address may have changed it),
/// then each of `computed` in order. `None` stands for false.
#[derive(Clone, Default)]
struct Ram {
    clobbered: Option<Expr>,
    /// Bytes written on the path: the value, and where it is unknown.
    written: BTreeMap<u64, (Expr, Option<Expr>)>,
    /// Stores to computed (or image-overlapping) addresses since the last clobber.
    computed: Vec<Computed>,
}

/// A store to an encoded but not fixed address: it changes a fixed byte exactly where
/// its address range covers it (and `guard` holds, for stores of one predecessor).
#[derive(Clone, PartialEq)]
struct Computed {
    guard: Option<Expr>,
    address: Expr,
    /// The stored bytes in address order.
    bytes: Vec<Expr>,
    /// The stored value was not encoded: `bytes` are fresh.
    unknown: bool,
}

impl Ram {
    /// Forget written bytes: every byte may now hold anything.
    fn clobber(&mut self, s: &mut Terms) {
        self.written.clear();
        self.computed.clear();
        self.clobbered = Some(s.tt());
    }
}

struct Exit {
    guards: [Expr; 2],
    // Branch selection independent of the completion of preceding effects.
    control: [Expr; 2],
    state: State,
}

struct Live<'a> {
    reach: Expr,
    control: Expr,
    edge: &'a Edge,
    state: &'a State,
}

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

struct Encoder<'a, 'i, 'b> {
    s: Solver,
    query_budget: QueryBudget<'b>,
    discovery: bool,
    work: Work,
    remaining_ops: Work,
    values: BTreeMap<ValueId, Expr>,
    regs: BTreeMap<RegId, (usize, Width)>,
    stack: Option<Stack>,
    check_completion: bool,
    shared_frame: bool,
    /// Whether a term depends on the free part of the entry stack pointer.
    derived: HashMap<Expr, bool>,
    memory: memory::Memory<'a, 'i>,
    lost: Expr,
    /// The reads of mapped bytes only the table byte budget left unmodeled, and every
    /// other loss; together they are `lost`.
    capped: Expr,
    uncapped: Expr,
    /// Where `uncapped` grew, and why (see [`Projection::losses`]).
    losses: Vec<(Expr, Loss)>,
    fresh: usize,
    entry: Vec<(RegId, Expr)>,
    inputs: Vec<InputTerm>,
    /// The immutable image, when fixed-address ordinary RAM is coupled (`Ram`).
    coupled_ram: Option<&'a ReadOnlyImage<'i>>,
    entry_memory: BTreeMap<u64, Expr>,
    initial_array: Option<Expr>,
    image: &'a ReadOnlyImage<'i>,
    ram_reads: Vec<(Expr, Expr)>,
    prefix_of: Option<BlockId>,
}

impl<'b> Encoder<'_, '_, 'b> {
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
        inputs: Inputs<'_, '_>,
        target: &Target<'_>,
        plan: &cfg::Plan<'_>,
        needed: &Slice,
    ) -> ResultOf<Projection<'b>> {
        let Inputs { function: f, facts, frame, calls, .. } = inputs;
        let at = target.block;
        let mut exits: Vec<Option<Exit>> = (0..f.blocks.len()).map(|_| None).collect();
        let mut bypass = self.s.ff();
        for &block in &plan.order {
            let id = BlockId(block as u32);
            let body = &f.blocks[block];
            let mut live = Vec::new();
            for pred in &plan.incoming[block] {
                if let Some(exit) = &exits[pred.from] {
                    let guard = exit.guards[pred.arm];
                    if !is_false(&self.s, guard) {
                        live.push(Live { reach: guard, control: exit.control[pred.arm], edge: pred.edge, state: &exit.state });
                    }
                }
            }
            let (mut reach, control, mut state) = if block == 0 {
                let mut state = State { array: self.initial_array, ..Default::default() };
                self.clobber_regs(&mut state, true)?;
                self.entry = self.regs.iter().map(|(&reg, &(index, _))| (reg, state.regs[index])).collect();
                let mut premise = self.s.tt();
                for &(reg, value) in inputs.entry_ranges {
                    let word = state.regs[self.regs[&reg].0];
                    let test = constraints::scalar(&mut self.s, word, value);
                    premise = self.s.and2(premise, test);
                }
                (premise, premise, state)
            } else if live.is_empty() || ((id != at || target.before.is_none()) && !facts.reachable(id)) {
                (self.s.ff(), self.s.ff(), State::default())
            } else {
                let mut guards: Vec<_> = live.iter().map(|pred| pred.reach).collect();
                let reach = self.s.or(&guards);
                let control = if self.stack.is_some() {
                    guards.clear();
                    guards.extend(live.iter().map(|pred| pred.control));
                    self.s.or(&guards)
                } else {
                    reach
                };
                for (p, param) in body.params.iter().enumerate() {
                    if needed.block_params.contains(&(id, param.id)) {
                        let word = self.phi(live.iter().map(|pred| (pred.control, &pred.edge.args[p])))?;
                        self.values.insert(param.id, word);
                    }
                }
                let state = self.merge_state(&live)?;
                (reach, control, state)
            };

            if !is_false(&self.s, reach) {
                for (i, inst) in target.prefix(id, body).iter().enumerate() {
                    if !target.bypass && id == at && target.before.is_none() && target.register_outputs.is_empty() && terminal_trap(body, i) {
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
            if !target.bypass && id == at {
                return self.finish(f, facts, target, reach, &state.regs);
            }
            if is_false(&self.s, reach) {
                continue;
            }
            // A bound, open call is a potential loss *and* has a normal
            // continuation. Lower it to obtain the precise guarded split.
            if target.bypass && cfg::ends_bypass(&body.term, id, calls) && calls.and_then(|p| p.site(id)).is_none() {
                if let Some(cause) = unresolved_exit(&body.term, id, calls) {
                    self.lose(reach, Site::Term(id), cause);
                }
                if matches!(body.term, Term::Return(_)) || machine_return(frame, id) {
                    bypass = self.s.or2(bypass, reach);
                }
                continue;
            }
            // Completion and abstract facts filter executions, but never choose
            // an edge. In a private frame they may mention entry SP even when
            // control and the joined values are independent of that pointer.
            let control = if self.stack.is_some() { control } else { reach };
            let none = self.s.ff();
            let (guards, control) = match &body.term {
                Term::Jump(_) | Term::Call { .. } => {
                    if matches!(body.term, Term::Call { .. }) {
                        if let Some(plan) = calls.filter(|p| p.site(id).is_some()) {
                            let mut application = PathState {
                                path: reach,
                                regs: self.regs.iter().map(|(&r,&(i,_))| (r,state.regs[i])).collect(),
                                ram: state.array.unwrap_or_else(|| self.s.declare_array("clobbered_ram",64,8)),
                                reads: Vec::new(), losses: Vec::new(), inputs: Vec::new(),
                            };
                            plan.lower(id, &mut self.s, &mut self.query_budget, inputs.readonly, &mut application)
                                .map_err(|why| if matches!(why,crate::receipt::Refusal::Budget(_)) {
                                    Stop::Limit(Budget::Ticks)
                                } else { Stop::Unsupported })?;
                            self.inputs.extend(application.inputs);
                            reach = application.path;
                            for (&reg, &(index,_)) in &self.regs { state.regs[index] = application.regs[&reg]; }
                            self.memory.invalidate_application(&mut state.memory);
                            state.ram = Ram::default();
                            state.array = Some(application.ram);
                            for addr in application.reads {
                                let initial = self.s.select(self.initial_array.expect("application array"), addr);
                                self.ram_reads.push((addr, initial));
                            }
                            for (loss,cause) in application.losses { self.lose(loss,Site::Term(id),cause); }
                        } else {
                            self.clobber_regs(&mut state, false)?;
                            state.memory.clear();
                            state.array = None;
                            state.ram.clobber(&mut self.s);
                            // The audit-only continuation model is havoc plus the
                            // supplied ranges at this call, never at other sites.
                            let mut modeled = false;
                            for &(_, reg, value) in inputs.continuation_ranges.iter().filter(|v| v.0 == id) {
                                if let Some(&(index, width)) = self.regs.get(&reg) && width == value.width() {
                                    let test = constraints::scalar(&mut self.s, state.regs[index], value);
                                    reach = self.s.and2(reach, test);
                                    modeled = true;
                                }
                            }
                            if !modeled { self.lose(reach, Site::Term(id), Cause::Call); }
                        }
                    }
                    ([reach, none], [control, none])
                }
                Term::BranchIf { cond, yes, no } => {
                    if self.uses_stack(cond) {
                        self.lose(reach, Site::Term(id), Cause::StackPointer);
                    }
                    let cond = self.operand(cond)?;
                    let cond = word::is_set(&mut self.s, cond);
                    let mut branches = [none; 2];
                    if plan.included[yes.block.0 as usize] {
                        branches[0] = cond;
                    }
                    if plan.included[no.block.0 as usize] {
                        branches[1] = self.s.not(cond);
                    }
                    let guards = branches.map(|branch| self.s.and2(reach, branch));
                    let control = if control == reach { guards } else {
                        branches.map(|branch| self.s.and2(control, branch))
                    };
                    (guards, control)
                }
                Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {
                    return Err(Stop::Unsupported);
                }
            };
            self.check()?;
            exits[block] = Some(Exit { guards, control, state });
        }
        if target.bypass { self.finish(f, facts, target, bypass, &[]) } else { Err(Stop::Unsupported) }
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
        let first = live[0].state;
        self.work.charge(live.len().saturating_mul(first.regs.len()))?;
        let mut regs = first.regs.clone();
        for &Live { control: guard, state, .. } in &live[1..] {
            for (out, &incoming) in regs.iter_mut().zip(&state.regs) {
                *out = self.select(guard, incoming, *out)?;
            }
        }
        let memory = if live.len() == 1 {
            first.memory.clone()
        } else {
            let states: Vec<_> = live.iter().map(|pred| (pred.control, &pred.state.memory)).collect();
            self.memory.merge(&mut self.s, &states)
        };
        let ram = if live.len() == 1 { first.ram.clone() } else { self.merge_ram(live)? };
        self.check()?;
        let array = live[1..].iter().fold(first.array, |acc, pred| {
            Some(self.s.ite(pred.control, pred.state.array?, acc?))
        });
        Ok(State { regs, memory, ram, array })
    }

    /// Joins fixed-address RAM on mutually exclusive incoming guards. A byte some
    /// predecessor wrote takes each predecessor's value of it ([`Self::ram_byte`]);
    /// computed-address stores keep a shared prefix, then each predecessor's own
    /// stores under its guard.
    fn merge_ram(&mut self, live: &[Live<'_>]) -> ResultOf<Ram> {
        if self.coupled_ram.is_none() {
            return Ok(Ram::default());
        }
        let mut clobbered = None;
        for &Live { control: guard, state, .. } in live {
            if let Some(here) = state.ram.clobbered {
                let here = self.s.and2(guard, here);
                clobbered = Some(clobbered.map_or(here, |old| self.s.or2(old, here)));
            }
        }
        let addresses: BTreeSet<u64> = live.iter().flat_map(|pred| pred.state.ram.written.keys().copied()).collect();
        let mut written = BTreeMap::new();
        for address in addresses {
            let mut value = None;
            let mut unknown = None;
            for &Live { control: guard, state, .. } in live {
                let (incoming, unknown_here) = self.ram_byte(&state.ram, address)?;
                value = Some(match value {
                    None => incoming,
                    Some(old) => self.select(guard, incoming, old)?,
                });
                if let Some(here) = unknown_here {
                    let here = self.s.and2(guard, here);
                    unknown = Some(unknown.map_or(here, |old| self.s.or2(old, here)));
                }
            }
            written.insert(address, (value.expect("a live predecessor"), unknown));
        }
        let first = &live[0].state.ram.computed;
        let shared = (0..first.len()).take_while(|&i| live.iter().all(|pred| pred.state.ram.computed.get(i) == Some(&first[i]))).count();
        let mut computed = first[..shared].to_vec();
        for &Live { control: guard, state, .. } in live {
            for store in &state.ram.computed[shared..] {
                let guard = store.guard.map_or(guard, |own| self.s.and2(guard, own));
                computed.push(Computed { guard: Some(guard), ..store.clone() });
            }
        }
        self.work.charge(computed.len())?;
        Ok(Ram { clobbered, written, computed })
    }

    /// A fixed RAM byte's value in `ram`, and where it is unknown: the written byte,
    /// else its unwritten value ([`Self::unwritten`]) after every computed-address store.
    fn ram_byte(&mut self, ram: &Ram, address: u64) -> ResultOf<(Expr, Option<Expr>)> {
        if let Some(&byte) = ram.written.get(&address) {
            return Ok(byte);
        }
        let mut byte = self.unwritten(address, ram.clobbered)?;
        for store in &ram.computed {
            byte = self.apply_store(store, address, byte)?;
        }
        Ok(byte)
    }

    /// `byte` (the fixed RAM byte at `address`, and where it is unknown) after `store`,
    /// which replaces it exactly where its byte range covers `address` (in the 64-bit
    /// address space a narrower address zero-extends into).
    fn apply_store(&mut self, store: &Computed, address: u64, (value, unknown): (Expr, Option<Expr>)) -> ResultOf<(Expr, Option<Expr>)> {
        let width = self.s.width(store.address);
        self.work.charge(64 * (1 + store.bytes.len()))?;
        let wide = if width < 64 { self.s.zext(store.address, 64 - width) } else { store.address };
        let at = self.s.bv_u64(address, 64);
        let offset = self.s.bvsub(at, wide);
        let count = self.s.bv_u64(store.bytes.len() as u64, 64);
        let mut covers = self.s.bvult(offset, count);
        if let Some(guard) = store.guard {
            covers = self.s.and2(guard, covers);
        }
        if is_false(&self.s, covers) {
            return Ok((value, unknown));
        }
        let (&last, rest) = store.bytes.split_last().expect("a store has bytes");
        let mut stored = last;
        for (k, &byte) in rest.iter().enumerate().rev() {
            let k = self.s.bv_u64(k as u64, 64);
            let here = self.s.eq(offset, k);
            stored = self.s.ite(here, byte, stored);
        }
        let value = self.s.ite(covers, stored, value);
        let unknown = if store.unknown {
            Some(unknown.map_or(covers, |old| self.s.or2(old, covers)))
        } else {
            unknown.map(|old| {
                let kept = self.s.not(covers);
                self.s.and2(old, kept)
            })
        };
        Ok((value, unknown))
    }

    /// The value of a fixed RAM byte a path has not written, and where it is unknown:
    /// the shared entry byte, or a fresh byte where `clobbered`.
    fn unwritten(&mut self, address: u64, clobbered: Option<Expr>) -> ResultOf<(Expr, Option<Expr>)> {
        let byte = Width::new(8).expect("byte width");
        let Some(clobbered) = clobbered.filter(|&c| !is_false(&self.s, c)) else {
            return Ok((self.entry_byte(address)?, None));
        };
        let fresh = self.fresh(byte)?;
        if self.s.bool_value(clobbered) == Some(true) {
            return Ok((fresh, Some(clobbered)));
        }
        let entry = self.entry_byte(address)?;
        Ok((self.select(clobbered, fresh, entry)?, Some(clobbered)))
    }

    /// The entry value of the fixed RAM byte at `address`, shared by every read.
    fn entry_byte(&mut self, address: u64) -> ResultOf<Expr> {
        if let Some(&byte) = self.entry_memory.get(&address) {
            return Ok(byte);
        }
        let byte = self.fresh(Width::new(8).expect("byte width"))?;
        self.entry_memory.insert(address, byte);
        Ok(byte)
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

    fn guard_stack(&mut self, site: (BlockId, usize), offset: i64, addr: Option<Expr>, reach: &mut Expr) -> ResultOf<()> {
        let lost = Site::Inst(site.0, site.1);
        let Some((sp, room)) = self.stack.as_ref().and_then(|stack| {
            let (sp, _) = stack.entry?;
            Some((sp, stack.signed_bits))
        }) else {
            self.lose(*reach, lost, Cause::Frame);
            return Ok(());
        };
        let Some(addr) = addr else {
            self.lose(*reach, lost, Cause::Frame);
            return Ok(());
        };
        let width = self.s.width(sp);
        if width != self.s.width(addr) || width > 64 {
            self.lose(*reach, lost, Cause::Frame);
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

    /// Constrain completion of every executed load or store, independently of
    /// whether the value flowing through it is in the slice.
    #[allow(clippy::too_many_arguments)]
    fn complete_access(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        arg: &Operand,
        address: Option<Expr>,
        access: Access,
        offset: Option<i64>,
        reach: &mut Expr,
    ) -> ResultOf<()> {
        if !self.check_completion {
            return Ok(());
        }
        if let Some(offset) = offset {
            self.guard_stack(site, offset, address, reach)?;
        }
        let valid = match address {
            Some(address) => memory::valid_ram_access(&mut self.s, address, access),
            None => completion_fact(facts, site.0, arg, self.prefix_of == Some(site.0))
                .filter(|&fact| memory::never_faults(fact, access)).map(|_| self.s.tt()),
        };
        match valid {
            Some(valid) => {
                if offset.is_none() && self.stack_derived(valid) {
                    self.lose(*reach, Site::Inst(site.0, site.1), Cause::StackPointer);
                }
                *reach = self.s.and2(*reach, valid);
            }
            None => self.lose(*reach, Site::Inst(site.0, site.1), Cause::RamAccess),
        }
        Ok(())
    }

    fn optional_operand(&mut self, arg: &Operand) -> ResultOf<Option<Expr>> {
        match self.operand(arg) {
            Ok(word) => Ok(Some(word)),
            Err(Stop::Unsupported) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Records that the projection is inexact where `reach` holds, at `site`.
    fn lose(&mut self, reach: Expr, site: Site, cause: Cause) {
        if is_false(&self.s, reach) {
            return;
        }
        self.uncapped = self.s.or2(self.uncapped, reach);
        self.lost = self.s.or2(self.lost, reach);
        self.losses.push((reach, Loss { site, cause }));
    }

    /// A store under coupled RAM ([`Ram`]), which completes only where ordinary RAM
    /// completes it: a fixed-address store outside the image replaces its bytes; a store
    /// to another encoded address (a private-frame store too: a fixed-address load may
    /// alias the stack) changes every fixed byte its range covers; a store whose address
    /// is not encoded may overwrite any byte. Bytes of an unencoded value are unknown.
    fn ram_store(&mut self, state: &mut State, access: Access, operands: &[Option<Expr>; 2]) -> ResultOf<()> {
        let Some(image) = self.coupled_ram else { return Ok(()) };
        let width = access.width.bits();
        let Some(address) = operands[0].filter(|&address| width.is_multiple_of(8) && self.s.width(address) <= 64) else {
            state.ram.clobber(&mut self.s);
            return Ok(());
        };
        let count = u64::from(width / 8);
        let value = operands.get(1).copied().flatten().filter(|&value| self.s.width(value) == u32::from(width));
        // The stored bytes in address order: little-endian puts the least significant
        // byte first, big-endian last.
        let mut bytes = Vec::with_capacity(usize::from(width / 8));
        for k in 0..count {
            let significance = if access.endian == Endian::Little { k } else { count - 1 - k };
            bytes.push(match value {
                Some(value) => {
                    self.work.charge(8)?;
                    let low = u32::try_from(8 * significance).map_err(|_| Stop::Unsupported)?;
                    self.s.extract(value, low + 7, low)
                }
                None => self.fresh(Width::new(8).expect("byte width"))?,
            });
        }
        let unknown = value.is_none();
        if let Some((base, _)) = self.fixed_span(image, address, access) {
            let unknown = unknown.then(|| self.s.tt());
            // `fixed_span` checked that `base + count - 1` does not overflow.
            for (offset, byte) in (0..count).zip(bytes) {
                state.ram.written.insert(base + offset, (byte, unknown));
            }
            return Ok(());
        }
        let store = Computed { guard: None, address, bytes, unknown };
        let written: Vec<(u64, (Expr, Option<Expr>))> = state.ram.written.iter().map(|(&at, &byte)| (at, byte)).collect();
        for (at, byte) in written {
            let updated = self.apply_store(&store, at, byte)?;
            state.ram.written.insert(at, updated);
        }
        state.ram.computed.push(store);
        self.work.charge(state.ram.computed.len())?;
        Ok(())
    }

    /// The first address and byte count of a fixed-address access of whole bytes that
    /// lies outside the immutable image (which the table model keeps).
    fn fixed_span(&self, image: &ReadOnlyImage<'_>, address: Expr, access: Access) -> Option<(u64, u64)> {
        let base = self.s.bv_value(address).filter(|v| v.width() <= 64).map(sat_smt::BvVal::low_u64)?;
        let width = access.width.bits();
        if !width.is_multiple_of(8) {
            return None;
        }
        let bytes = u64::from(width / 8);
        let last = base.checked_add(bytes - 1)?;
        let overlaps = image.ranges().iter().any(|(start, data)| *start <= last && *start + (data.len() as u64 - 1) >= base);
        (!overlaps).then_some((base, bytes))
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
        if selected || (self.check_completion && matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))) {
            self.remaining_ops.charge(1)?;
        }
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
            Op::Havoc(_) | Op::Observe(_) => return Err(Stop::Unsupported),
            Op::ReadInput(source, _) => {
                // An input callback may write RAM.
                state.ram.clobber(&mut self.s);
                state.array = None;
                self.opaque_results(inst)?;
                let reply = self.values[&inst.results[0].id];
                self.inputs.push((site, *source, reply, *reach,Default::default()));
            }
            Op::ReadMem(access) => {
                let address = if selected || self.check_completion { self.optional_operand(&inst.args[0])? } else { None };
                let offset = self.memory.stack_offset(site);
                self.complete_access(facts, site, &inst.args[0], address, *access, offset, reach)?;
                if selected && !is_false(&self.s, *reach) {
                    self.load(facts, site, inst, *access, address.ok_or(Stop::Unsupported)?, state, reach)?;
                }
            }
            Op::WriteMem(access) => {
                let lost = Site::Inst(site.0, site.1);
                let offset = self.memory.stack_offset(site);
                let address = self.optional_operand(&inst.args[0])?;
                self.complete_access(facts, site, &inst.args[0], address, *access, offset, reach)?;
                if is_false(&self.s, *reach) {
                    return self.check();
                }
                if self.uses_stack(&inst.args[1])
                    || (offset.is_none() && self.uses_stack(&inst.args[0]))
                {
                    self.lose(*reach, lost, Cause::StackPointer);
                }
                let operands = [address, self.optional_operand(&inst.args[1])?];
                if self.memory.store(&mut self.s, &mut state.memory, site, *access, &operands).is_none() {
                    self.lose(*reach, lost, Cause::Store);
                }
                // Every store reaches coupled RAM: a fixed-address load may alias the stack.
                self.ram_store(state, *access, &operands)?;
                if let Some(array) = state.array {
                    // A missing operand is a may-write anywhere, never a no-op.
                    state.array = match operands {
                        [Some(address), Some(value)] if self.s.width(address) <= 64 => {
                            let mut array = array;
                            for i in 0..u32::from(access.width.bits() / 8) {
                                self.work.charge(64)?;
                                let at = self.byte_address(address, i);
                                let shift = 8 * if access.endian == Endian::Little { i } else { u32::from(access.width.bits() / 8) - 1 - i };
                                let byte = self.s.extract(value, shift + 7, shift);
                                array = self.s.store(array, at, byte);
                            }
                            Some(array)
                        }
                        _ => None,
                    };
                }
            }
            Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                state.memory.clear();
                state.ram.clobber(&mut self.s);
                state.array = None;
                self.lose(*reach, Site::Inst(site.0, site.1), Cause::Event);
                self.clobber_regs(state, false)?;
                if selected { self.opaque_results(inst)?; }
            }
            // Even an unused FP op may trap: the path goes on only where it does not.
            Op::Fp(fp) => self.fp(site, inst, *fp, selected, reach)?,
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
            | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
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
    fn fp(&mut self, site: (BlockId, usize), inst: &Inst, fp: FpInst, selected: bool, reach: &mut Expr) -> ResultOf<()> {
        let lost = Site::Inst(site.0, site.1);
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
                Err(error @ (Stop::Limit(_) | Stop::Solver(_) | Stop::Loop)) => return Err(error),
                Err(Stop::Unsupported) => {
                    self.lose(*reach, lost, Cause::Fp);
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
                self.lose(*reach, lost, Cause::Fp);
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
            self.lose(*reach, lost, Cause::StackPointer);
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

    /// Read the selected value; access completion was checked independently.
    #[allow(clippy::too_many_arguments)]
    fn load(
        &mut self,
        facts: &ValueAnalysis,
        site: (BlockId, usize),
        inst: &Inst,
        access: Access,
        address: Expr,
        state: &State,
        reach: &mut Expr,
    ) -> ResultOf<()> {
        let addr = &inst.args[0];
        let lost = Site::Inst(site.0, site.1);
        if self.memory.stack_offset(site).is_none() && self.uses_stack(addr) {
            self.lose(*reach, lost, Cause::StackPointer);
        }
        let addr_fact = self.operand_fact(facts, site.0, addr);
        let addr = address;
        let result = &inst.results[0];
        self.work.charge(usize::from(result.width.bits()))?;
        if self.memory.stack_offset(site).is_none()
            && let Some(word) = self.fixed_ram(lost, addr, access, &state.ram, *reach)?
        {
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
            load if state.array.is_some() && (self.shared_frame || self.memory.stack_offset(site).is_none())
                && self.s.width(addr) <= 64 && !load.as_ref().is_some_and(|l| l.complete) => {
                let array = state.array.expect("checked above");
                let count = u32::from(result.width.bits() / 8);
                let first = self.byte_address(addr, 0);
                let last = self.byte_address(addr, count - 1);
                let mut overlap = self.s.ff();
                for &(base, span) in self.image.ranges() {
                    self.work.charge(64)?;
                    let lo = self.s.bv_u64(base, 64);
                    let hi = self.s.bv_u64(base + (span.len() as u64 - 1), 64);
                    let a = self.s.bvule(first, hi);
                    let b = self.s.bvule(lo, last);
                    let hit = self.s.and2(a, b);
                    overlap = self.s.or2(overlap, hit);
                }
                let mut word = None;
                for j in (0..count).rev() {
                    self.work.charge(64)?;
                    let at = self.byte_address(addr, if access.endian == Endian::Little { j } else { count - 1 - j });
                    let initial = self.s.select(self.initial_array.expect("entry RAM"), at);
                    self.ram_reads.push((at, initial));
                    let byte = self.s.select(array, at);
                    word = Some(word.map_or(byte, |hi| self.s.concat(hi, byte)));
                }
                let word = word.expect("whole bytes");
                // Immutable bytes are never supplied by mutable RAM, even on a
                // partial overlap or a table-budget miss. Overapproximate those
                // reads rather than forwarding an aliasing store into ROM.
                let covered = load.as_ref().filter(|l| !l.capped).map_or(self.s.ff(), |l| l.covered);
                let uncovered = self.s.not(covered);
                let missing = self.s.and2(overlap, uncovered);
                let loss = self.s.and2(*reach, missing);
                if load.as_ref().is_some_and(|l| l.capped) {
                    self.capped = self.s.or2(self.capped, loss);
                    self.lost = self.s.or2(self.lost, loss);
                } else {
                    self.lose(loss, lost, Cause::Load);
                }
                let ram = if is_false(&self.s, missing) { word } else {
                    let unknown = self.fresh(result.width)?;
                    self.s.ite(missing, unknown, word)
                };
                load.filter(|l| !l.capped).map_or(ram, |l| self.s.ite(covered, l.word, ram))
            }
            // Only the table byte budget keeps a read of mapped bytes unmodeled.
            Some(load) if load.capped => {
                let mapped = self.s.and2(*reach, load.covered);
                self.lost = self.s.or2(self.lost, mapped);
                self.capped = self.s.or2(self.capped, mapped);
                let unmapped = self.s.not(load.covered);
                let unmapped = self.s.and2(*reach, unmapped);
                self.lose(unmapped, lost, Cause::Load);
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
                    self.lose(missing, lost, Cause::Load);
                }
                let unknown = self.fresh(result.width)?;
                self.select(load.covered, load.word, unknown)?
            }
            None => {
                if self.memory.stack_offset(site).is_some() {
                    self.lose(*reach, lost, Cause::Frame);
                } else if !self.discovery {
                    self.lose(*reach, lost, Cause::Load);
                }
                self.fresh(result.width)?
            }
        };
        self.values.insert(result.id, word);
        Ok(())
    }

    fn byte_address(&mut self, address: Expr, offset: u32) -> Expr {
        let bits = self.s.width(address);
        let wide = if bits < 64 { self.s.zext(address, 64 - bits) } else { address };
        let offset = self.s.bv_u64(u64::from(offset), 64);
        self.s.bvadd(wide, offset)
    }

    /// Concrete-address ordinary RAM reads under coupled RAM ([`Ram`]) share byte
    /// cells, including across differently sized or ordered accesses: each byte is
    /// [`Self::ram_byte`]; where that is unknown, precision is lost at `site`. ROM
    /// reads keep the usual table model and budget; a partially mapped read is not
    /// modeled as RAM.
    fn fixed_ram(&mut self, site: Site, addr: Expr, access: Access, ram: &Ram, reach: Expr) -> ResultOf<Option<Expr>> {
        let Some(image) = self.coupled_ram else { return Ok(None) };
        let Some((base, bytes)) = self.fixed_span(image, addr, access) else { return Ok(None) };
        let last = base + (bytes - 1);
        // Most significant byte first.
        let address = |i| if access.endian == Endian::Little { last - i } else { base + i };
        let mut word = None;
        let mut unknown = None;
        for i in 0..bytes {
            let at = address(i);
            let (byte, unknown_here) = self.ram_byte(ram, at)?;
            if let Some(here) = unknown_here {
                unknown = Some(unknown.map_or(here, |old| self.s.or2(old, here)));
            }
            word = Some(match word {
                None => byte,
                Some(high) => self.s.concat(high, byte),
            });
        }
        if let Some(unknown) = unknown {
            let lost = self.s.and2(reach, unknown);
            self.lose(lost, site, Cause::OverwrittenRam);
        }
        Ok(word)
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
        registers: &[Expr],
    ) -> ResultOf<Projection<'b>> {
        // Frame metadata doesn't encode the caller's concrete ABI-valid stack
        // pointer domain. Independence from that pointer permits an ABI-valid
        // realization of the modeled private storage, not a witness for an
        // arbitrary observable or tested stack address.
        if target.outputs.iter().any(|arg| self.uses_stack(arg)) {
            let site = target.before.map_or(Site::Term(target.block), |index| Site::Inst(target.block, index));
            self.lose(guard, site, Cause::StackPointer);
        }
        let mut outputs = target.outputs.iter().map(|arg| {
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
        for &(reg, width) in target.register_outputs {
            let word = if is_false(&self.s, guard) {
                self.work.charge(usize::from(width.bits()))?;
                self.s.bv_zero(u32::from(width.bits()))
            } else {
                registers[self.regs[&reg].0]
            };
            if self.stack_derived(word) {
                let site = target.before.map_or(Site::Term(target.block), |index| Site::Inst(target.block, index));
                self.lose(guard, site, Cause::StackPointer);
            }
            outputs.push(word);
        }
        let imprecise = self.s.and2(guard, self.lost);
        let capped = self.s.and2(guard, self.capped);
        let uncapped = self.s.and2(guard, self.uncapped);
        self.check()?;
        let exact = is_false(&self.s, imprecise);
        let inputs = self.inputs;
        let mut query_budget = self.query_budget;
        query_budget.set_table_bytes_left(self.memory.table_bytes_left());
        Ok(Projection { solver: self.s, query_budget, guard, outputs, exact, imprecise, capped, uncapped, entry: self.entry, inputs,
            initial_array: self.initial_array, entry_memory: self.entry_memory, ram_reads: self.ram_reads, losses: self.losses })
    }
}

pub(crate) fn binary_work(op: Binary, width: usize, lane: usize) -> usize {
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
