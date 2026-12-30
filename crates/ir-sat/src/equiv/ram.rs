//! RAM-level translation validation over `sat-smt`.
//!
//! Both functions run on one shared, flat, byte-addressed RAM: 64-bit addresses (the low
//! 64 bits of the address operand, as in `ir-eval`), every byte mapped and plain. Loads and
//! stores are state, not observations; the final RAM is compared instead, so passes that
//! forward, remove or promote memory accesses can be checked. An access that is misaligned
//! or wraps the address space faults, which ends the run and exposes RAM but not registers.
//! Input reads, device events and barriers observe live RAM and remain ordered. Devices
//! and barriers also observe and may replace the register bank. These events do not
//! modify RAM. Read replies match by (ordinal, width), replacement banks by ordinal.
//! Calls follow a side-specific [`RamPlan`] or an explicit conditional external
//! declaration. Architectural notifications observe live RAM and continue without a
//! reply. A trap exit exposes the committed register bank and RAM, even inside a call.
//! Synthetic bailouts and unsupported floating-point traps must be unreachable.
//!
//! Loops are unrolled up to [`RamLimits::max_blocks`] block entries per path. A path cut by
//! a budget makes the check inconclusive (an error), never an equivalence. Counterexamples
//! are replayed concretely in `ir-eval` before they are returned.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use ir_core::{
    ast::{self, Access, BlockId, Bits, Edge, Endian, Function, Op, Operand, RegId, TrapReason, ValueId, Width},
    provenance::Address,
    verify::verify,
};
use ir_eval::{Event, Exit, MachineEnv};
use crate::receipt::{self, AbstractCountermodel, AbstractReason, Answer, BoundaryHost, CallOccurrence, ExternalTransition, EquationProof, RamActivation, RamPlan, Refusal, environment::Responses};
use sat_smt::{Config, ForwardConfig, Model, SolveResult, Solver, Term, Terms, VisibleDiffFormula};

use super::ObservationKind;
use crate::frontier::{Depths, Frontier, back_edge, rpo_ranks};
use crate::word::{self, is_set};
use crate::compare::{Fault, Projection, ProjectionHost, ProjectionTelemetry, RamError, RamFailure, RomPool, SegmentWork, Side};

pub(crate) mod relational;

/// The callee-private stack frame `[sp - frame, sp)` below the entry stack pointer, as in
/// `ir_analysis::view::PRIVATE_STACK_CONTRACT`: its bytes are not visible at exit or to
/// hosts, and a completed access whose address does not depend on the entry stack pointer
/// never touches it. Dependence is tracked through terms, treating host reads and device
/// register responses as potentially stack-dependent. After a branch on such a term,
/// which blocks ran, and so any value, may depend on the stack pointer, and such a
/// difference is only reported when it does not need those later accesses inside the
/// frame (otherwise the check is inconclusive). The stack-pointer register is at most
/// 64 bits wide, and its entry value is assumed aligned and at least `frame` (no
/// wrap-around).
#[derive(Clone, Copy, Debug)]
pub struct PrivateStack {
    pub sp: RegId,
    pub frame: u64,
    /// Assumed alignment of the entry stack pointer (a power of two).
    pub alignment: u64,
}

#[derive(Clone, Debug, Default)]
pub struct RamContract<'a> {
    pub private_stack: Option<PrivateStack>,
    /// Plans own the original subjects. No address-only lookup across sides.
    pub calls: [Option<&'a RamPlan>; 2],
}

/// Most frame bytes an opaque call keeps.
const MAX_KEPT_FRAME: u64 = 1 << 16;

#[derive(Clone, Copy, Debug)]
pub struct RamLimits {
    /// Block entries along one path (loop unrolling bound).
    pub max_blocks: usize,
    /// Explored paths per function.
    pub max_states: usize,
    pub max_ticks: u64,
    pub max_gates: u64,
}

impl Default for RamLimits {
    fn default() -> Self {
        Self { max_blocks: 256, max_states: 4096, max_ticks: 500_000_000, max_gates: 5_000_000 }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RamExit {
    Return(Vec<Bits>),
    IndirectJump(Address),
    Trap(TrapReason),
    Fault,
}

/// What a host observes of one run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RamOutcome {
    pub exit: RamExit,
    /// Final register bank; empty after a fault.
    pub registers: BTreeMap<RegId, Bits>,
    /// Ordered non-memory events with their written value, if any.
    pub events: Vec<(ObservationKind, Option<Bits>)>,
    /// State observed by input reads, device events and barriers, keyed by event ordinal.
    pub host_state: BTreeMap<usize, RamHostState>,
    /// Final bytes, outside the private frame, at every address either run touched.
    pub memory: BTreeMap<u64, u8>,
}

/// What a non-call host event sees just before its response is applied.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RamHostState {
    /// The pre-event register bank for devices and barriers; empty for input reads.
    pub registers: BTreeMap<RegId, Bits>,
    /// RAM outside the private frame at the event, at every address either run touched.
    pub memory: BTreeMap<u64, u8>,
}

#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct RamCounterexample {
    /// Per-side stack pointers and original return tokens for typed I/O runs.
    pub io_placement: Option<crate::compare::IoPlacement>,
    /// Values in function parameter order, shared by both runs.
    pub inputs: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    /// Initial RAM: these bytes, and `default_byte` everywhere else.
    pub memory: BTreeMap<u64, u8>,
    pub default_byte: u8,
    /// Host read values by event ordinal and width.
    pub host_reads: BTreeMap<(usize, Width), Bits>,
    /// Register replacements from devices and barriers, keyed by event ordinal.
    pub host_registers: BTreeMap<usize, BTreeMap<RegId, Bits>>,
    pub left: RamOutcome,
    pub right: RamOutcome,
    /// Concrete exit sites in the original functions, not a specialized CFG.
    /// Memory faults interrupt the instruction and have no terminal transfer.
    pub exit_sites: [Option<ir_core::provenance::Site>; 2],
}

/// Returns `None` when every input yields the same observations on both sides, or a
/// concretely replayed difference. Parameter and return widths must match, and both
/// functions must agree on the widths of the registers they mention.
pub fn verify_ram_equivalence(
    left: &Function,
    right: &Function,
    contract: &RamContract,
    limits: RamLimits,
) -> Result<Option<RamCounterexample>, String> {
    if contract.calls.iter().flatten().any(|plan| plan.lift_policy().default_mxcsr) {
        return Err("default MXCSR requires a conditional RAM proof".into());
    }
    let Some((engine, model)) = solve_ram(left,right,contract,limits,None)? else { return Ok(None) };
    let (witness, _) = engine.witness(&model,[left,right],contract.calls,limits,None)?;
    if witness.left == witness.right { return Err("RAM equivalence model did not replay as a difference".into()); }
    Ok(Some(witness))
}

/// A declaration authorizes only a conditional proof. Even a perfectly
/// consistent synthetic response sequence is not original machine execution.
pub fn verify_ram_conditional(left: &Function, right: &Function, contract: &RamContract,
    limits: RamLimits, external: &ExternalTransition) -> Result<Answer<EquationProof>,String> {
    let premise = receipt::environment::external_premise(external).map_err(|e|e.to_string())?;
    let result = solve_ram(left,right,contract,limits,Some(external))?;
    let mut query = b"direct-ram".to_vec();
    for (f,plan) in [left,right].into_iter().zip(contract.calls) {
        query.extend(receipt::ir_key(f).bytes());
        query.push(u8::from(plan.is_some()));
        if let Some(plan) = plan { query.extend(plan.bodies.subject().bytes()); }
    }
    if let Some(stack) = contract.private_stack {
        query.extend(stack.sp.0.to_le_bytes());
        query.extend(stack.frame.to_le_bytes());
        query.extend(stack.alignment.to_le_bytes());
    }
    let mut premises = BTreeSet::from([premise]);
    if contract.calls.iter().flatten().any(|plan| plan.lift_policy().default_mxcsr) {
        premises.insert(receipt::PremiseId::default_mxcsr());
    }
    let (_,claim) = receipt::equation_keys(&query, &premises.iter().map(|p| p.key()).collect::<Vec<_>>());
    let Some((engine,model)) = result else {
        return Ok(Answer::Proved(EquationProof::checked(claim, Vec::new(), premises, None)));
    };
    let ram = receipt::RamAssignments::decode(&engine.s,&model,&engine.params,&engine.initial,engine.memory,&engine.responses)?;
    let mut reasons = BTreeSet::from([AbstractReason::OpaqueExternal]);
    if ram.initial.default_byte.is_none() || ram.external.values().any(|r| r.memory.as_ref().is_some_and(|m| m.default_byte.is_none())) {
        reasons.insert(AbstractReason::IncompleteState);
    }
    let assignments = ram.initial.params.iter().chain(ram.initial.registers.values())
        .chain(ram.external.values().flat_map(|r|r.registers.values())).enumerate()
        .map(|(i,v)|(i as u32,v.clone())).collect();
    Ok(Answer::Abstract(AbstractCountermodel { claim, reasons, assignments, ram: Some(Box::new(ram)) }))
}

fn solve_ram<'a>(left: &Function, right: &Function, contract: &RamContract, limits: RamLimits,
    external: Option<&'a ExternalTransition>) -> Result<Option<(Engine<'a>,Model)>,String> {
    verify(left).map_err(|e| format!("left: {e}"))?;
    verify(right).map_err(|e| format!("right: {e}"))?;
    if left.params.iter().map(|p| p.width).ne(right.params.iter().map(|p| p.width)) {
        return Err("function parameter widths differ".into());
    }
    if left.returns != right.returns {
        return Err("function return widths differ".into());
    }
    let mut bank = relational::register_widths([left,right])?;
    plan_registers([left,right],contract.calls,[receipt::RamHost::Direct(contract.private_stack);2],&mut bank)?;
    if let Some(stack) = contract.private_stack {
        if !stack.alignment.is_power_of_two() {
            return Err("stack alignment must be a power of two".into());
        }
        bank.entry(stack.sp).or_insert(Width::B32);
    }
    let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..Config::default() };
    let mut engine = Engine::new(Solver::with_config(config), left, &bank, contract.private_stack)?;
    engine.external = external;
    let sides = [
        engine.segment(left, limits, None, None, None, contract.calls[0])?,
        { engine.run_id = 1; engine.segment(right, limits, None, None, None, contract.calls[1])? },
    ];
    let [l, r] = &sides;
    let s = &mut engine.s;
    let covered = s.and2(l.covered, r.covered);
    let incomplete = s.not(covered);
    let different = engine_difference(s, l, r, engine.window, unequal);
    let miter = s.or2(incomplete, different);
    s.assert(engine.domain);
    s.assert(miter);
    // A difference with the later accesses kept out of the frame as well holds under the
    // contract; without one, only the weaker assumption proves equivalence.
    let model = match s.check_sat_assuming(&[engine.relaxed]) {
        SolveResult::Sat(model) => model,
        SolveResult::Unknown(reason) => return Err(format!("RAM equivalence inconclusive: {reason}")),
        SolveResult::Unsat(_) if s.bool_value(engine.relaxed) == Some(true) => return Ok(None),
        SolveResult::Unsat(_) => match s.check_sat() {
            SolveResult::Unsat(_) => return Ok(None),
            SolveResult::Unknown(reason) => return Err(format!("RAM equivalence inconclusive: {reason}")),
            SolveResult::Sat(_) => {
                return Err("RAM equivalence inconclusive: every difference needs an access after a branch on \
                    the stack pointer to touch the private frame"
                    .into());
            }
        },
    };
    let terms: &Terms = s;
    let holds = |t: Term| model.eval_bool(terms, t) == Some(true);
    if holds(l.clipped) || holds(r.clipped) {
        return Err("RAM equivalence incomplete: block or path-state budget exhausted".into());
    }
    Ok(Some((engine,model)))
}

fn plan_registers(fs: [&Function;2], plans: [Option<&RamPlan>;2], hosts: [receipt::RamHost<'_>;2], bank: &mut BTreeMap<RegId,Width>) -> Result<(),String> {
    for ((f,plan),host) in fs.into_iter().zip(plans).zip(hosts) {
        let Some(plan) = plan else { continue };
        plan.validate(f,host)?;
        for child in plan.functions() { registers(child,bank)?; }
        for (r,w) in plan.boundary_registers() {
            if bank.insert(r,w).is_some_and(|prior|prior!=w) { return Err("contract: inconsistent boundary register".into()); }
        }
    }
    Ok(())
}

fn registers(f: &Function, bank: &mut BTreeMap<RegId, Width>) -> Result<(), String> {
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op
            && bank.insert(id, width).is_some_and(|prior| prior != width)
        {
            return Err(format!("functions disagree on the width of register {}", id.0));
        }
    }
    Ok(())
}

/// The low `bits` bits of `t`, zero-extended if narrower.
fn low(s: &mut Terms, t: Term, bits: u32) -> Term {
    let w = s.width(t);
    if w > bits { s.extract(t, bits - 1, 0) } else { s.zext(t, bits - w) }
}

fn is_false(s: &Terms, t: Term) -> bool {
    s.bool_value(t) == Some(false)
}

const SOLVER_TERM_BUDGET: &str = "solver term budget exhausted";
const BYTE_STORE_BUDGET: &str = "RAM equivalence inconclusive: byte-store term budget exhausted";

fn reserve_byte_stores(s: &Solver, count: u64) -> Result<(), RamError> {
    // Reserve room for the four ordinary construction steps per byte: the byte
    // value, offset, address arithmetic, and array store. Rewrites can use more
    // terms; each lowering loop also stops as soon as the store is over its limit.
    let remaining = s.config().term_limit.saturating_sub(s.len() as u64);
    if count * 4 > remaining {
        return Err(RamFailure::SolverBudget.error(BYTE_STORE_BUDGET));
    }
    Ok(())
}

/// Zero-extends the narrower of two words to the wider width.
fn widen(s: &mut Terms, a: Term, b: Term) -> (Term, Term) {
    let (wa, wb) = (s.width(a), s.width(b));
    let width = wa.max(wb);
    (s.zext(a, width - wa), s.zext(b, width - wb))
}

fn unequal(s: &mut Terms, a: Term, b: Term) -> Term {
    let (a, b) = widen(s, a, b);
    let equal = s.eq(a, b);
    s.not(equal)
}

fn merge(s: &mut Terms, path: Term, out: &mut Term, value: Term) {
    if *out != value {
        let (value, old) = if s.sort(value).is_array() { (value, *out) } else { widen(s, value, *out) };
        *out = s.ite(path, value, old);
    }
}

struct Suspended {
    call: RamActivation,
    values: HashMap<ValueId,Term>,
    parent: Option<Rc<Suspended>>,
    depth: usize,
}

#[derive(Clone)]
struct State {
    path: Term,
    frame: Option<Rc<Suspended>>,
    draws: usize,
    values: HashMap<ValueId, Term>,
    registers: BTreeMap<RegId, Term>,
    memory: Term,
    /// Ordered host events.
    events: Vec<Observed>,
    /// Whether this path took a branch whose condition depends on the entry stack
    /// pointer (see `PrivateStack`).
    sp_branched: bool,
}

impl State {
    fn operand(&self, s: &mut Terms, op: &Operand) -> Term {
        match op {
            Operand::Imm(bits) => word::constant(s, bits),
            Operand::Value(id) => self.values[id],
        }
    }

    fn can_join(&self, other: &Self) -> bool {
        self.events.len() == other.events.len() && self.draws == other.draws
            && self.registers.keys().eq(other.registers.keys())
    }

    /// Folds in `other`, which reached the same point along a disjoint path with as many
    /// events: each differing term becomes `ite(other.path, theirs, ours)`. Values
    /// defined on only one side are dropped; verified SSA makes every value used later
    /// dominate the join. The caller has checked the register domains agree.
    fn join(&mut self, s: &mut Terms, other: State) {
        let path = other.path;
        self.values.retain(|id, _| other.values.contains_key(id));
        let mut ids: Vec<ValueId> = self.values.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            if let Some(ours) = self.values.get_mut(&id) {
                merge(s, path, ours, other.values[&id]);
            }
        }
        for (id, ours) in &mut self.registers {
            merge(s, path, ours, other.registers[id]);
        }
        merge(s, path, &mut self.memory, other.memory);
        for (ours, theirs) in self.events.iter_mut().zip(other.events) {
            ours.merge(s, path, theirs);
        }
        self.path = s.or2(self.path, other.path);
    }
}

/// One ordered host event: its tag, its values (including any observed registers,
/// as separate words) and live RAM. A missing value counts as a zero bit.
#[derive(Clone)]
struct Observed {
    tag: Term,
    // Zero for a hidden non-trap, otherwise the nonzero notification tag.
    // Keep the host ordinal even under the return-only projection.
    notification: Term,
    values: Vec<Term>,
    ram: Term,
}

impl Observed {
    /// Folds in `other`, from the disjoint `path` (see [`merge`]).
    fn merge(&mut self, s: &mut Terms, path: Term, other: Observed) {
        merge(s, path, &mut self.tag, other.tag);
        merge(s, path, &mut self.notification, other.notification);
        let zero = s.bv_zero(1);
        self.values.resize(self.values.len().max(other.values.len()), zero);
        for (k, ours) in self.values.iter_mut().enumerate() {
            merge(s, path, ours, other.values.get(k).copied().unwrap_or(zero));
        }
        merge(s, path, &mut self.ram, other.ram);
    }

    fn values_differ(&self, s: &mut Terms, other: &Observed) -> Term {
        let zero = s.bv_zero(1);
        let differ: Vec<Term> = (0..self.values.len().max(other.values.len())).map(|k| {
            let (ours, theirs) = (self.values.get(k).copied().unwrap_or(zero), other.values.get(k).copied().unwrap_or(zero));
            unequal(s, ours, theirs)
        }).collect();
        s.or(&differ)
    }
}

/// The normal memory contract: input reads preserve registers, devices and barriers
/// observe and may replace them. Opaque calls use their own explicit contract.
fn host_clobbers(kind: ObservationKind) -> bool {
    matches!(kind, ObservationKind::DeviceRead(..) | ObservationKind::DeviceWrite(..) | ObservationKind::Barrier(_))
}

/// Which terms may depend on the entry stack pointer, memoized (see `PrivateStack`).
struct SpDeps {
    sp: Term,
    memo: HashMap<Term, bool>,
}

impl SpDeps {
    fn derived(&mut self, s: &Terms, t: Term) -> bool {
        let mut stack = vec![t];
        while let Some(&x) = stack.last() {
            if self.memo.contains_key(&x) {
                stack.pop();
                continue;
            }
            if x == self.sp {
                self.memo.insert(x, true);
                stack.pop();
                continue;
            }
            let args = s.args(x);
            let pending: Vec<Term> = args.iter().copied().filter(|a| !self.memo.contains_key(a)).collect();
            if pending.is_empty() {
                let derived = args.iter().any(|a| self.memo[a]);
                self.memo.insert(x, derived);
                stack.pop();
            } else {
                stack.extend(pending);
            }
        }
        self.memo[&t]
    }
}

struct Cursor {
    state: State,
    block: usize,
    /// Block entries along each path the state stands for.
    depths: Depths,
    epoch: usize,
    /// Root-header crossings remaining before joining into `summary.cut`
    /// (`0` when running without a relational cut).
    cuts_remaining: usize,
    /// True only for the initial cursor starting at a resumed loop header.
    entering: bool,
}

/// `(epoch, rank, Reverse(cuts_remaining), events, draws)`: see [`crate::frontier`].
/// Higher remaining quotas drain first so phases never merge.
type Key = (usize, usize, std::cmp::Reverse<usize>, usize, usize);

struct Paths {
    frontier: Frontier<Key, Cursor>,
    rank: Vec<usize>,
    clipped: Term,
    max_blocks: usize,
    remaining: usize,
    /// Whether states at the same point merge. Not under a private stack: which accesses
    /// the contract keeps out of the frame is read off each path's own address terms,
    /// and merged terms do not fold the way each path's terms do (a merged
    /// `ite(c, sp, sp + 8) - sp` mentions the stack pointer, `sp - sp` does not).
    merge: bool,
}

impl Paths {
    /// Follows `edge` out of block `from` (in `epoch`, with the block counts `depths`),
    /// one more block entry on each path, and queues the state.
    fn enter(
        &mut self,
        s: &mut Terms,
        f: &Function,
        (from, epoch, mut depths): (usize, usize, Depths),
        mut state: State,
        edge: &Edge,
        cuts_remaining: usize,
    ) {
        if is_false(s, state.path) {
            return;
        }
        let block = edge.block.0 as usize;
        // Evaluate all incoming values before replacing any parameter (including loop phis).
        let args: Vec<_> = edge.args.iter().map(|arg| state.operand(s, arg)).collect();
        state.values.extend(f.blocks[block].params.iter().map(|p| p.id).zip(args));
        let epoch = epoch + usize::from(state.frame.is_none() && back_edge(&self.rank, from, block));
        depths.step();
        self.push(s, Cursor { state, depths, block, epoch, cuts_remaining, entering: false });
    }

    /// Queues `cursor`, merged into a waiting state at the same point if allowed and
    /// possible; the part of its path over the block budget is clipped first.
    fn push(&mut self, s: &mut Terms, mut cursor: Cursor) {
        if !cursor.depths.clip(s, self.max_blocks, &mut cursor.state.path, &mut self.clipped) {
            return;
        }
        let nested = cursor.state.frame.is_some();
        // Never join an incoming root cursor with a suspended invocation.
        let rank = if nested { usize::MAX } else { self.rank[cursor.block] };
        let key = (
            cursor.epoch,
            rank,
            std::cmp::Reverse(cursor.cuts_remaining),
            cursor.state.events.len(),
            cursor.state.draws,
        );
        if nested || !self.merge {
            self.frontier.push_unmerged(key, cursor);
            return;
        }
        self.frontier.insert(key, cursor, |queued, cursor| {
            if !queued.state.can_join(&cursor.state) {
                return Some(cursor);
            }
            let (ours, theirs) = (queued.state.path, cursor.state.path);
            queued.state.join(s, cursor.state);
            queued.depths.join(s, ours, theirs, cursor.depths);
            None
        });
    }

    fn resume(
        &mut self,
        s: &mut Terms,
        root: &Function,
        plan: &RamPlan,
        (epoch, depths): (usize, Depths),
        mut state: State,
        cuts_remaining: usize,
    ) {
        let frame = state.frame.take().expect("callee activation");
        let from = frame.call.block.0 as usize;
        let caller = frame.parent.as_ref().map_or(root, |parent|plan.function(&parent.call));
        let ast::Term::Call { continuation,.. } = &caller.blocks[from].term else { unreachable!("bound call") };
        match Rc::try_unwrap(frame) {
            Ok(frame) => { state.values = frame.values; state.frame = frame.parent; }
            Err(frame) => { state.values.clone_from(&frame.values); state.frame.clone_from(&frame.parent); }
        }
        self.enter(s, caller, (from, epoch, depths), state, continuation, cuts_remaining);
    }

    /// The next state to expand; past the state budget, waiting states are clipped.
    fn pop(&mut self, s: &mut Terms) -> Option<Cursor> {
        while let Some(cursor) = self.frontier.pop() {
            if self.remaining == 0 {
                self.clipped = s.or2(self.clipped, cursor.state.path);
                continue;
            }
            self.remaining -= 1;
            return Some(cursor);
        }
        None
    }
}

/// One side's exits merged over all paths.
#[derive(Clone)]
struct Summary {
    /// States stopped at a relational cut, separate from terminal observations.
    cut: Option<State>,
    covered: Term,
    clipped: Term,
    /// RETURN, JUMP, FAULT or TRAP. The latter three carry exit details below.
    kind: Term,
    returns: Vec<Term>,
    context: Term,
    target: Term,
    registers: Vec<Term>,
    memory: Term,
    /// Per event index: the paths with that event, and the event.
    events: Vec<(Term, Observed)>,
}

const RETURN: u64 = 0;
const JUMP: u64 = 1;
const FAULT: u64 = 2;
const TRAP: u64 = 3;

struct Engine<'a> {
    s: Solver,
    roms: RomPool<'a>,
    /// Optional second cut and shared input-byte abstraction for a ranked stream.
    stream: Option<relational::StreamFrontier>,
    io: Option<[relational::io::Layout; 2]>,
    /// `Some` generalizes common read-only bytes. Only canonical contracts
    /// need an image-avoiding witness; otherwise this stays true. Never a
    /// proof premise.
    outside_image: Option<Term>,
    params: Vec<Term>,
    initial: BTreeMap<RegId, Term>,
    memory: Term,
    responses: Responses,
    tags: HashMap<ObservationKind, u64>,
    domain: Term,
    canonical_48: bool,
    /// Frame exclusions of accesses after a branch on the entry stack pointer: assumed
    /// only while looking for a difference (see `PrivateStack`).
    relaxed: Term,
    /// `(low, size)` of the private frame over 64-bit addresses, with the entry SP.
    window: Option<(Term, u64, Term)>,
    /// Present with `window`.
    deps: Option<SpDeps>,
    /// The stack-pointer register of a private stack.
    sp_reg: Option<RegId>,
    external: Option<&'a ExternalTransition>,
    run_id: usize,
    force_original: bool,
    projections: ProjectionTelemetry,
}

impl<'a> Engine<'a> {
    fn new(s: Solver, left: &Function, bank: &BTreeMap<RegId, Width>, stack: Option<PrivateStack>) -> Result<Self, String> {
        Self::new_with_residue(s, left, bank, stack, 0)
    }

    fn new_with_residue(mut s: Solver, left: &Function, bank: &BTreeMap<RegId, Width>, stack: Option<PrivateStack>, stack_residue: u64) -> Result<Self, String> {
        let params = left.params.iter().enumerate()
            .map(|(i, p)| s.declare_bv(&format!("arg{i}"), u32::from(p.width.bits()))).collect();
        let initial: BTreeMap<RegId, Term> = bank.iter()
            .map(|(&id, w)| (id, s.declare_bv(&format!("r{}", id.0), u32::from(w.bits())))).collect();
        let memory = s.declare_array("ram", 64, 8);
        let mut domain = s.tt();
        let window = match stack {
            None => None,
            Some(stack) => {
                let sp = initial[&stack.sp];
                let width = s.width(sp);
                if width > 64 {
                    return Err("private stack pointer wider than 64 bits".into());
                }
                if width < 64 && stack.frame >> width != 0 {
                    return Err("private frame larger than the stack pointer's address space".into());
                }
                // The frame lies below the entry stack pointer without wrapping around.
                if stack_residue >= stack.alignment {
                    return Err("entry stack residue must be strictly less than alignment".into());
                }
                let aligned = if stack_residue == 0 {
                    s.aligned(sp, stack.alignment)
                } else {
                    let sp64 = low(&mut s, sp, 64);
                    let modulus = s.bv_u64(stack.alignment, 64);
                    let rem = s.bvurem(sp64, modulus);
                    let want = s.bv_u64(stack_residue, 64);
                    s.eq(rem, want)
                };
                let frame = s.bv_u64(stack.frame, width);
                let room = s.bvuge(sp, frame);
                domain = s.and2(aligned, room);
                let sp64 = low(&mut s, sp, 64);
                let size = s.bv_u64(stack.frame, 64);
                let lo = s.bvsub(sp64, size);
                Some((lo, stack.frame, sp))
            }
        };
        Ok(Self {
            relaxed: s.tt(), s, params, initial, memory, responses: Responses::default(), tags: HashMap::new(), domain, window,
            canonical_48: false, roms: RomPool::default(), outside_image: None, stream: None, io: None,
            deps: window.map(|(_, _, sp)| SpDeps { sp, memo: HashMap::new() }),
            sp_reg: stack.map(|stack| stack.sp),
            external: None, run_id: 0,
            force_original: false, projections: ProjectionTelemetry::default(),
        })
    }

    fn tag(&mut self, kind: ObservationKind) -> Term {
        let next = self.tags.len() as u64 + 1;
        let tag = *self.tags.entry(kind).or_insert(next);
        self.s.bv_u64(tag, 64)
    }

    fn read_value(&mut self, ordinal: usize, width: Width) -> Term {
        let value = self.responses.read(&mut self.s,ordinal,width);
        if let Some(deps) = &mut self.deps { deps.memo.insert(value,true); }
        value
    }

    fn host_event(&mut self, state: &mut State, kind: ObservationKind, value: Option<Term>) {
        let tag = self.tag(kind);
        let clobber = host_clobbers(kind);
        let mut values = Vec::with_capacity(usize::from(value.is_some()) + if clobber { state.registers.len() } else { 0 });
        values.extend(value);
        if clobber {
            let ordinal = state.events.len();
            let replacements = self.responses.replace(&mut self.s,ordinal,&self.initial);
            if let Some(deps) = &mut self.deps {
                deps.memo.extend(replacements.values().map(|&v|(v,true)));
            }
            for (id, register) in &mut state.registers {
                values.push(std::mem::replace(register, replacements[id]));
            }
        }
        let notification = if matches!(kind, ObservationKind::Trap(_)) { tag } else { self.s.bv_zero(64) };
        state.events.push(Observed { tag, notification, values, ram: state.memory });
    }

    fn external_call(&mut self, state: &mut State, context: Term, target: Term, external: &ExternalTransition) -> Result<bool, RamError> {
        let kept = match self.frame_at_call(state) {
            Ok(kept) => kept,
            Err(what) => {
                self.unreachable_or(state.path, RamFailure::Unsupported, &what)?;
                return Ok(false);
            }
        };
        let s = &mut self.s;
        let context = low(s, context, 32);
        let target = low(s, target, 64);
        let mut values = vec![context, target];
        for id in &external.arguments {
            values.push(*state.registers.get(id).ok_or("external argument lacks a register width")?);
        }
        let tag = self.tag(ObservationKind::Call);
        state.events.push(Observed { tag, notification: self.s.bv_zero(64), values, ram: state.memory });
        let s = &mut self.s;
        let mut ram = self.responses.transition(s,external,self.run_id,state.draws,&mut state.registers,state.memory);
        state.draws += 1;
        if let Some(deps) = &mut self.deps {
            // A response can depend on the request, including the entry SP.
            for (&id, &value) in &state.registers {
                if external.effects.registers.effect(id) != receipt::RegisterEffect::Preserve {
                    deps.memo.insert(value,true);
                }
            }
            if ram != state.memory { deps.memo.insert(ram,true); }
        }
        if let Some((kept, entry)) = kept && ram != state.memory {
            reserve_byte_stores(s, kept)?;
            for k in 1..=kept {
                let offset = s.bv_u64(k, 64);
                let at = s.bvsub(entry, offset);
                let byte = s.select(state.memory, at);
                ram = s.store(ram, at, byte);
                if s.over_limit() {
                    return Err(RamFailure::SolverBudget.error(BYTE_STORE_BUDGET));
                }
            }
        }
        state.memory = ram;
        Ok(true)
    }

    /// The frame bytes still allocated at an opaque call, `[sp, entry sp)`, as their count
    /// and the 64-bit entry stack pointer; `None` without a private stack.
    fn frame_at_call(&mut self, state: &State) -> Result<Option<(u64, Term)>, String> {
        let (Some((_, size, entry)), Some(sp)) = (self.window, self.sp_reg) else { return Ok(None) };
        let s = &mut self.s;
        let width = s.width(entry);
        let depth = s.bvsub(entry, state.registers[&sp]);
        let depth = s.bv_value(depth).and_then(|d| d.to_u64())
            .ok_or("RAM equivalence: an opaque call with the stack pointer at no constant offset from entry")?;
        let kept = kept_frame(depth, width, size)
            .ok_or("RAM equivalence: an opaque call with the stack pointer outside the private frame")?;
        if kept > MAX_KEPT_FRAME {
            return Err(format!("RAM equivalence: an opaque call keeps {kept} frame bytes (at most {MAX_KEPT_FRAME})"));
        }
        Ok(Some((kept, low(s, entry, 64))))
    }

    /// Drops a path that reaches an operation outside the model when no input takes it
    /// (a path condition need not fold to false where none does: merged states, or arms
    /// excluded only by the contract's domain); otherwise reports `what`.
    fn unreachable_or(&mut self, path: Term, failure: RamFailure, what: &str) -> Result<(), RamError> {
        if self.s.over_limit() { return Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)); }
        let budget = self.stream.as_ref().map(|stream| stream.budget).unwrap_or_default();
        match budget.check(&mut self.s, &[self.domain, path]) {
            SolveResult::Unsat(_) => Ok(()),
            SolveResult::Sat(_) => Err(failure.error(what)),
            SolveResult::Unknown(reason) => Err(RamFailure::solver(&reason).error(format!(
                "RAM equivalence inconclusive: {reason}, deciding whether a path reaches this: {what}"))),
        }
    }

    /// A transfer of `count` bytes at 64-bit `address`. Returns the fault condition.
    /// `branched`: the path took a branch on the entry stack pointer (see `PrivateStack`).
    fn access(&mut self, path: Term, address: Term, raw: Term, branched: bool, access: Access) -> Result<Term, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(format!("unsupported memory access {access:?}"));
        }
        let count = u64::from(access.width.bits() / 8);
        let s = &mut self.s;
        // Check the last legal *start* at address width. Widening the add
        // to 65 bits loses the numeric domain, introducing a spurious fault
        // arm around even a proved bounded, aligned table lookup.
        let domain = s.domain(address).copied();
        let align = u64::from(access.align);
        let aligned = if domain.is_some_and(|d| d.zeros & (align - 1) == align - 1) {
            s.tt()
        } else {
            s.aligned(address, align)
        };
        let limit = u64::MAX - (count - 1);
        let wraps = if count == 1 || domain.is_some_and(|d| d.hi <= limit) {
            s.ff()
        } else {
            let last_start = s.bv_u64(limit, 64);
            s.bvult(last_start, address)
        };
        if self.canonical_48 {
            let offset = s.bv_u64(count - 1, 64);
            let last = s.bvadd(address, offset);
            let valid = canonical_interval(s, address, last);
            // Wrapping is an observable fault, not an excluded input.
            let valid = s.or2(wraps, valid);
            let premise = s.implies(path, valid);
            self.domain = s.and2(self.domain, premise);
        }
        let misaligned = s.not(aligned);
        let fault = s.or2(misaligned, wraps);
        // An empty frame has nothing to keep other accesses out of.
        if let Some((lo, size, _)) = self.window
            && size != 0
            && self.deps.as_mut().is_some_and(|deps| !deps.derived(&self.s, raw))
        {
            // Contract: this access stays outside the private frame.
            let s = &mut self.s;
            let into = s.bvsub(address, lo);
            let size_t = s.bv_u64(size, 64);
            let starts_inside = s.bvult(into, size_t);
            let before = s.bvsub(lo, address);
            let count_t = s.bv_u64(count, 64);
            let reaches = s.bvult(before, count_t);
            let overlaps = s.or2(starts_inside, reaches);
            let outside = s.not(overlaps);
            // Only an access that completes touches memory; a faulting one stops first.
            let completes = s.not(fault);
            let active = s.and2(path, completes);
            let assumed = s.implies(active, outside);
            if branched {
                self.relaxed = s.and2(self.relaxed, assumed);
            } else {
                self.domain = s.and2(self.domain, assumed);
            }
        }
        Ok(fault)
    }

    fn segment(&mut self, f: &Function, limits: RamLimits, cut: Option<(usize, usize)>, resume: Option<State>,
        comparison: Option<&'a Side<'a>>, plan: Option<&RamPlan>,
    ) -> Result<Summary, RamError> {
        let (header, stride) = match cut {
            Some((header, stride)) => {
                debug_assert!(stride >= 1);
                (Some(header), stride)
            }
            None => (None, 0),
        };
        let s = &mut self.s;
        let none = s.ff();
        let zero2 = s.bv_u64(RETURN, 2);
        let mut summary = Summary {
            cut: None,
            covered: none, clipped: none, kind: zero2, returns: Vec::new(), context: s.bv_zero(32), target: s.bv_zero(64),
            registers: self.initial.values().copied().collect(), memory: self.memory, events: Vec::new(),
        };
        let entering = resume.is_some();
        let first = if entering { header.expect("resume at cut") } else { 0 };
        let mut start = resume.unwrap_or_else(|| State {
            path: s.tt(), registers: self.initial.clone(), memory: self.memory, events: Vec::new(), sp_branched: false,
            draws: 0, frame: None,
            values: f.params.iter().map(|p| p.id).zip(self.params.iter().copied()).collect(),
        });
        let io_entry = self.io.map(|pair| pair[self.run_id]);
        if !entering && let Some(layout) = io_entry {
            start.registers.insert(layout.domain.stack_pointer(), layout.sp);
        }
        let mut paths = Paths {
            frontier: Frontier::new(), rank: rpo_ranks(f), clipped: none, max_blocks: limits.max_blocks,
            remaining: limits.max_states, merge: self.deps.is_none(),
        };
        let depths = Depths::new(s, 1);
        paths.push(s, Cursor { state: start, block: first, depths, epoch: 0, cuts_remaining: stride, entering });
        let mut work = SegmentWork::default();
        let root = f;
        'path: while let Some(Cursor { mut state, block, mut depths, epoch, mut cuts_remaining, entering }) = paths.pop(&mut self.s) {
            let f = state.frame.as_ref().map_or(root,|frame|plan.expect("bound callee").function(&frame.call));
            if state.frame.is_none() && !entering {
                let frontier = if header == Some(block) {
                    if cuts_remaining > 1 {
                        cuts_remaining -= 1;
                        None
                    } else {
                        Some(&mut summary.cut)
                    }
                } else {
                    self.stream.as_mut().and_then(|stream| stream.frontier(block))
                };
                if let Some(slot) = frontier {
                    if let Some(cut) = slot {
                        if !cut.can_join(&state) {
                            return Err("non-lockstep paths to cut".into());
                        }
                        cut.join(&mut self.s, state);
                    } else {
                        *slot = Some(state);
                    }
                    continue;
                }
            }
            let body = &f.blocks[block];
            if comparison.is_some() {
                if self.s.over_limit() { return Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)); }
                work.charge(body.insts.len() + state.events.len() + state.values.len() + state.registers.len())?;
            }
            for inst in &body.insts {
                let s = &mut self.s;
                match &inst.op {
                    Op::ReadReg(id, _) => {
                        state.values.insert(inst.results[0].id, state.registers[id]);
                    }
                    Op::WriteReg(id, _) => {
                        let value = state.operand(s, &inst.args[0]);
                        state.registers.insert(*id, value);
                    }
                    Op::ReadMem(access) | Op::WriteMem(access) => {
                        let raw = state.operand(s, &inst.args[0]);
                        let address = low(s, raw, 64);
                        let mut fault = self.access(state.path, address, raw, state.sp_branched, *access)?;
                        let overlay = comparison.filter(|_| !in_stack_window(&mut self.s, self.window, address, *access));
                        let write = matches!(inst.op, Op::WriteMem(_));
                        let count = usize::from(access.width.bits() / 8);
                        if let Some(pair) = self.io {
                            let side = comparison.expect("I/O side");
                            work.charge(side.span_count())?;
                            let allowed = pair[self.run_id].permits(&mut self.s, address, count as u64, write, side);
                            let denied = self.s.not(allowed);
                            fault = self.s.or2(fault, denied);
                        } else if write && let Some(side) = overlay {
                            work.charge(side.span_count())?;
                            let overlap = side.overlap(&mut self.s, address, count);
                            fault = self.s.or2(fault, overlap);
                        }
                        let s = &mut self.s;
                        let faulted = s.and2(state.path, fault);
                        if !is_false(s, faulted) {
                            let mut stopped = state.clone();
                            stopped.path = faulted;
                            let detail = if comparison.is_some() {
                                let kind = if write { ObservationKind::WriteMem(*access) } else { ObservationKind::ReadMem(*access) };
                                let tag = self.tag(kind);
                                Some((low(&mut self.s, tag, 32), address))
                            } else { Some((self.s.bv_zero(32), self.s.bv_zero(64))) };
                            finish(&mut self.s, &mut summary, stopped, FAULT, &[], detail);
                        }
                        let s = &mut self.s;
                        let fine = s.not(fault);
                        state.path = s.and2(state.path, fine);
                        if is_false(s, state.path) {
                            continue 'path;
                        }
                        if let Op::WriteMem(_) = inst.op {
                            reserve_byte_stores(s, count as u64)?;
                            let value = state.operand(s, &inst.args[1]);
                            for i in 0..count {
                                let shift = 8 * match access.endian { Endian::Little => i, Endian::Big => count - 1 - i } as u32;
                                let byte = s.extract(value, shift + 7, shift);
                                let offset = s.bv_u64(i as u64, 64);
                                let at = s.bvadd(address, offset);
                                state.memory = s.store(state.memory, at, byte);
                                if s.over_limit() {
                                    return Err(RamFailure::SolverBudget.error(BYTE_STORE_BUDGET));
                                }
                            }
                        } else {
                            if comparison.is_some() {
                                // Charge before generalization or whole-word lowering.
                                work.charge(count + overlay.map_or(0, Side::span_count))?;
                            }
                            let overlay = if let (Some(outside), Some(side)) = (self.outside_image, overlay) {
                                if self.canonical_48 {
                                    // `state.path` excludes wrapping reads. Gaps
                                    // between immutable spans remain ordinary RAM.
                                    let overlap = side.overlap(s, address, count);
                                    let hit = s.and2(state.path, overlap);
                                    let misses = s.not(hit);
                                    self.outside_image = Some(s.and2(outside, misses));
                                }
                                None
                            } else {
                                overlay
                            };
                            let value = match self.stream.as_ref().and_then(|stream| stream.read(s, address, *access)) {
                                Some(word) => word,
                                None => work.read(s, address, state.memory, *access, overlay, &mut self.roms)?,
                            };
                            state.values.insert(inst.results[0].id, value);
                        }
                    }
                    Op::ReadInput(0, Width::B16) if self.io.is_some() => {
                        // Each architectural undefined-flags draw is independent.
                        state.values.insert(inst.results[0].id, s.declare_bv("undefined_flags", 16));
                    }
                    Op::ReadInput(id, width) | Op::DeviceRead(id, width) => {
                        let kind = if matches!(inst.op, Op::ReadInput(..)) {
                            ObservationKind::ReadInput(*id, *width)
                        } else {
                            ObservationKind::DeviceRead(*id, *width)
                        };
                        let value = self.read_value(state.events.len(), *width);
                        self.host_event(&mut state, kind, None);
                        state.values.insert(inst.results[0].id, value);
                    }
                    Op::Observe(_) => return Err("SAT execution does not support replay observers".into()),
                    Op::Havoc(_) => return Err("SAT equivalence compares executions; havoc leaves a value no execution determines".into()),
                    Op::DeviceWrite(id, width) => {
                        let value = state.operand(s, &inst.args[0]);
                        self.host_event(&mut state, ObservationKind::DeviceWrite(*id, *width), Some(value));
                    }
                    Op::Barrier(reason) => {
                        self.host_event(&mut state, ObservationKind::Barrier(*reason), None);
                    }
                    Op::Trap(reason @ TrapReason::Arch(_)) => {
                        self.host_event(&mut state, ObservationKind::Trap(*reason), None);
                    }
                    Op::Trap(reason) => {
                        self.unreachable_or(state.path, RamFailure::Unsupported, &format!("unsupported synthetic trap notification: {reason}"))?;
                        continue 'path;
                    }
                    Op::Fp(fp) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(s, a)).collect();
                        match word::lower_fp(s, *fp, &args) {
                            Ok(lowered) => {
                                let trap = s.or2(lowered.rounding_trap, lowered.subnormal_trap);
                                let trapping = s.and2(state.path, trap);
                                self.unreachable_or(trapping, RamFailure::Unsupported, "RAM equivalence does not model floating-point traps")?;
                                let s = &mut self.s;
                                let completes = s.not(trap);
                                state.path = s.and2(state.path, completes);
                                state.values.extend(inst.results.iter().map(|r| r.id).zip(lowered.results));
                            }
                            Err(what) => {
                                self.unreachable_or(state.path, RamFailure::Unsupported, &format!("RAM equivalence: {what}"))?;
                                continue 'path;
                            }
                        }
                    }
                    Op::Binary(ast::Binary::Add) if comparison.is_some() => {
                        let lhs = state.operand(s, &inst.args[0]);
                        let rhs = state.operand(s, &inst.args[1]);
                        state.values.insert(inst.results[0].id, relational::add(s, lhs, rhs));
                    }
                    pure @ (Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                    | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(s, a)).collect();
                        match word::lower(s, pure, &args) {
                            Ok(values) => state.values.extend(inst.results.iter().map(|r| r.id).zip(values)),
                            Err(what) => {
                                self.unreachable_or(state.path, RamFailure::Unsupported, &format!("RAM equivalence: {what}"))?;
                                continue 'path;
                            }
                        }
                    }
                }
                if comparison.is_some() {
                    if self.s.over_limit() { return Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)); }
                    if state.events.len() > 256 || state.events.len().saturating_mul(state.registers.len()) > 65_536 {
                        return Err(RamFailure::SegmentBudget.error("host snapshot budget exhausted"));
                    }
                }
                if is_false(&self.s, state.path) {
                    continue 'path;
                }
            }
            let s = &mut self.s;
            match &body.term {
                ast::Term::Jump(edge) => paths.enter(s, f, (block, epoch, depths), state, edge, cuts_remaining),
                ast::Term::BranchIf { cond, yes, no } => {
                    let cond = state.operand(s, cond);
                    let cond = is_set(s, cond);
                    state.sp_branched |= self.deps.as_mut().is_some_and(|deps| deps.derived(&self.s, cond));
                    let s = &mut self.s;
                    let not_cond = s.not(cond);
                    let mut other = state.clone();
                    other.path = s.and2(state.path, not_cond);
                    state.path = s.and2(state.path, cond);
                    paths.enter(s, f, (block, epoch, depths.clone()), other, no, cuts_remaining);
                    paths.enter(s, f, (block, epoch, depths), state, yes, cuts_remaining);
                }
                ast::Term::Return(values) => {
                    if let Some(frame) = &state.frame {
                        if frame.call.machine() || !values.is_empty() { return Err("invalid bare machine return".into()); }
                        paths.resume(s, root, plan.expect("bound callee"), (epoch, depths), state, cuts_remaining);
                        continue;
                    }
                    let values: Vec<Term> = values.iter().map(|v| state.operand(s, v)).collect();
                    finish(s, &mut summary, state, RETURN, &values, None);
                }
                ast::Term::IndirectJump { context, target } => {
                    let context = state.operand(s, context);
                    let context = low(s, context, 32);
                    let target = state.operand(s, target);
                    let target = low(s, target, 64);
                    if self.canonical_48 {
                        let canonical = canonical_interval(s, target, target);
                        let premise = s.implies(state.path, canonical);
                        self.domain = s.and2(self.domain, premise);
                    }
                    if let Some(frame) = &state.frame && frame.call.machine() {
                        let plan = plan.expect("bound callee");
                        let resume = frame.call.resume(plan);
                        let ctx = s.bv_u64(u64::from(resume.context.0),32);
                        let pc = s.bv_u64(resume.pc,64);
                        let ctx = s.eq(context,ctx);
                        let pc = s.eq(target,pc);
                        let matches = s.and2(ctx,pc);
                        let other = s.not(matches);
                        let unmatched = s.and2(state.path,other);
                        if comparison.is_some() && !is_false(s,unmatched) {
                            self.unreachable_or(unmatched, RamFailure::OpenControl, "open machine transfer: callee did not return to caller")?;
                        } else if !is_false(s,unmatched) {
                            let mut stopped = state.clone();
                            stopped.path = unmatched;
                            finish(s,&mut summary,stopped,JUMP,&[],Some((context,target)));
                        }
                        let s = &mut self.s;
                        state.path = s.and2(state.path,matches);
                        if is_false(s,state.path) { continue; }
                        let valid = frame.call.condition(plan,s,BlockId(block as u32),(context,target),
                            (&state.registers,state.memory),|s,a|Ok(state.operand(s,a))).map_err(|why|why.to_string())?;
                        let invalid = s.not(valid);
                        let bad = s.and2(state.path,invalid);
                        if !is_false(s,bad) { self.unreachable_or(bad, RamFailure::OpenControl, "RAM application: invalid return token, slot or SP")?; }
                        paths.resume(&mut self.s, root, plan, (epoch, depths), state, cuts_remaining);
                        continue;
                    }
                    if let (Some(side), Some(sp)) = (comparison, plan.and_then(RamPlan::root_stack)) {
                        // A near RET alone does not close the root: the original
                        // entry token is read from this side's immutable overlay
                        // and initial RAM, never the post-call stack snapshot.
                        let entry = io_entry.map_or(self.initial[&sp], |layout| layout.sp);
                        let seven = s.bv_u64(7,64);
                        let last = s.bvadd(entry,seven);
                        let room = s.bvuge(last,entry);
                        let eight = s.bv_u64(8,64);
                        let next = s.bvadd(entry,eight);
                        let adjusted = s.eq(state.registers[&sp],next);
                        let covered = self.sp_reg == Some(sp) && self.window.is_some();
                        let overlay = (!covered).then_some(side);
                        work.charge(8 + overlay.map_or(0, Side::span_count))?;
                        let access = Access { width: Width::B64, endian: Endian::Little, align: 1 };
                        let original = work.read(s, entry, self.memory, access, overlay, &mut self.roms)?;
                        let same = s.eq(original, target);
                        let valid = s.and2(room, adjusted);
                        let valid = s.and2(valid, same);
                        let invalid = s.not(valid);
                        let bad = s.and2(state.path,invalid);
                        if !is_false(s,bad) { self.unreachable_or(bad, RamFailure::OpenControl, "open machine transfer: original return token or SP not recovered")?; }
                    }
                    if comparison.is_some()
                        && let Some((lr, sp)) = plan.and_then(RamPlan::root_interwork)
                    {
                        // Require entry LR, interworking mode bit, and restored SP on
                        // GBA roots as well as nested callees (guards against non-LR `bx r0..r7`).
                        let s = &mut self.s;
                        let raw_lr = self.initial[&lr];
                        let lr_w = s.width(raw_lr);
                        let mode = s.extract(raw_lr, 0, 0);
                        let ctx_bit = s.extract(context, 0, 0);
                        let mode_ok = s.eq(ctx_bit, mode);
                        let one = s.bv_u64(1, 32);
                        let is_thumb = s.eq(context, one);
                        let arm_mask = s.bv_u64(!3u64, lr_w);
                        let thumb_mask = s.bv_u64(!1u64, lr_w);
                        let mask = s.ite(is_thumb, thumb_mask, arm_mask);
                        let expected_pc = s.bvand(raw_lr, mask);
                        let target_w = s.width(target);
                        let expected_pc = if target_w > lr_w {
                            s.zext(expected_pc, target_w - lr_w)
                        } else if target_w < lr_w {
                            return Err(RamFailure::Contract.error(format!(
                                "root interwork target width {target_w} is narrower than link register width {lr_w}"
                            )));
                        } else {
                            expected_pc
                        };
                        let pc_ok = s.eq(target, expected_pc);
                        let sp_ok = s.eq(state.registers[&sp], self.initial[&sp]);
                        let valid = s.and(&[mode_ok, pc_ok, sp_ok]);
                        let invalid = s.not(valid);
                        let bad = s.and2(state.path, invalid);
                        if !is_false(s, bad) {
                            self.unreachable_or(bad, RamFailure::OpenControl, "open machine transfer: original LR, mode bit or SP not recovered")?;
                        }
                    }
                    finish(&mut self.s, &mut summary, state, JUMP, &[], Some((context, target)));
                }
                ast::Term::Call { context, target, continuation } => {
                    if let Some(plan) = plan {
                        let owner = state.frame.as_ref().map_or(plan.root(),|f|f.call.target);
                        if let Some(call) = plan.enter(owner,BlockId(block as u32),&state.registers,state.memory) {
                            let key = (call.owner, call.block, call.target);
                            if comparison.is_some() {
                                let totals = self.projections.sides[self.run_id].entry(key).or_default();
                                totals.attempted = totals.attempted.saturating_add(1);
                            }
                            // The host, not the receipt, owns effective entry
                            // memory (including overlay precedence and work).
                            let valid = call.entry_condition(plan, s, self.canonical_48, |s, address, ram, access| {
                                let overlay = comparison.filter(|_| !in_stack_window(s, self.window, address, access));
                                if comparison.is_some() {
                                    work.charge(usize::from(access.width.bits() / 8) + overlay.map_or(0, Side::span_count))?;
                                }
                                work.read(s, address, ram, access, overlay, &mut self.roms)
                            })?;
                            let invalid = s.not(valid);
                            let bad = s.and2(state.path,invalid);
                            if !is_false(s,bad) { self.unreachable_or(bad, RamFailure::OpenControl, "RAM application: invalid entry token or SP")?; }
                            let s = &mut self.s;
                            let projected = if let Some(side) = comparison {
                                let decision = if self.force_original {
                                    Projection::Original("forced_original")
                                } else {
                                    let mut callers = Vec::new();
                                    let mut cur = state.frame.as_deref();
                                    while let Some(frame) = cur {
                                        callers.push((frame.call.owner, frame.call.block));
                                        cur = frame.parent.as_deref();
                                    }
                                    callers.reverse();
                                    let host = ProjectionHost {
                                        domain: self.domain, path: state.path, canonical_48: self.canonical_48,
                                        window: self.window, has_overlay: side.span_count() != 0,
                                    };
                                    plan.project_comparison(&call, &callers, host, s, &mut state.registers)?
                                };
                                self.projections.sides[self.run_id].get_mut(&key).expect("attempt").finish(decision);
                                decision == Projection::Applied
                            } else {
                                self.window.is_none()
                                    && !self.canonical_48
                                    && plan.project(&call, s, state.path, &mut state.registers, &mut state.memory)?
                            };
                            if projected {
                                paths.enter(s, f, (block, epoch, depths), state, continuation, cuts_remaining);
                                continue;
                            }
                            let depth = state.frame.as_ref().map_or(1,|f|f.depth+1);
                            if depth > receipt::wire::MAX_DEPTH { return Err(RamFailure::SegmentBudget.error("RAM equivalence incomplete: call depth")); }
                            state.frame = Some(Rc::new(Suspended { call, values: std::mem::take(&mut state.values), parent:state.frame, depth }));
                            depths.step();
                            paths.push(s, Cursor { state, depths, block: 0, epoch, cuts_remaining, entering: false });
                            continue;
                        }
                        if !matches!((context,target),(Operand::Imm(_),Operand::Imm(_))) {
                            self.unreachable_or(state.path, RamFailure::OpenControl, "RAM equivalence: unresolved computed call target")?;
                            continue;
                        }
                    }
                    let Some(external) = self.external else {
                        self.unreachable_or(state.path, RamFailure::Unsupported, "RAM equivalence does not model calls without a callee contract")?;
                        continue;
                    };
                    let (context,target) = (state.operand(s,context),state.operand(s,target));
                    if self.external_call(&mut state,context,target,external)? {
                        paths.enter(&mut self.s, f, (block, epoch, depths), state, continuation, cuts_remaining);
                    }
                }
                ast::Term::TrapExit(TrapReason::Arch(code)) => {
                    let detail = (s.bv_u64(u64::from(*code), 32), s.bv_zero(64));
                    finish(s, &mut summary, state, TRAP, &[], Some(detail));
                }
                ast::Term::TrapExit(reason) => {
                    self.unreachable_or(state.path, RamFailure::Unsupported, &format!("unsupported synthetic trap exit: {reason}"))?;
                }
            }
        }
        summary.clipped = paths.clipped;
        Ok(summary)
    }

    fn witness(
        &self, model: &Model, functions: [&Function; 2], plans: [Option<&RamPlan>;2], limits: RamLimits,
        comparison: Option<&crate::compare::Contract>,
    ) -> Result<(RamCounterexample, [Option<Fault>; 2]), RamError> {
        let s: &Terms = &self.s;
        let receipt::RamAssignments { initial, reads: host_reads, replacements: host_registers, .. } =
            receipt::RamAssignments::decode(s,model,&self.params,&self.initial,self.memory,&self.responses)
                .map_err(|why| RamFailure::Replay.error(why))?;
        let receipt::InitialState { params, registers, mut memory, default_byte } = initial;
        let inputs = params.into_vec();
        let default_byte = default_byte.unwrap_or_default();
        if let Some(c) = comparison {
            // No mutable input at addresses shadowed in both images.
            memory.retain(|&addr, _| c.sides.iter().any(|side| side.byte(addr).is_none()));
        }
        let window = match self.window {
            Some((lo, size, _)) => Some((model.eval_bv(s, lo).ok_or_else(|| RamFailure::Replay.error("missing frame bound"))?.low_u64(), size)),
            None => None,
        };
        let initial_ram = ReplayRam { bytes: Rc::new(memory.clone()), default: default_byte };
        let sides = comparison.map_or([None; 2], |c| c.sides.each_ref().map(Some));
        let io_placement = if let Some(pair) = self.io {
            let word = |t| model.eval_bv(s, t).map(|v| v.low_u64())
                .ok_or_else(|| RamFailure::Replay.error("unbound I/O placement"));
            let placement = crate::compare::IoPlacement {
                input: word(pair[0].input)?, output: word(pair[0].output)?,
                stack_pointer: [word(pair[0].sp)?, word(pair[1].sp)?],
                return_pc: [word(pair[0].return_pc)?, word(pair[1].return_pc)?],
            };
            placement.validate(pair[0].domain, word(pair[0].length)?, &comparison.expect("I/O contract").sides)
                .map_err(|why| RamFailure::Replay.error(why))?;
            Some(placement)
        } else { None };
        let mut hosts = sides.map(|side| Host {
            memory: initial_ram.clone(), registers: registers.clone(), reads: &host_reads, host_registers: &host_registers,
            events: Vec::new(), fault: None, side, canonical_48: self.canonical_48, io: None, io_input: None,
            path: Vec::new(), seen_host: BTreeMap::new(),
        });
        if let (Some(pair), Some(placement)) = (self.io, io_placement) {
            for (side, host) in hosts.iter_mut().enumerate() {
                let domain = pair[side].domain;
                host.registers.insert(domain.stack_pointer(), Bits::from_u64(Width::B64, placement.stack_pointer[side]));
                host.io = Some(relational::io::Concrete { domain, placement, side,
                    len: registers[&domain.input_length()].low_u64() });
            }
        }
        let mut exits = Vec::new();
        let mut exit_sites = [None; 2];
        for (((f, plan),host), site) in functions.into_iter().zip(plans).zip(&mut hosts).zip(&mut exit_sites) {
            let run = receipt::ram_run(f,plan.map(|p|&p.bodies),&inputs,host,limits.max_blocks)
                .map(|(transfer, at)| { *site = Some(at); transfer });
            if let (Some(io), Ok(exit)) = (host.io, &run) {
                io.check_return(exit, &registers, host).map_err(|why| RamFailure::Replay.error(why))?;
            }
            exits.push(match run {
                Err(reason @ Refusal::Budget(_)) => {
                    return Err(RamFailure::SegmentBudget.error(format!("RAM replay failed: {reason}")));
                }
                Err(_) if host.io.is_none() && host.fault.is_some() => RamExit::Fault,
                Err(reason) => return Err(RamFailure::Replay.error(format!("RAM replay failed: {reason}"))),
                Ok(Exit::Return(v)) => RamExit::Return(v),
                Ok(Exit::IndirectJump(a)) => {
                    host.check_pointer(a.pc).map_err(|e| RamFailure::Replay.error(e.to_string()))?;
                    RamExit::IndirectJump(a)
                }
                Ok(Exit::Trap(reason @ TrapReason::Arch(_))) => RamExit::Trap(reason),
                Ok(Exit::Call(_) | Exit::Trap(_)) => return Err(RamFailure::Replay.error("RAM replay reached an unmodeled exit")),
            });
        }
        if comparison.is_some() {
            let events = hosts.iter().map(|h| h.events.len()).sum::<usize>();
            let bytes = hosts.iter().map(|h| h.memory.bytes.len()).sum::<usize>();
            if (events + 2).saturating_mul(bytes) > 250_000 { return Err(RamFailure::SegmentBudget.error("replay snapshot budget exhausted")); }
        }
        let visible = |a: u64| window.is_none_or(|(lo, size)| a.wrapping_sub(lo) >= size);
        let touched: BTreeSet<u64> = hosts.iter()
            .flat_map(|h| std::iter::once(&h.memory)
                .chain(h.seen_host.values().map(|(memory, _)| memory)))
            .flat_map(|ram| ram.bytes.keys().copied())
            .filter(|&a| visible(a)).collect();
        let [l, r] = hosts;
        let faults = [l.fault, r.fault];
        let [le, re]: [RamExit; 2] = exits.try_into().map_err(|_| RamFailure::Replay.error("missing replay exit"))?;
        let outcome = |host: Host<'_>, exit: RamExit| {
            let memory = host.memory.at(&touched);
            let host_state = host.seen_host.into_iter().map(|(ordinal, (memory, registers))| {
                (ordinal, RamHostState { registers, memory: memory.at(&touched) })
            }).collect();
            let registers = if exit == RamExit::Fault { BTreeMap::new() } else { host.registers };
            RamOutcome { exit, registers, events: host.events, host_state, memory }
        };
        let (left, right) = (outcome(l, le), outcome(r, re));
        Ok((RamCounterexample { io_placement, inputs, registers, memory, default_byte, host_reads, host_registers, left, right, exit_sites }, faults))
    }
}

/// The comparison domain excludes immutable bytes throughout
/// [entry SP - frame, entry SP + 8). Only skip image lookup when
/// the entire access has a proved constant displacement.
fn in_stack_window(s: &mut Terms, window: Option<(Term, u64, Term)>, address: Term, access: Access) -> bool {
    window.is_some_and(|(lo, size, _)| {
        let offset = s.bvsub(address, lo);
        s.bv_value(offset).is_some_and(|v| {
            u128::from(v.low_u64()) + u128::from(access.width.bits() / 8) <= u128::from(size) + 8
        })
    })
}

// For a non-wrapping interval the endpoints must lie in the same canonical half.
fn canonical_interval(s: &mut Terms, start: Term, end: Term) -> Term {
    let low_max = s.bv_u64((1 << 47) - 1, 64);
    let high_min = s.bv_u64(u64::MAX << 47, 64);
    let low = s.bvule(end, low_max);
    let high = s.bvuge(start, high_min);
    s.or2(low, high)
}

use arch_common::registers::x86::canonical as canonical_address;

fn finish(s: &mut Terms, summary: &mut Summary, state: State, kind: u64, returns: &[Term], jump: Option<(Term, Term)>) {
    if is_false(s, state.path) {
        return;
    }
    let path = state.path;
    let first = is_false(s, summary.covered);
    let kind = s.bv_u64(kind, 2);
    if first {
        summary.kind = kind;
        summary.memory = state.memory;
        summary.registers = state.registers.values().copied().collect();
    } else {
        merge(s, path, &mut summary.kind, kind);
        merge(s, path, &mut summary.memory, state.memory);
        for (out, (_, &value)) in summary.registers.iter_mut().zip(&state.registers) {
            merge(s, path, out, value);
        }
    }
    if summary.returns.is_empty() {
        summary.returns = returns.to_vec();
    } else {
        for (out, &value) in summary.returns.iter_mut().zip(returns) {
            merge(s, path, out, value);
        }
    }
    if let Some((context, target)) = jump {
        merge(s, path, &mut summary.context, context);
        merge(s, path, &mut summary.target, target);
    }
    summary.covered = s.or2(summary.covered, path);
    for (i, event) in state.events.into_iter().enumerate() {
        if let Some((present, out)) = summary.events.get_mut(i) {
            *present = s.or2(*present, path);
            out.merge(s, path, event);
        } else {
            summary.events.push((path, event));
        }
    }
}

/// Some byte outside the private frame differs between RAMs `a` and `b`.
///
/// Positive-polarity only: when finite-support differencing declines, the
/// fallback emits [`VisibleDiffFormula::PositiveWitness`], which must not be
/// negated. The visibility predicate depends only on the index value.
fn visible_difference(s: &mut Solver, a: Term, b: Term, window: Option<(Term, u64, Term)>, name: &str) -> Term {
    let config = ForwardConfig::default();
    let formula = s.visible_ram_diff_or_witness(a, b, name, &config, |terms, k| match window {
        None => terms.tt(),
        Some((lo, size, _)) => {
            let into = terms.bvsub(k, lo);
            let size = terms.bv_u64(size, 64);
            terms.bvuge(into, size)
        }
    });
    match formula {
        VisibleDiffFormula::Exact { term, .. } | VisibleDiffFormula::PositiveWitness { term, .. } => term,
    }
}

fn engine_difference(
    s: &mut Solver, l: &Summary, r: &Summary, window: Option<(Term, u64, Term)>,
    value_difference: fn(&mut Terms, Term, Term) -> Term,
) -> Term {
    let kind = unequal(s, l.kind, r.kind);
    let mut same_kind = Vec::new();
    let returned = {
        let ret = s.bv_u64(RETURN, 2);
        s.eq(l.kind, ret)
    };
    let values: Vec<Term> = l.returns.iter().zip(&r.returns).map(|(&a, &b)| value_difference(s, a, b)).collect();
    let values = s.or(&values);
    same_kind.push(s.and2(returned, values));
    // Shared detail words: jump context/target, first access/address, or
    // architectural trap code. Kind equality prevents namespace collisions.
    let detailed = s.not(returned);
    let context = value_difference(s, l.context, r.context);
    let target = value_difference(s, l.target, r.target);
    let exit = s.or2(context, target);
    same_kind.push(s.and2(detailed, exit));
    let faulted = {
        let fault = s.bv_u64(FAULT, 2);
        s.eq(l.kind, fault)
    };
    let regs: Vec<Term> = l.registers.iter().zip(&r.registers).map(|(&a, &b)| value_difference(s, a, b)).collect();
    let regs = s.or(&regs);
    let live = s.not(faulted);
    same_kind.push(s.and2(live, regs));
    same_kind.push(visible_difference(s, l.memory, r.memory, window, "ram_witness"));
    for (i, ((lp, left), (rp, right))) in l.events.iter().zip(&r.events).enumerate() {
        let presence = s.xor(*lp, *rp);
        let tag = unequal(s, left.tag, right.tag);
        let value = left.values_differ(s, right);
        let ram = visible_difference(s, left.ram, right.ram, window, &format!("event{i}_ram_witness"));
        let changed = s.or(&[tag, value, ram]);
        let changed = s.and2(*lp, changed);
        same_kind.push(s.or2(presence, changed));
    }
    let (long, short) = if l.events.len() >= r.events.len() { (&l.events, &r.events) } else { (&r.events, &l.events) };
    // Return-only projections may have hidden events before a notification.
    same_kind.extend(long[short.len()..].iter().map(|(present, _)| *present));
    same_kind.push(kind);
    s.or(&same_kind)
}

/// Sparse RAM snapshots share their backing until replay writes another byte.
#[derive(Clone)]
struct ReplayRam {
    bytes: Rc<BTreeMap<u64, u8>>,
    default: u8,
}

impl ReplayRam {
    fn byte(&self, address: u64) -> u8 {
        self.bytes.get(&address).copied().unwrap_or(self.default)
    }

    fn at(&self, addresses: &BTreeSet<u64>) -> BTreeMap<u64, u8> {
        addresses.iter().map(|&a| (a, self.byte(a))).collect()
    }
}

/// Sparse flat RAM for concrete replay, with the counterexample's host responses.
struct Host<'a> {
    io: Option<relational::io::Concrete>,
    io_input: Option<&'a [u8]>,
    memory: ReplayRam,
    registers: BTreeMap<RegId, Bits>,
    reads: &'a BTreeMap<(usize, Width), Bits>,
    host_registers: &'a BTreeMap<usize, BTreeMap<RegId, Bits>>,
    events: Vec<(ObservationKind, Option<Bits>)>,
    fault: Option<Fault>,
    side: Option<&'a Side<'a>>,
    canonical_48: bool,
    path: Vec<CallOccurrence>,
    seen_host: BTreeMap<usize, (ReplayRam, BTreeMap<RegId, Bits>)>,
}

impl Host<'_> {
    fn range(&mut self, address: u64, access: Access, write: bool) -> Result<u64, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err("unsupported memory width or alignment".into());
        }
        let count = u64::from(access.width.bits() / 8);
        let last = address.checked_add(count - 1);
        if let Some(io) = self.io && !io.permits(address, count, write, self.side.expect("I/O side")) {
            return Err(format!("unauthorized {} at {address:#x}", if write { "write" } else { "read" }));
        }
        if self.canonical_48 && let Some(end) = last && (!canonical_address(address) || !canonical_address(end))
        {
            return Err("RAM replay: noncanonical memory range".into());
        }
        if !address.is_multiple_of(u64::from(access.align)) || last.is_none_or(|end|
            write && self.side.is_some_and(|s| s.ranges().any(|(lo, hi)| address <= hi && end >= lo)))
        {
            self.fault = Some(Fault { address, access, write });
            return Err(format!("memory fault at {address:#x}"));
        }
        Ok(count)
    }

    fn observe(&mut self, kind: ObservationKind, value: Option<Bits>) -> Result<usize, String> {
        let ordinal = self.events.len();
        let registers = if host_clobbers(kind) {
            let after = self.host_registers.get(&ordinal).ok_or("RAM replay: no register result for a device or barrier")?;
            std::mem::replace(&mut self.registers, after.clone())
        } else {
            BTreeMap::new()
        };
        self.seen_host.insert(ordinal, (self.memory.clone(), registers));
        self.events.push((kind, value));
        Ok(ordinal)
    }

    fn read(&mut self, kind: ObservationKind, width: Width) -> Result<Bits, String> {
        let ordinal = self.observe(kind, None)?;
        self.reads.get(&(ordinal, width)).cloned().ok_or_else(|| format!("RAM replay: no read result for host event {ordinal}"))
    }

}

impl BoundaryHost for Host<'_> {
    fn register_value(&mut self, r: RegId, width: Width) -> Result<u64,Refusal> {
        self.registers.get(&r).filter(|v|v.width()==width).map(Bits::low_u64).ok_or(Refusal::AbiMismatch)
    }
    fn check_pointer(&self, a:u64) -> Result<(),Refusal> {
        if self.canonical_48 && !canonical_address(a) { return Err(Refusal::MappingMismatch); }
        Ok(())
    }
    fn stack_range(&self, sp:u64,len:u64) -> Result<(),Refusal> {
        let end = sp.checked_add(len-1).ok_or(Refusal::MappingMismatch)?;
        self.check_pointer(end)
    }
    fn slot(&mut self, sp:u64) -> Result<u64,Refusal> {
        self.stack_range(sp,8)?;
        let bytes = std::array::from_fn(|i| {
            let at = sp+i as u64;
            self.side.and_then(|s|s.byte(at)).unwrap_or_else(||self.memory.byte(at))
        });
        Ok(u64::from_le_bytes(bytes))
    }
    fn path(&mut self) -> &mut Vec<CallOccurrence> { &mut self.path }
}

/// Frame bytes an opaque call keeps, `[sp, entry sp)`, for the `width`-bit difference
/// `depth = entry sp - sp`: all `depth` of them while the stack pointer lies in the
/// frame of `size` bytes, where the difference cannot have wrapped (the entry stack
/// pointer is at least `size`). Outside the frame, `None`: a stack pointer below the
/// frame and one above its entry value give the same difference.
fn kept_frame(depth: u64, width: u32, size: u64) -> Option<u64> {
    let depth = if width >= 64 { depth } else { depth & ((1 << width) - 1) };
    (depth <= size).then_some(depth)
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Ok(match event {
            Event::ReadReg(id, width) => Some(
                self.registers.get(&id).filter(|b| b.width() == width).cloned()
                    .ok_or_else(|| format!("undefined register {}", id.0))?,
            ),
            Event::WriteReg(id, value) => {
                self.registers.insert(id, value.clone());
                None
            }
            Event::ReadMem(address, access) => {
                let count = self.range(address, access, false)?;
                if let (Some(io), Some(input)) = (self.io, self.io_input)
                    && let Some(offset) = address.checked_sub(io.placement.input)
                    && offset < input.len() as u64
                {
                    let bytes = &input[offset as usize..][..count as usize];
                    return Ok(Some(match access.endian {
                        Endian::Little => Bits::from_le_bytes(access.width, bytes),
                        Endian::Big => Bits::from_be_bytes(access.width, bytes),
                    }));
                }
                let bytes: Vec<u8> = (0..count).map(|i| {
                    let at = address + i;
                    self.side.and_then(|s| s.byte(at)).unwrap_or_else(|| self.memory.byte(at))
                }).collect();
                Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                })
            }
            Event::WriteMem(address, access, value) => {
                let count = self.range(address, access, true)?;
                let mut bytes = value.to_le_bytes();
                bytes.resize(count as usize, 0);
                if access.endian == Endian::Big {
                    bytes.reverse();
                }
                let memory = Rc::make_mut(&mut self.memory.bytes);
                for (i, byte) in (0..count).zip(bytes) {
                    memory.insert(address + i, byte);
                }
                None
            }
            Event::ReadInput(0, Width::B16) if self.io.is_some() => Some(Bits::from_u64(Width::B16, 0)),
            _ if self.io.is_some() => return Err("trap or unsupported disjoint I/O host effect".into()),
            Event::ReadInput(id, width) => Some(self.read(ObservationKind::ReadInput(id, width), width)?),
            Event::DeviceRead(id, width) => Some(self.read(ObservationKind::DeviceRead(id, width), width)?),
            Event::DeviceWrite(id, value) => {
                self.observe(ObservationKind::DeviceWrite(id, value.width()), Some(value.clone()))?;
                None
            }
            Event::Barrier(reason) => {
                self.observe(ObservationKind::Barrier(reason), None)?;
                None
            }
            Event::Trap(reason @ TrapReason::Arch(_)) => {
                self.observe(ObservationKind::Trap(reason), None)?;
                None
            }
            Event::Trap(_) => return Err("RAM replay reached a synthetic trap".into()),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_term_store_cannot_discharge_an_unreachable_path() -> Result<(), String> {
        let f = ir_core::text::parse("fn @empty() -> () { entry: ret }")?;
        let config = Config { term_limit: 64, ..Config::default() };
        let mut engine = Engine::new(Solver::with_config(config), &f, &BTreeMap::new(), None)?;
        let path = engine.s.ff();
        for _ in 0..65 { engine.s.declare_bool("padding"); }
        assert_eq!(engine.unreachable_or(path, RamFailure::OpenControl, "invalid control"),
            Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)));
        Ok(())
    }

    #[test]
    fn byte_store_budget_is_checked_before_lowering_bytes() -> Result<(), String> {
        let program = |address: u8| ir_core::text::parse(&format!("fn @wide(%value: bv1024) -> () {{
            entry:
                write_mem[bv1024, le, align=2] {address}:bv64, %value
                ret
        }}"));
        let config = Config { term_limit: 64, ..Config::default() };
        let store = program(0)?;
        let mut engine = Engine::new(Solver::with_config(config), &store, &BTreeMap::new(), None)?;
        let faulting = program(1)?;
        assert!(engine.segment(&faulting, RamLimits::default(),None,None,None,None).is_ok(), "an always-faulting store expands no bytes");
        let error = engine.segment(&store, RamLimits::default(),None,None,None,None).err().ok_or("expected a byte-store budget error")?;
        assert_eq!(error, RamFailure::SolverBudget.error(BYTE_STORE_BUDGET));
        assert!(!engine.s.over_limit(), "the oversized store must not consume the term budget");
        Ok(())
    }

    #[test]
    fn visible_ram_diff_fires_on_shared_store_chains_and_falls_back_on_limit() -> Result<(), String> {
        let left = ir_core::text::parse("fn @l(%p: bv64, %a: bv8, %b: bv8) -> () {
            entry:
                write_mem[bv8, le, align=1] %p, %a
                %q: bv64 = add %p, 1:bv64
                write_mem[bv8, le, align=1] %q, %b
                ret
        }")?;
        let right = ir_core::text::parse("fn @r(%p: bv64, %a: bv8, %b: bv8) -> () {
            entry:
                %q: bv64 = add %p, 1:bv64
                write_mem[bv8, le, align=1] %q, %b
                write_mem[bv8, le, align=1] %p, %a
                ret
        }")?;
        let contract = RamContract::default();
        let limits = RamLimits::default();
        let mut bank = relational::register_widths([&left, &right])?;
        plan_registers([&left, &right], contract.calls, [receipt::RamHost::Direct(None); 2], &mut bank)?;
        let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..Config::default() };
        let mut engine = Engine::new(Solver::with_config(config), &left, &bank, None)?;
        let l = engine.segment(&left, limits, None, None, None, None)?;
        engine.run_id = 1;
        let r = engine.segment(&right, limits, None, None, None, None)?;
        let diff = visible_difference(&mut engine.s, l.memory, r.memory, None, "swap_ram");
        let stats = engine.s.ram_diff_stats().clone();
        assert!(stats.finite_diff_fired >= 1, "expected finite RAM diff to fire: {stats:?}");
        assert_eq!(stats.fallback_count, 0, "unexpected fallback: {stats:?}");
        assert_eq!(stats.support_size, 2, "expected two written byte indices: {stats:?}");
        assert_eq!(engine.s.bool_value(diff), Some(false), "swapped disjoint writes must simplify to false");
        assert!(verify_ram_equivalence(&left, &right, &contract, limits)?.is_none());

        // Route DepthLimit fallback directly through `visible_difference` (129 linear
        // stores alternating between `p` and `p + 128` exceed `max_chain_depth == 128`
        // while keeping row-lemma equalities shared) under both a private-only window
        // (size 129 -> Unsat) and a window exposing byte 128 (size 128 -> Sat).
        let mut s = Solver::new();
        let base = s.declare_array("m", 64, 8);
        let p = s.declare_bv("p", 64);
        let off128 = s.bv_u64(128, 64);
        let p128 = s.bvadd(p, off128);
        let v1 = s.bv_u64(0x11, 8);
        let v2 = s.bv_u64(0x22, 8);
        let mut chain = base;
        for i in 0..129u64 {
            let (addr, val) = if i % 2 == 0 { (p, v1) } else { (p128, v2) };
            chain = s.store(chain, addr, val);
        }
        let fb_priv = visible_difference(&mut s, chain, base, Some((p, 129, p)), "fb_priv");
        assert_eq!(s.last_ram_diff_stats().fallback_count, 1);
        assert_eq!(s.last_ram_diff_stats().last_fallback, Some(sat_smt::RamDiffFallback::DepthLimit));
        assert!(matches!(s.check_sat_assuming(&[fb_priv]), SolveResult::Unsat(_)));

        let fb_pub = visible_difference(&mut s, chain, base, Some((p, 128, p)), "fb_pub");
        assert_eq!(s.last_ram_diff_stats().fallback_count, 1);
        assert_eq!(s.last_ram_diff_stats().last_fallback, Some(sat_smt::RamDiffFallback::DepthLimit));
        assert!(matches!(s.check_sat_assuming(&[fb_pub]), SolveResult::Sat(_)));
        Ok(())
    }

    #[test]
    fn visible_ram_diff_respects_extensional_private_frame_window() -> Result<(), String> {
        let mut s = Solver::new();
        let base = s.declare_array("m", 64, 8);
        let lo = s.declare_bv("lo", 64);
        let size = 16u64;
        let private_off = s.bv_u64(4, 64);
        let private_addr = s.bvadd(lo, private_off);
        let public_off = s.bv_u64(size, 64);
        let public_addr = s.bvadd(lo, public_off);
        let v1 = s.bv_u64(0xaa, 8);
        let v2 = s.bv_u64(0x55, 8);
        let only_private = s.store(base, private_addr, v1);
        let d_priv = visible_difference(&mut s, only_private, base, Some((lo, size, lo)), "priv");
        assert_eq!(s.last_ram_diff_stats().finite_diff_fired, 1);
        assert_eq!(s.bool_value(d_priv), Some(false), "private frame write must be invisible");
        assert!(matches!(s.check_sat_assuming(&[d_priv]), SolveResult::Unsat(_)));

        let with_public = s.store(only_private, public_addr, v2);
        let d_pub = visible_difference(&mut s, with_public, base, Some((lo, size, lo)), "pub");
        assert_eq!(s.last_ram_diff_stats().finite_diff_fired, 1);
        assert!(matches!(s.check_sat_assuming(&[d_pub]), SolveResult::Sat(_)));
        Ok(())
    }
}
