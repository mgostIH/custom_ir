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
//! Calls follow an explicit
//! [`CallContract`] (rejected without one). Floating-point operations are exact; traps,
//! floating-point ones included, are rejected unless no input reaches them.
//!
//! Loops are unrolled up to [`RamLimits::max_blocks`] block entries per path. A path cut by
//! a budget makes the check inconclusive (an error), never an equivalence. Counterexamples
//! are replayed concretely in `ir-eval` before they are returned.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use ir_core::{
    ast::{self, Access, BlockId, Bits, Edge, Endian, Function, Op, Operand, RegId, ValueId, Width},
    provenance::Address,
    verify::verify,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use ir_passes::inline::{CalleeReturn, inline_call};
use sat_smt::{Config, Model, SolveResult, Solver, Term, Terms};

use super::ObservationKind;
use crate::frontier::{Depths, Frontier, back_edge, rpo_ranks};
use crate::word::{self, bits_of, is_set};
use crate::compare::{Fault, Side};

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
pub struct RamContract {
    pub private_stack: Option<PrivateStack>,
    /// How `call` terminators behave; `None` rejects them.
    pub calls: Option<CallContract>,
}

/// What a `call` does: run a supplied callee body, or (opted in) act as an opaque call.
/// A call matching neither is rejected.
#[derive(Clone, Debug, Default)]
pub struct CallContract {
    /// Callee bodies by direct target. A call to one runs the body in place, on the same
    /// registers and RAM: the body takes no parameters, a `ret` (without values) returns
    /// to the call's continuation, an `indirect_jump` leaves the whole function, and its
    /// own calls follow this contract.
    pub bodies: BTreeMap<Address, Function>,
    /// Every other call, when set.
    pub opaque: Option<OpaqueCalls>,
}

/// Calls into unknown code as ordered observations. The callee's effect depends only on
/// its target, the `arguments` registers and the RAM outside the private frame at the
/// call; it neither reads nor writes the private frame at or above the stack pointer at
/// the call (the caller publishes no frame address to it, as under `AbiPrivateLocals`).
/// The call is observed with exactly those inputs, in order with the other host events.
/// Afterwards the `preserved` registers and the frame bytes still allocated at the call
/// (`[sp, entry sp)`, which must lie at a constant offset) keep their values; every other
/// register and byte holds a fresh value, shared by both sides at the same event ordinal.
/// Without a private stack, all of RAM is observed and replaced.
#[derive(Clone, Debug, Default)]
pub struct OpaqueCalls {
    pub arguments: BTreeSet<RegId>,
    pub preserved: BTreeSet<RegId>,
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
    Fault,
}

/// What a host observes of one run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RamOutcome {
    pub exit: RamExit,
    /// Final register bank; empty after a fault.
    pub registers: BTreeMap<RegId, Bits>,
    /// Ordered non-memory events with their written value, if any (`Call` for an opaque
    /// call, detailed in `calls`).
    pub events: Vec<(ObservationKind, Option<Bits>)>,
    /// State observed by input reads, device events and barriers, keyed by event ordinal.
    pub host_state: BTreeMap<usize, RamHostState>,
    /// The opaque calls, in order.
    pub calls: Vec<RamCall>,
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

/// An opaque call as the callee sees it (see [`OpaqueCalls`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RamCall {
    pub target: Address,
    /// The argument registers present in the register bank, in register order.
    pub arguments: Vec<Bits>,
    /// Bytes outside the private frame at the call, at every address either run touched.
    pub memory: BTreeMap<u64, u8>,
}

/// The state an opaque call leaves behind, before the preserved registers and frame
/// bytes are put back.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RamCallResult {
    pub registers: BTreeMap<RegId, Bits>,
    /// These bytes, and `default_byte` everywhere else.
    pub memory: BTreeMap<u64, u8>,
    pub default_byte: u8,
}

#[derive(Clone, Debug)]
pub struct RamCounterexample {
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
    /// Opaque call results by event ordinal.
    pub call_results: BTreeMap<usize, RamCallResult>,
    pub left: RamOutcome,
    pub right: RamOutcome,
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
    verify(left).map_err(|e| format!("left: {e}"))?;
    verify(right).map_err(|e| format!("right: {e}"))?;
    if left.params.iter().map(|p| p.width).ne(right.params.iter().map(|p| p.width)) {
        return Err("function parameter widths differ".into());
    }
    if left.returns != right.returns {
        return Err("function return widths differ".into());
    }
    let no_bodies = BTreeMap::new();
    let bodies = contract.calls.as_ref().map_or(&no_bodies, |calls| &calls.bodies);
    for (target, body) in bodies {
        verify(body).map_err(|e| format!("callee at {:#x}: {e}", target.pc))?;
    }
    let (left_run, right_run) = (inline_bodies(left, bodies, limits)?, inline_bodies(right, bodies, limits)?);
    let mut bank = BTreeMap::new();
    for f in [&left_run, &right_run] {
        registers(f, &mut bank)?;
    }
    if let Some(stack) = contract.private_stack {
        if !stack.alignment.is_power_of_two() {
            return Err("stack alignment must be a power of two".into());
        }
        bank.entry(stack.sp).or_insert(Width::B32);
    }
    let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..Config::default() };
    let mut engine = Engine::new(Solver::with_config(config), left, &bank, contract)?;
    let sides = [engine.run(&left_run, limits)?, engine.run(&right_run, limits)?];
    let [l, r] = &sides;
    let s = &mut engine.s;
    let covered = s.and2(l.covered, r.covered);
    let incomplete = s.not(covered);
    let different = engine_difference(s, l, r, engine.window);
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
    let (witness, _) = engine.witness(&model, [left, right], bodies, limits, None)?;
    if witness.left == witness.right {
        return Err("RAM equivalence model did not replay as a difference".into());
    }
    Ok(Some(witness))
}

/// `f` with every call to a supplied body inlined, nested calls included. More inlined
/// calls than the block budget (a recursive callee, say) are an error.
fn inline_bodies(f: &Function, bodies: &BTreeMap<Address, Function>, limits: RamLimits) -> Result<Function, String> {
    let mut f = f.clone();
    for _ in 0..=limits.max_blocks {
        let call = f.blocks.iter().enumerate().find_map(|(index, block)| match &block.term {
            ast::Term::Call { context: Operand::Imm(context), target: Operand::Imm(target), .. } => {
                // The address `ir-eval` dispatches to.
                let address = Address { context: ast::ContextId(context.low_u64() as u32), pc: target.low_u64() };
                Some((BlockId(u32::try_from(index).ok()?), bodies.get(&address)?))
            }
            ast::Term::Call { .. } | ast::Term::Jump(_) | ast::Term::BranchIf { .. } | ast::Term::IndirectJump { .. }
            | ast::Term::Return(_) | ast::Term::TrapExit(_) => None,
        });
        let Some((at, body)) = call else { return Ok(f) };
        f = inline_call(&f, at, body, CalleeReturn::Ret)?.function;
    }
    Err("RAM equivalence incomplete: callee inlining exceeds the block budget".into())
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

const BYTE_STORE_BUDGET: &str = "RAM equivalence inconclusive: byte-store term budget exhausted";

fn reserve_byte_stores(s: &Solver, count: u64) -> Result<(), String> {
    // Reserve room for the four ordinary construction steps per byte: the byte
    // value, offset, address arithmetic, and array store. Rewrites can use more
    // terms; each lowering loop also stops as soon as the store is over its limit.
    let remaining = s.config().term_limit.saturating_sub(s.len() as u64);
    if count * 4 > remaining {
        return Err(BYTE_STORE_BUDGET.into());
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

#[derive(Clone)]
struct State {
    path: Term,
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

    /// Folds in `other`, which reached the same point along a disjoint path with as many
    /// events: each differing term becomes `ite(other.path, theirs, ours)`. Values
    /// defined on only one side are dropped; verified SSA makes every value used later
    /// dominate the join. Hands `other` back when the register sets differ.
    fn join(&mut self, s: &mut Terms, other: State) -> Result<(), State> {
        if !self.registers.keys().eq(other.registers.keys()) {
            return Err(other);
        }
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
        Ok(())
    }
}

/// One ordered host event: its tag, its values (including any observed registers,
/// as separate words) and live RAM. A missing value counts as a zero bit.
#[derive(Clone)]
struct Observed {
    tag: Term,
    values: Vec<Term>,
    ram: Term,
}

impl Observed {
    /// Folds in `other`, from the disjoint `path` (see [`merge`]).
    fn merge(&mut self, s: &mut Terms, path: Term, other: Observed) {
        merge(s, path, &mut self.tag, other.tag);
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
}

/// `(epoch, rank, events)`: see [`crate::frontier`].
type Key = (usize, usize, usize);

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
    fn enter(&mut self, s: &mut Terms, f: &Function, (from, epoch, mut depths): (usize, usize, Depths), mut state: State, edge: &Edge) {
        if is_false(s, state.path) {
            return;
        }
        let block = edge.block.0 as usize;
        // Evaluate all incoming values before replacing any parameter (including loop phis).
        let args: Vec<_> = edge.args.iter().map(|arg| state.operand(s, arg)).collect();
        state.values.extend(f.blocks[block].params.iter().map(|p| p.id).zip(args));
        let epoch = epoch + usize::from(back_edge(&self.rank, from, block));
        depths.step();
        self.push(s, Cursor { state, depths, block, epoch });
    }

    /// Queues `cursor`, merged into a waiting state at the same point if allowed and
    /// possible; the part of its path over the block budget is clipped first.
    fn push(&mut self, s: &mut Terms, mut cursor: Cursor) {
        if !cursor.depths.clip(s, self.max_blocks, &mut cursor.state.path, &mut self.clipped) {
            return;
        }
        let key = (cursor.epoch, self.rank[cursor.block], cursor.state.events.len());
        if !self.merge {
            self.frontier.push_unmerged(key, cursor);
            return;
        }
        self.frontier.insert(key, cursor, |queued, cursor| {
            let (ours, theirs) = (queued.state.path, cursor.state.path);
            match queued.state.join(s, cursor.state) {
                Ok(()) => {
                    queued.depths.join(s, ours, theirs, cursor.depths);
                    None
                }
                Err(state) => Some(Cursor { state, ..cursor }),
            }
        });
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
struct Summary {
    /// States stopped at a relational cut, separate from terminal observations.
    cut: Option<State>,
    covered: Term,
    clipped: Term,
    /// 0 return, 1 indirect jump, 2 fault.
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

struct Engine {
    s: Solver,
    params: Vec<Term>,
    initial: BTreeMap<RegId, Term>,
    memory: Term,
    /// Host read values by (ordinal, width), shared by both sides.
    reads: BTreeMap<(usize, Width), Term>,
    /// Post-event registers for devices and barriers, shared by ordinal.
    host_registers: BTreeMap<usize, BTreeMap<RegId, Term>>,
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
    opaque: Option<OpaqueCalls>,
    /// Registers and RAM after the opaque call at each event ordinal, shared by both sides.
    after_calls: BTreeMap<usize, (BTreeMap<RegId, Term>, Term)>,
    /// Targets of the supplied callee bodies (see `CallContract::bodies`).
    bodies: Vec<Address>,
    /// Relational segments use independent host replies after the cut.
    induction_step: bool,
    /// Path-guarded conditions where a symbolic load selected an unconstrained large-image array.
    abstract_image_hits: Vec<Term>,
}

impl Engine {
    fn new(mut s: Solver, left: &Function, bank: &BTreeMap<RegId, Width>, contract: &RamContract) -> Result<Self, String> {
        let params = left.params.iter().enumerate()
            .map(|(i, p)| s.declare_bv(&format!("arg{i}"), u32::from(p.width.bits()))).collect();
        let initial: BTreeMap<RegId, Term> = bank.iter()
            .map(|(&id, w)| (id, s.declare_bv(&format!("r{}", id.0), u32::from(w.bits())))).collect();
        let memory = s.declare_array("ram", 64, 8);
        let mut domain = s.tt();
        let window = match contract.private_stack {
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
                let aligned = s.aligned(sp, stack.alignment);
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
            relaxed: s.tt(), s, params, initial, memory, reads: BTreeMap::new(), tags: HashMap::new(), domain, window,
            canonical_48: false,
            host_registers: BTreeMap::new(),
            deps: window.map(|(_, _, sp)| SpDeps { sp, memo: HashMap::new() }),
            sp_reg: contract.private_stack.map(|stack| stack.sp),
            opaque: contract.calls.as_ref().and_then(|calls| calls.opaque.clone()),
            after_calls: BTreeMap::new(),
            bodies: contract.calls.as_ref().map(|calls| calls.bodies.keys().copied().collect()).unwrap_or_default(),
            induction_step: false,
            abstract_image_hits: Vec::new(),
        })
    }

    fn tag(&mut self, kind: ObservationKind) -> Term {
        let next = self.tags.len() as u64;
        let tag = *self.tags.entry(kind).or_insert(next);
        self.s.bv_u64(tag, 64)
    }

    fn read_value(&mut self, ordinal: usize, width: Width) -> Term {
        *self.reads.entry((ordinal, width)).or_insert_with(|| {
            let prefix = if self.induction_step { "step" } else { "host" };
            let value = self.s.declare_bv(&format!("{prefix}{ordinal}_{}", width.bits()), u32::from(width.bits()));
            if let Some(deps) = &mut self.deps {
                deps.memo.insert(value, true);
            }
            value
        })
    }

    fn host_event(&mut self, state: &mut State, kind: ObservationKind, value: Option<Term>) {
        let tag = self.tag(kind);
        let clobber = host_clobbers(kind);
        let mut values = Vec::with_capacity(usize::from(value.is_some()) + if clobber { state.registers.len() } else { 0 });
        values.extend(value);
        if clobber {
            let ordinal = state.events.len();
            let replacements = self.host_registers.entry(ordinal).or_insert_with(|| {
                self.initial.iter().map(|(&id, &r)| {
                    let width = self.s.width(r);
                    let prefix = if self.induction_step { "step" } else { "host" };
                    let after = self.s.declare_bv(&format!("{prefix}{ordinal}_r{}", id.0), width);
                    if let Some(deps) = &mut self.deps {
                        deps.memo.insert(after, true);
                    }
                    (id, after)
                }).collect()
            });
            for (id, register) in &mut state.registers {
                values.push(std::mem::replace(register, replacements[id]));
            }
        }
        state.events.push(Observed { tag, values, ram: state.memory });
    }

    /// Fresh registers and RAM after the opaque call at `ordinal`.
    fn after_call(&mut self, ordinal: usize) -> (BTreeMap<RegId, Term>, Term) {
        let (s, initial) = (&mut self.s, &self.initial);
        self.after_calls.entry(ordinal).or_insert_with(|| {
            let registers = initial.iter().map(|(&id, &r)| {
                let width = s.width(r);
                (id, s.declare_bv(&format!("call{ordinal}_r{}", id.0), width))
            }).collect();
            (registers, s.declare_array(&format!("call{ordinal}_ram"), 64, 8))
        }).clone()
    }

    /// Applies an opaque call (see [`OpaqueCalls`]) to `state`: records the observation
    /// and installs the shared post-call registers and RAM. Returns `false` for a call
    /// outside the model that no input reaches (the path ends there).
    fn opaque_call(&mut self, state: &mut State, context: Term, target: Term) -> Result<bool, String> {
        let Some(opaque) = self.opaque.clone() else { return Err("RAM equivalence does not model calls".into()) };
        let kept = match self.frame_at_call(state) {
            Ok(kept) => kept,
            Err(what) => {
                self.unreachable_or(state.path, &what)?;
                return Ok(false);
            }
        };
        let ordinal = state.events.len();
        let s = &mut self.s;
        let context = low(s, context, 32);
        let target = low(s, target, 64);
        let mut values = vec![context, target];
        for id in &opaque.arguments {
            if let Some(&argument) = state.registers.get(id) {
                values.push(argument);
            }
        }
        let tag = self.tag(ObservationKind::Call);
        state.events.push(Observed { tag, values, ram: state.memory });
        let (registers, fresh) = self.after_call(ordinal);
        let s = &mut self.s;
        let mut ram = fresh;
        if let Some((kept, entry)) = kept {
            reserve_byte_stores(s, kept)?;
            for k in 1..=kept {
                let offset = s.bv_u64(k, 64);
                let at = s.bvsub(entry, offset);
                let byte = s.select(state.memory, at);
                ram = s.store(ram, at, byte);
                if s.over_limit() {
                    return Err(BYTE_STORE_BUDGET.into());
                }
            }
        }
        state.memory = ram;
        for (id, value) in &mut state.registers {
            if !opaque.preserved.contains(id) {
                *value = registers[id];
            }
        }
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
    fn unreachable_or(&mut self, path: Term, what: &str) -> Result<(), String> {
        match self.s.check_sat_assuming(&[self.domain, path]) {
            SolveResult::Unsat(_) => Ok(()),
            SolveResult::Sat(_) => Err(what.into()),
            SolveResult::Unknown(reason) => {
                Err(format!("RAM equivalence inconclusive: {reason}, deciding whether a path reaches this: {what}"))
            }
        }
    }

    /// Where a call to `(context, target)` goes to a supplied callee body, at the
    /// address `ir-eval` dispatches to (the low 32 and 64 bits).
    fn names_body(&mut self, context: Term, target: Term) -> Term {
        let s = &mut self.s;
        let (context, target) = (low(s, context, 32), low(s, target, 64));
        let hits: Vec<Term> = self.bodies.iter().map(|body| {
            let (body_context, body_target) = (s.bv_u64(u64::from(body.context.0), 32), s.bv_u64(body.pc, 64));
            let same_context = s.eq(context, body_context);
            let same_target = s.eq(target, body_target);
            s.and2(same_context, same_target)
        }).collect();
        s.or(&hits)
    }

    /// A transfer of `count` bytes at 64-bit `address`. Returns the fault condition.
    /// `branched`: the path took a branch on the entry stack pointer (see `PrivateStack`).
    fn access(&mut self, path: Term, address: Term, raw: Term, branched: bool, access: Access) -> Result<Term, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(format!("unsupported memory access {access:?}"));
        }
        let count = u64::from(access.width.bits() / 8);
        let s = &mut self.s;
        let aligned = s.aligned(address, u64::from(access.align));
        let wide = s.zext(address, 1);
        let last = s.bv_u64(count - 1, 65);
        let end = s.bvadd(wide, last);
        let carry = s.extract(end, 64, 64);
        let wraps = is_set(s, carry);
        if self.canonical_48 {
            let last = s.extract(end, 63, 0);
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

    fn run(&mut self, f: &Function, limits: RamLimits) -> Result<Summary, String> {
        self.segment(f, limits, None, None, None)
    }

    fn segment(&mut self, f: &Function, limits: RamLimits, header: Option<usize>, resume: Option<State>,
        comparison: Option<(&Side<'_>, Option<Term>)>,
    ) -> Result<Summary, String> {
        let s = &mut self.s;
        let none = s.ff();
        let zero2 = s.bv_u64(RETURN, 2);
        let mut summary = Summary {
            cut: None,
            covered: none, clipped: none, kind: zero2, returns: Vec::new(), context: s.bv_zero(32), target: s.bv_zero(64),
            registers: self.initial.values().copied().collect(), memory: self.memory, events: Vec::new(),
        };
        let mut stepping = resume.is_some();
        let first = if stepping { header.expect("resume at cut") } else { 0 };
        let start = resume.unwrap_or_else(|| State {
            path: s.tt(), registers: self.initial.clone(), memory: self.memory, events: Vec::new(), sp_branched: false,
            values: f.params.iter().map(|p| p.id).zip(self.params.iter().copied()).collect(),
        });
        let mut paths = Paths {
            frontier: Frontier::new(), rank: rpo_ranks(f), clipped: none, max_blocks: limits.max_blocks,
            remaining: limits.max_states, merge: self.deps.is_none(),
        };
        let depths = Depths::new(s, 1);
        paths.push(s, Cursor { state: start, block: first, depths, epoch: 0 });
        let lookup_cost = comparison.map_or(0, |(side, _)| side.lookup_cost());
        let mut work = 0usize;
        'path: while let Some(Cursor { mut state, block, depths, epoch }) = paths.pop(&mut self.s) {
            if header == Some(block) && !stepping {
                if let Some(cut) = &mut summary.cut {
                    if cut.events.len() != state.events.len() || cut.join(&mut self.s, state).is_err() {
                        return Err("non-lockstep paths to cut".into());
                    }
                } else {
                    summary.cut = Some(state);
                }
                continue;
            }
            stepping = false;
            let body = &f.blocks[block];
            if comparison.is_some() {
                work = work.saturating_add(body.insts.len() + state.events.len() + state.values.len() + state.registers.len());
                if work > 250_000 || self.s.over_limit() {
                    return Err("segment work budget exhausted".into());
                }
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
                        // The comparison domain excludes immutable bytes throughout
                        // [entry SP - frame, entry SP + 8). Only skip image lookup
                        // when the entire access has a proved constant displacement.
                        let overlay = comparison.filter(|_| !self.window.is_some_and(|(lo, size, _)| {
                            let offset = self.s.bvsub(address, lo);
                            self.s.bv_value(offset).is_some_and(|v| {
                                u128::from(v.low_u64()) + u128::from(access.width.bits() / 8) <= u128::from(size) + 8
                            })
                        }));
                        let write = matches!(inst.op, Op::WriteMem(_));
                        if let Some((side, _)) = overlay {
                            let bytes = usize::from(access.width.bits() / 8);
                            let spans = side.image.0.len();
                            if write {
                                work = work.saturating_add(spans);
                                let overlap = side.overlap(&mut self.s, address, bytes);
                                fault = self.s.or2(fault, overlap);
                            } else {
                                work = work.saturating_add(bytes.saturating_mul(lookup_cost));
                            }
                            if work > 250_000 { return Err("table work budget exhausted".into()); }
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
                        let count = usize::from(access.width.bits() / 8);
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
                                    return Err(BYTE_STORE_BUDGET.into());
                                }
                            }
                        } else {
                            let mut value: Option<Term> = None;
                            let mut hits = Vec::new();
                            for i in (0..count).rev() {
                                let k = match access.endian { Endian::Little => i, Endian::Big => count - 1 - i } as u64;
                                let offset = s.bv_u64(k, 64);
                                let at = s.bvadd(address, offset);
                                let byte = match overlay {
                                    Some((side, image)) => {
                                        let (byte, hit) = side.load(s, at, state.memory, image);
                                        if let Some(hit) = hit {
                                            let guarded = s.and2(state.path, hit);
                                            hits.push(guarded);
                                        }
                                        byte
                                    }
                                    None => s.select(state.memory, at),
                                };
                                value = Some(match value { None => byte, Some(high) => s.concat(high, byte) });
                            }
                            self.abstract_image_hits.extend(hits);
                            let value = value.ok_or("empty memory access")?;
                            state.values.insert(inst.results[0].id, value);
                        }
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
                    Op::Havoc(_) => return Err("SAT equivalence compares executions; havoc leaves a value no execution determines".into()),
                    Op::DeviceWrite(id, width) => {
                        let value = state.operand(s, &inst.args[0]);
                        self.host_event(&mut state, ObservationKind::DeviceWrite(*id, *width), Some(value));
                    }
                    Op::Barrier(reason) => {
                        self.host_event(&mut state, ObservationKind::Barrier(*reason), None);
                    }
                    Op::Trap(_) => {
                        self.unreachable_or(state.path, "RAM equivalence does not model trap events")?;
                        continue 'path;
                    }
                    Op::Fp(fp) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(s, a)).collect();
                        match word::lower_fp(s, *fp, &args) {
                            Ok(lowered) => {
                                let trap = s.or2(lowered.rounding_trap, lowered.subnormal_trap);
                                let trapping = s.and2(state.path, trap);
                                self.unreachable_or(trapping, "RAM equivalence does not model floating-point traps")?;
                                let s = &mut self.s;
                                let completes = s.not(trap);
                                state.path = s.and2(state.path, completes);
                                state.values.extend(inst.results.iter().map(|r| r.id).zip(lowered.results));
                            }
                            Err(what) => {
                                self.unreachable_or(state.path, &format!("RAM equivalence: {what}"))?;
                                continue 'path;
                            }
                        }
                    }
                    pure @ (Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                    | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(s, a)).collect();
                        match word::lower(s, pure, &args) {
                            Ok(values) => state.values.extend(inst.results.iter().map(|r| r.id).zip(values)),
                            Err(what) => {
                                self.unreachable_or(state.path, &format!("RAM equivalence: {what}"))?;
                                continue 'path;
                            }
                        }
                    }
                }
                if comparison.is_some() && (self.s.over_limit() || state.events.len() > 256
                    || state.events.len().saturating_mul(state.registers.len()) > 65_536) {
                    return Err("term or host snapshot budget exhausted".into());
                }
                if is_false(&self.s, state.path) {
                    continue 'path;
                }
            }
            let s = &mut self.s;
            match &body.term {
                ast::Term::Jump(edge) => paths.enter(s, f, (block, epoch, depths), state, edge),
                ast::Term::BranchIf { cond, yes, no } => {
                    let cond = state.operand(s, cond);
                    let cond = is_set(s, cond);
                    state.sp_branched |= self.deps.as_mut().is_some_and(|deps| deps.derived(&self.s, cond));
                    let s = &mut self.s;
                    let not_cond = s.not(cond);
                    let mut other = state.clone();
                    other.path = s.and2(state.path, not_cond);
                    state.path = s.and2(state.path, cond);
                    paths.enter(s, f, (block, epoch, depths.clone()), other, no);
                    paths.enter(s, f, (block, epoch, depths), state, yes);
                }
                ast::Term::Return(values) => {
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
                    finish(s, &mut summary, state, JUMP, &[], Some((context, target)));
                }
                ast::Term::Call { context, target, continuation } => {
                    if self.opaque.is_none() {
                        let unmodeled = "RAM equivalence does not model calls without a callee contract";
                        self.unreachable_or(state.path, unmodeled)?;
                        continue;
                    }
                    let (context, target) = (state.operand(s, context), state.operand(s, target));
                    // Bodies replaced calls with immediate targets; a computed target
                    // that names one would run that body, which is not modeled here.
                    let named = self.names_body(context, target);
                    if !is_false(&self.s, named) {
                        let reached = self.s.and2(state.path, named);
                        self.unreachable_or(reached, "RAM equivalence: a computed call target may name a callee body")?;
                        let elsewhere = self.s.not(named);
                        state.path = self.s.and2(state.path, elsewhere);
                    }
                    if !self.opaque_call(&mut state, context, target)? {
                        continue;
                    }
                    paths.enter(&mut self.s, f, (block, epoch, depths), state, continuation);
                }
                ast::Term::TrapExit(_) => {
                    self.unreachable_or(state.path, "RAM equivalence does not model trap exits")?;
                }
            }
        }
        summary.clipped = paths.clipped;
        Ok(summary)
    }

    fn witness(
        &self, model: &Model, functions: [&Function; 2], bodies: &BTreeMap<Address, Function>, limits: RamLimits,
        comparison: Option<&crate::compare::Contract>,
    ) -> Result<(RamCounterexample, [Option<Fault>; 2]), String> {
        self.witness_until(model, functions, bodies, limits, comparison, None)
    }

    fn witness_until(
        &self, model: &Model, functions: [&Function; 2], bodies: &BTreeMap<Address, Function>, limits: RamLimits,
        comparison: Option<&crate::compare::Contract>, stop_at: Option<[usize; 2]>,
    ) -> Result<(RamCounterexample, [Option<Fault>; 2]), String> {
        let s: &Terms = &self.s;
        let value = |t: Term| -> Result<Bits, String> {
            bits_of(&model.eval_bv(s, t).ok_or("missing model value")?)
        };
        let array = |t: Term| -> (BTreeMap<u64, u8>, u8) {
            let ram = model.array(t);
            let bytes = ram.map(|m| m.entries.iter().map(|(k, v)| (k.low_u64(), v.low_u64() as u8)).collect());
            (bytes.unwrap_or_default(), ram.and_then(|m| m.default.as_ref()).map_or(0, |v| v.low_u64() as u8))
        };
        let inputs = self.params.iter().map(|&t| value(t)).collect::<Result<Vec<_>, _>>()?;
        let registers = self.initial.iter().map(|(&id, &t)| Ok((id, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let host_reads = self.reads.iter().map(|(&key, &t)| Ok((key, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let host_registers = self.host_registers.iter().map(|(&ordinal, after)| {
            let registers = after.iter().map(|(&id, &t)| Ok((id, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
            Ok((ordinal, registers))
        }).collect::<Result<BTreeMap<_, _>, String>>()?;
        let (mut memory, default_byte) = array(self.memory);
        if let Some(c) = comparison {
            // No mutable input at addresses shadowed in both images.
            memory.retain(|&addr, _| c.sides.iter().any(|side| side.byte(addr).is_none()));
        }
        let window = match self.window {
            Some((lo, size, _)) => Some((model.eval_bv(s, lo).ok_or("missing frame bound")?.low_u64(), size)),
            None => None,
        };
        let call_results = self.after_calls.iter().map(|(&ordinal, (after, ram))| {
            let registers = after.iter().map(|(&id, &t)| Ok((id, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
            let (memory, default_byte) = array(*ram);
            Ok((ordinal, RamCallResult { registers, memory, default_byte }))
        }).collect::<Result<BTreeMap<_, _>, String>>()?;
        let widest = functions.into_iter().chain(bodies.values()).flat_map(|f| &f.blocks).map(|b| b.insts.len()).max();
        let fuel = limits.max_blocks.saturating_mul(1 + widest.unwrap_or(0));
        let calls = CallReplay {
            opaque: self.opaque.as_ref(), results: &call_results,
            frame: window.map(|(lo, size)| (lo.wrapping_add(size), size)), sp: self.sp_reg,
        };
        let initial_ram = ReplayRam { bytes: Rc::new(memory.clone()), default: default_byte };
        let sides = comparison.map_or([None; 2], |c| c.sides.each_ref().map(Some));
        let mut hosts = sides.map(|side| Host {
            memory: initial_ram.clone(), registers: registers.clone(), reads: &host_reads, host_registers: &host_registers,
            events: Vec::new(), fault: None, side, canonical_48: self.canonical_48,
            calls: &calls, seen_calls: Vec::new(), seen_host: BTreeMap::new(),
        });
        let mut exits = Vec::new();
        for (i, (f, host)) in functions.into_iter().zip(&mut hosts).enumerate() {
            let cut = stop_at.map(|cuts| BlockId(cuts[i] as u32));
            exits.push(replay(f, bodies, &inputs, host, fuel, cut)?);
        }
        if comparison.is_some() {
            let events = hosts.iter().map(|h| h.events.len()).sum::<usize>();
            let bytes = hosts.iter().map(|h| h.memory.bytes.len()).sum::<usize>();
            if (events + 2).saturating_mul(bytes) > 250_000 { return Err("replay snapshot budget exhausted".into()); }
        }
        let visible = |a: u64| window.is_none_or(|(lo, size)| a.wrapping_sub(lo) >= size);
        let touched: BTreeSet<u64> = hosts.iter()
            .flat_map(|h| std::iter::once(&h.memory)
                .chain(h.seen_calls.iter().map(|call| &call.memory))
                .chain(h.seen_host.values().map(|(memory, _)| memory)))
            .flat_map(|ram| ram.bytes.keys().copied())
            .filter(|&a| visible(a)).collect();
        let [l, r] = hosts;
        let faults = [l.fault, r.fault];
        let [le, re]: [RamExit; 2] = exits.try_into().map_err(|_| "missing replay exit")?;
        let outcome = |host: Host<'_>, exit: RamExit| {
            let memory = host.memory.at(&touched);
            let calls = host.seen_calls.into_iter().map(|call| RamCall {
                target: call.target,
                arguments: call.arguments,
                memory: call.memory.at(&touched),
            }).collect();
            let host_state = host.seen_host.into_iter().map(|(ordinal, (memory, registers))| {
                (ordinal, RamHostState { registers, memory: memory.at(&touched) })
            }).collect();
            let registers = if exit == RamExit::Fault { BTreeMap::new() } else { host.registers };
            RamOutcome { exit, registers, events: host.events, host_state, calls, memory }
        };
        let (left, right) = (outcome(l, le), outcome(r, re));
        Ok((RamCounterexample { inputs, registers, memory, default_byte, host_reads, host_registers, call_results, left, right }, faults))
    }
}

// For a non-wrapping interval the endpoints must lie in the same canonical half.
fn canonical_interval(s: &mut Terms, start: Term, end: Term) -> Term {
    let low_max = s.bv_u64((1 << 47) - 1, 64);
    let high_min = s.bv_u64(u64::MAX << 47, 64);
    let low = s.bvule(end, low_max);
    let high = s.bvuge(start, high_min);
    s.or2(low, high)
}

fn canonical_address(address: u64) -> bool {
    ((address << 16) as i64 >> 16) as u64 == address
}

/// Runs `f` on `host`: a call to a supplied body runs the body until its `ret`; any other
/// call goes to the host.
fn replay(f: &Function, bodies: &BTreeMap<Address, Function>, inputs: &[Bits], host: &mut Host<'_>, fuel: usize, stop_at: Option<BlockId>) -> Result<RamExit, String> {
    let mut stack = vec![Executable::new(f)?.start(inputs)?];
    for _ in 0..fuel {
        let at_root = stack.len() == 1;
        let machine = stack.last_mut().ok_or("RAM replay lost its call stack")?;
        if at_root
            && let Some(cut) = stop_at
            && matches!(machine.site(), Some(ir_core::provenance::Site::Inst(b, 0) | ir_core::provenance::Site::Term(b)) if b == cut)
        {
            return Ok(RamExit::Return(Vec::new()));
        }
        let step = match machine.step(host) {
            Ok(step) => step,
            Err(_) if host.fault.is_some() => return Ok(RamExit::Fault),
            Err(error) => return Err(format!("RAM replay failed: {error}")),
        };
        match step {
            Step::Advanced(_) => {}
            Step::Exit(Exit::Return(values)) => {
                if stack.len() == 1 {
                    return Ok(RamExit::Return(values));
                }
                stack.pop();
            }
            Step::Exit(Exit::IndirectJump(address)) => {
                if host.canonical_48 && !canonical_address(address.pc) {
                    return Err("RAM replay: noncanonical near target".into());
                }
                return Ok(RamExit::IndirectJump(address));
            }
            Step::Exit(Exit::Call(target)) => match bodies.get(&target) {
                Some(body) => stack.push(Executable::new(body)?.start(&[])?),
                None => host.call(target)?,
            },
            Step::Exit(Exit::Trap(_)) => return Err("RAM replay reached an unmodeled exit".into()),
        }
    }
    Err("RAM replay failed: execution fuel exhausted".into())
}

/// What replay needs to apply an opaque call.
struct CallReplay<'a> {
    opaque: Option<&'a OpaqueCalls>,
    results: &'a BTreeMap<usize, RamCallResult>,
    /// Entry stack pointer and frame size of a private stack.
    frame: Option<(u64, u64)>,
    sp: Option<RegId>,
}

/// An opaque call as replay saw it, with the whole RAM at the call.
struct SeenCall {
    target: Address,
    arguments: Vec<Bits>,
    memory: ReplayRam,
}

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
fn visible_difference(s: &mut Terms, a: Term, b: Term, window: Option<(Term, u64, Term)>, name: &str) -> Term {
    if a == b {
        return s.ff();
    }
    let k = s.declare_bv(name, 64);
    let (x, y) = (s.select(a, k), s.select(b, k));
    let byte = unequal(s, x, y);
    let visible = match window {
        None => s.tt(),
        Some((lo, size, _)) => {
            let into = s.bvsub(k, lo);
            let size = s.bv_u64(size, 64);
            s.bvuge(into, size)
        }
    };
    s.and2(visible, byte)
}

fn engine_difference(s: &mut Terms, l: &Summary, r: &Summary, window: Option<(Term, u64, Term)>) -> Term {
    let kind = unequal(s, l.kind, r.kind);
    let mut same_kind = Vec::new();
    let returned = {
        let ret = s.bv_u64(RETURN, 2);
        s.eq(l.kind, ret)
    };
    let values: Vec<Term> = l.returns.iter().zip(&r.returns).map(|(&a, &b)| unequal(s, a, b)).collect();
    let values = s.or(&values);
    same_kind.push(s.and2(returned, values));
    let jumped = {
        let jump = s.bv_u64(JUMP, 2);
        s.eq(l.kind, jump)
    };
    let context = unequal(s, l.context, r.context);
    let target = unequal(s, l.target, r.target);
    let exit = s.or2(context, target);
    same_kind.push(s.and2(jumped, exit));
    let faulted = {
        let fault = s.bv_u64(FAULT, 2);
        s.eq(l.kind, fault)
    };
    // Relational mode records the first fault's access tag and address here.
    same_kind.push(s.and2(faulted, exit));
    let regs: Vec<Term> = l.registers.iter().zip(&r.registers).map(|(&a, &b)| unequal(s, a, b)).collect();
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
    if let Some((extra, _)) = long.get(short.len()) {
        same_kind.push(*extra);
    }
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
    memory: ReplayRam,
    registers: BTreeMap<RegId, Bits>,
    reads: &'a BTreeMap<(usize, Width), Bits>,
    host_registers: &'a BTreeMap<usize, BTreeMap<RegId, Bits>>,
    events: Vec<(ObservationKind, Option<Bits>)>,
    fault: Option<Fault>,
    side: Option<&'a Side<'a>>,
    canonical_48: bool,
    calls: &'a CallReplay<'a>,
    seen_calls: Vec<SeenCall>,
    seen_host: BTreeMap<usize, (ReplayRam, BTreeMap<RegId, Bits>)>,
}

impl Host<'_> {
    fn range(&mut self, address: u64, access: Access, write: bool) -> Result<u64, String> {
        let count = u64::from(access.width.bits() / 8);
        let last = address.checked_add(count - 1);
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

    /// An opaque call (see [`OpaqueCalls`]): observed, then the shared result replaces
    /// every register but the preserved ones and all RAM but the frame bytes still
    /// allocated at the call.
    fn call(&mut self, target: Address) -> Result<(), String> {
        let calls = self.calls;
        let opaque = calls.opaque.ok_or("RAM replay reached a call without a callee contract")?;
        let ordinal = self.events.len();
        self.events.push((ObservationKind::Call, None));
        let arguments = opaque.arguments.iter().filter_map(|id| self.registers.get(id).cloned()).collect();
        self.seen_calls.push(SeenCall { target, arguments, memory: self.memory.clone() });
        let result = calls.results.get(&ordinal).ok_or("RAM replay: no result for an opaque call")?;
        let mut kept = BTreeMap::new();
        if let (Some((entry, size)), Some(sp)) = (calls.frame, calls.sp) {
            let at_call = self.registers.get(&sp).ok_or("RAM replay: undefined stack pointer")?;
            let width = u32::from(at_call.width().bits());
            let count = kept_frame(entry.wrapping_sub(at_call.low_u64()), width, size)
                .ok_or("RAM replay: an opaque call with the stack pointer outside the private frame")?;
            for k in 1..=count {
                let address = entry.wrapping_sub(k);
                kept.insert(address, self.memory.byte(address));
            }
        }
        let mut memory: BTreeMap<u64, u8> =
            result.memory.iter().filter(|(address, _)| !kept.contains_key(address)).map(|(&a, &v)| (a, v)).collect();
        memory.extend(kept);
        self.memory = ReplayRam { bytes: Rc::new(memory), default: result.default_byte };
        for (id, value) in &mut self.registers {
            if !opaque.preserved.contains(id) {
                *value = result.registers.get(id).cloned().ok_or("RAM replay: no register result for an opaque call")?;
            }
        }
        Ok(())
    }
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
            Event::Trap(_) => return Err("RAM replay reached an unmodeled trap".into()),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_store_budget_is_checked_before_lowering_bytes() -> Result<(), String> {
        let program = |address: u8| ir_core::text::parse(&format!("fn @wide(%value: bv1024) -> () {{
            entry:
                write_mem[bv1024, le, align=2] {address}:bv64, %value
                ret
        }}"));
        let config = Config { term_limit: 64, ..Config::default() };
        let store = program(0)?;
        let mut engine = Engine::new(Solver::with_config(config), &store, &BTreeMap::new(), &RamContract::default())?;
        let faulting = program(1)?;
        assert!(engine.run(&faulting, RamLimits::default()).is_ok(), "an always-faulting store expands no bytes");
        let error = engine.run(&store, RamLimits::default()).err().ok_or("expected a byte-store budget error")?;
        assert_eq!(error, BYTE_STORE_BUDGET);
        assert!(!engine.s.over_limit(), "the oversized store must not consume the term budget");
        Ok(())
    }
}
