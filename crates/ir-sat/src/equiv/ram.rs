//! RAM-level translation validation over `sat-smt`.
//!
//! Both functions run on one shared, flat, byte-addressed RAM: 64-bit addresses (the low
//! 64 bits of the address operand, as in `ir-eval`), every byte mapped and plain. Loads and
//! stores are state, not observations; the final RAM is compared instead, so passes that
//! forward, remove or promote memory accesses can be checked. An access that is misaligned
//! or wraps the address space faults, which ends the run and exposes RAM but not registers.
//! Input reads, device events and barriers remain ordered observations whose host
//! responses are shared by ordinal. Calls, traps and floating point are rejected.
//!
//! Loops are unrolled up to [`RamLimits::max_blocks`] block entries per path. A path cut by
//! a budget makes the check inconclusive (an error), never an equivalence. Counterexamples
//! are replayed concretely in `ir-eval` before they are returned.
use std::collections::{BTreeMap, HashMap};

use ir_core::{
    ast::{self, Access, Bits, Edge, Endian, Function, Op, Operand, RegId, ValueId, Width},
    provenance::Address,
    verify::verify,
};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use sat_smt::{Config, Model, SolveResult, Solver, Term, Terms};

use super::ObservationKind;
use crate::frontier::{Depths, Frontier, back_edge, rpo_ranks};
use crate::word::{self, bits_of, is_set};

/// The callee-private stack frame `[sp - frame, sp)` below the entry stack pointer, as in
/// `ir_analysis::view::PRIVATE_STACK_CONTRACT`: its final bytes are not observed, and a
/// completed access whose address does not depend on the entry stack pointer never
/// touches it. The checker reads dependence off the address term (it mentions the
/// entry stack pointer) until a path branches on a condition that does: from there on,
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

#[derive(Clone, Copy, Debug, Default)]
pub struct RamContract {
    pub private_stack: Option<PrivateStack>,
}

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
    /// Ordered non-memory events with their written value, if any.
    pub events: Vec<(ObservationKind, Option<Bits>)>,
    /// Final bytes, outside the private frame, at every address either run touched.
    pub memory: BTreeMap<u64, u8>,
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
    let mut bank = BTreeMap::new();
    for f in [left, right] {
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
    let sides = [engine.run(left, limits)?, engine.run(right, limits)?];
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
    let witness = engine.witness(&model, left, right, limits)?;
    if witness.left == witness.right {
        return Err("RAM equivalence model did not replay as a difference".into());
    }
    Ok(Some(witness))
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
    /// (tag, value) per ordered host event.
    events: Vec<(Term, Term)>,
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
    /// events and the same `sp_branched`: each differing term becomes
    /// `ite(choice, theirs, ours)`, `choice` holding on `other`'s path. Values defined on
    /// only one side are dropped; verified SSA makes every value used later dominate the
    /// join. Hands `other` back when the register sets differ.
    ///
    /// Under a private stack, which accesses the contract keeps out of the frame is read
    /// off each path's own address terms. The states then stay apart when a differing
    /// term mentions the entry stack pointer on one side only, and `choice` is a fresh
    /// variable (its definition goes into `defined`), so a merged term mentions the stack
    /// pointer exactly when the terms it chooses between do.
    fn join(&mut self, s: &mut Terms, other: State, deps: Option<&mut SpDeps>, defined: &mut Term) -> Result<(), State> {
        if !self.registers.keys().eq(other.registers.keys()) {
            return Err(other);
        }
        let choice = match deps {
            None => other.path,
            Some(deps) => {
                if !self.same_provenance(s, &other, deps) {
                    return Err(other);
                }
                let choice = s.declare_bool("merge");
                let definition = s.eq(choice, other.path);
                *defined = s.and2(*defined, definition);
                choice
            }
        };
        self.values.retain(|id, _| other.values.contains_key(id));
        let mut ids: Vec<ValueId> = self.values.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            if let Some(ours) = self.values.get_mut(&id) {
                merge(s, choice, ours, other.values[&id]);
            }
        }
        for (id, ours) in &mut self.registers {
            merge(s, choice, ours, other.registers[id]);
        }
        merge(s, choice, &mut self.memory, other.memory);
        for ((tag, value), (their_tag, their_value)) in self.events.iter_mut().zip(other.events) {
            merge(s, choice, tag, their_tag);
            merge(s, choice, value, their_value);
        }
        self.path = s.or2(self.path, other.path);
        Ok(())
    }

    /// Whether every term that differs between the states mentions the entry stack
    /// pointer on both sides or on neither.
    fn same_provenance(&self, s: &Terms, other: &State, deps: &mut SpDeps) -> bool {
        let values = self.values.iter().filter_map(|(id, &ours)| Some((ours, *other.values.get(id)?)));
        let registers = self.registers.iter().map(|(id, &ours)| (ours, other.registers[id]));
        let events = self.events.iter().zip(&other.events)
            .flat_map(|(&(tag, value), &(their_tag, their_value))| [(tag, their_tag), (value, their_value)]);
        let mut pairs = values.chain(registers).chain(events).chain([(self.memory, other.memory)]);
        pairs.all(|(ours, theirs)| ours == theirs || deps.derived(s, ours) == deps.derived(s, theirs))
    }
}

/// Which terms mention the entry stack pointer, memoized (see `PrivateStack`).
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

/// `(epoch, rank, events, sp_branched)`: see [`crate::frontier`].
type Key = (usize, usize, usize, bool);

struct Paths {
    frontier: Frontier<Key, Cursor>,
    rank: Vec<usize>,
    clipped: Term,
    max_blocks: usize,
    remaining: usize,
    /// Definitions of the merge choices (see `State::join`).
    defined: Term,
}

impl Paths {
    /// Follows `edge` out of block `from` (in `epoch`, with the block counts `depths`),
    /// one more block entry on each path, and queues the state.
    fn enter(
        &mut self, s: &mut Terms, deps: &mut Option<SpDeps>, f: &Function,
        (from, epoch, mut depths): (usize, usize, Depths), mut state: State, edge: &Edge,
    ) {
        if is_false(s, state.path) {
            return;
        }
        let block = edge.block.0 as usize;
        // Evaluate all incoming values before replacing any parameter (including loop phis).
        let args: Vec<_> = edge.args.iter().map(|arg| state.operand(s, arg)).collect();
        state.values.extend(f.blocks[block].params.iter().map(|p| p.id).zip(args));
        let epoch = epoch + usize::from(back_edge(&self.rank, from, block));
        depths.step();
        self.push(s, deps, Cursor { state, depths, block, epoch });
    }

    /// Queues `cursor`, merged into a waiting state at the same point if possible; the
    /// part of its path over the block budget is clipped first. States that branched on
    /// the stack pointer stay apart: their path conditions mention the stack pointer, and
    /// so would every merged term, changing which frame assumptions hold.
    fn push(&mut self, s: &mut Terms, deps: &mut Option<SpDeps>, mut cursor: Cursor) {
        if !cursor.depths.clip(s, self.max_blocks, &mut cursor.state.path, &mut self.clipped) {
            return;
        }
        let branched = cursor.state.sp_branched;
        let key = (cursor.epoch, self.rank[cursor.block], cursor.state.events.len(), branched);
        let defined = &mut self.defined;
        self.frontier.insert(key, cursor, |queued, cursor| {
            if branched {
                return Some(cursor);
            }
            let (ours, theirs) = (queued.state.path, cursor.state.path);
            match queued.state.join(s, cursor.state, deps.as_mut(), defined) {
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
    covered: Term,
    clipped: Term,
    /// 0 return, 1 indirect jump, 2 fault.
    kind: Term,
    returns: Vec<Term>,
    context: Term,
    target: Term,
    registers: Vec<Term>,
    memory: Term,
    events: Vec<(Term, Term, Term)>,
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
    tags: HashMap<ObservationKind, u64>,
    domain: Term,
    /// Frame exclusions of accesses after a branch on the entry stack pointer: assumed
    /// only while looking for a difference (see `PrivateStack`).
    relaxed: Term,
    /// `(low, size)` of the private frame over 64-bit addresses, with the entry SP.
    window: Option<(Term, u64, Term)>,
    /// Present with `window`.
    deps: Option<SpDeps>,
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
            deps: window.map(|(_, _, sp)| SpDeps { sp, memo: HashMap::new() }),
        })
    }

    fn tag(&mut self, kind: ObservationKind) -> Term {
        let next = self.tags.len() as u64;
        let tag = *self.tags.entry(kind).or_insert(next);
        self.s.bv_u64(tag, 64)
    }

    fn read_value(&mut self, ordinal: usize, width: Width) -> Term {
        let s = &mut self.s;
        *self.reads.entry((ordinal, width))
            .or_insert_with(|| s.declare_bv(&format!("host{ordinal}_{}", width.bits()), u32::from(width.bits())))
    }

    /// Drops a path that reaches an operation outside the model when no input takes it
    /// (a merged state can carry an arm that no single path reaches); otherwise reports
    /// `what`.
    fn unreachable_or(&mut self, path: Term, defined: Term, what: &str) -> Result<(), String> {
        match self.s.check_sat_assuming(&[self.domain, defined, path]) {
            SolveResult::Unsat(_) => Ok(()),
            SolveResult::Sat(_) | SolveResult::Unknown(_) => Err(what.into()),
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
        let aligned = s.aligned(address, u64::from(access.align));
        let wide = s.zext(address, 1);
        let last = s.bv_u64(count - 1, 65);
        let end = s.bvadd(wide, last);
        let carry = s.extract(end, 64, 64);
        let wraps = is_set(s, carry);
        let misaligned = s.not(aligned);
        let fault = s.or2(misaligned, wraps);
        // An empty frame has nothing to keep other accesses out of.
        if let Some((lo, size, _)) = self.window
            && size != 0
            && !self.deps.as_mut().is_some_and(|deps| deps.derived(&self.s, raw))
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
        let s = &mut self.s;
        let none = s.ff();
        let zero2 = s.bv_u64(RETURN, 2);
        let mut summary = Summary {
            covered: none, clipped: none, kind: zero2, returns: Vec::new(), context: s.bv_zero(32), target: s.bv_zero(64),
            registers: self.initial.values().copied().collect(), memory: self.memory, events: Vec::new(),
        };
        let values = f.params.iter().map(|p| p.id).zip(self.params.iter().copied()).collect();
        let start = State {
            path: s.tt(), values, registers: self.initial.clone(), memory: self.memory, events: Vec::new(),
            sp_branched: false,
        };
        let mut paths = Paths {
            frontier: Frontier::new(), rank: rpo_ranks(f), clipped: none, max_blocks: limits.max_blocks,
            remaining: limits.max_states, defined: s.tt(),
        };
        let depths = Depths::new(s, 1);
        paths.push(s, &mut self.deps, Cursor { state: start, block: 0, depths, epoch: 0 });
        'path: while let Some(Cursor { mut state, block, depths, epoch }) = paths.pop(&mut self.s) {
            let body = &f.blocks[block];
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
                        let fault = self.access(state.path, address, raw, state.sp_branched, *access)?;
                        let s = &mut self.s;
                        let faulted = s.and2(state.path, fault);
                        if !is_false(s, faulted) {
                            let mut stopped = state.clone();
                            stopped.path = faulted;
                            finish(s, &mut summary, stopped, FAULT, &[], None);
                        }
                        let fine = s.not(fault);
                        state.path = s.and2(state.path, fine);
                        let count = usize::from(access.width.bits() / 8);
                        if let Op::WriteMem(_) = inst.op {
                            let value = state.operand(s, &inst.args[1]);
                            for i in 0..count {
                                let shift = 8 * match access.endian { Endian::Little => i, Endian::Big => count - 1 - i } as u32;
                                let byte = s.extract(value, shift + 7, shift);
                                let offset = s.bv_u64(i as u64, 64);
                                let at = s.bvadd(address, offset);
                                state.memory = s.store(state.memory, at, byte);
                            }
                        } else {
                            let mut value: Option<Term> = None;
                            for i in (0..count).rev() {
                                let k = match access.endian { Endian::Little => i, Endian::Big => count - 1 - i } as u64;
                                let offset = s.bv_u64(k, 64);
                                let at = s.bvadd(address, offset);
                                let byte = s.select(state.memory, at);
                                value = Some(match value { None => byte, Some(high) => s.concat(high, byte) });
                            }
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
                        let tag = self.tag(kind);
                        let value = self.read_value(state.events.len(), *width);
                        let none = self.s.bv_zero(1);
                        state.events.push((tag, none));
                        state.values.insert(inst.results[0].id, value);
                    }
                    Op::DeviceWrite(id, width) => {
                        let value = state.operand(s, &inst.args[0]);
                        let tag = self.tag(ObservationKind::DeviceWrite(*id, *width));
                        state.events.push((tag, value));
                    }
                    Op::Barrier(reason) => {
                        let tag = self.tag(ObservationKind::Barrier(*reason));
                        let none = self.s.bv_zero(1);
                        state.events.push((tag, none));
                    }
                    Op::Trap(_) => {
                        self.unreachable_or(state.path, paths.defined, "RAM equivalence does not model trap events")?;
                        continue 'path;
                    }
                    Op::Fp(_) => {
                        self.unreachable_or(state.path, paths.defined, "RAM equivalence does not support floating point")?;
                        continue 'path;
                    }
                    pure @ (Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                    | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                    | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(s, a)).collect();
                        let values = word::lower(s, pure, &args)?;
                        state.values.extend(inst.results.iter().map(|r| r.id).zip(values));
                    }
                }
                if is_false(&self.s, state.path) {
                    continue 'path;
                }
            }
            let s = &mut self.s;
            match &body.term {
                ast::Term::Jump(edge) => paths.enter(s, &mut self.deps, f, (block, epoch, depths), state, edge),
                ast::Term::BranchIf { cond, yes, no } => {
                    let cond = state.operand(s, cond);
                    let cond = is_set(s, cond);
                    state.sp_branched |= self.deps.as_mut().is_some_and(|deps| deps.derived(&self.s, cond));
                    let s = &mut self.s;
                    let not_cond = s.not(cond);
                    let mut other = state.clone();
                    other.path = s.and2(state.path, not_cond);
                    state.path = s.and2(state.path, cond);
                    paths.enter(s, &mut self.deps, f, (block, epoch, depths.clone()), other, no);
                    paths.enter(s, &mut self.deps, f, (block, epoch, depths), state, yes);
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
                    finish(s, &mut summary, state, JUMP, &[], Some((context, target)));
                }
                ast::Term::Call { .. } => {
                    self.unreachable_or(state.path, paths.defined, "RAM equivalence does not model calls")?;
                }
                ast::Term::TrapExit(_) => {
                    self.unreachable_or(state.path, paths.defined, "RAM equivalence does not model trap exits")?;
                }
            }
        }
        summary.clipped = paths.clipped;
        self.domain = self.s.and2(self.domain, paths.defined);
        Ok(summary)
    }

    fn witness(&self, model: &Model, left: &Function, right: &Function, limits: RamLimits) -> Result<RamCounterexample, String> {
        let s: &Terms = &self.s;
        let value = |t: Term| -> Result<Bits, String> {
            bits_of(&model.eval_bv(s, t).ok_or("missing model value")?)
        };
        let inputs = self.params.iter().map(|&t| value(t)).collect::<Result<Vec<_>, _>>()?;
        let registers = self.initial.iter().map(|(&id, &t)| Ok((id, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let host_reads = self.reads.iter().map(|(&key, &t)| Ok((key, value(t)?))).collect::<Result<BTreeMap<_, _>, String>>()?;
        let ram = model.array(self.memory);
        let memory: BTreeMap<u64, u8> = ram.map(|m| m.entries.iter().map(|(k, v)| (k.low_u64(), v.low_u64() as u8)).collect())
            .unwrap_or_default();
        let default_byte = ram.and_then(|m| m.default.as_ref()).map_or(0, |v| v.low_u64() as u8);
        let window = match self.window {
            Some((lo, size, _)) => Some((model.eval_bv(s, lo).ok_or("missing frame bound")?.low_u64(), size)),
            None => None,
        };
        let fuel = limits.max_blocks.saturating_mul(1 + [left, right].iter()
            .flat_map(|f| &f.blocks).map(|b| b.insts.len()).max().unwrap_or(0));
        let mut hosts = [left, right].map(|_| Host {
            memory: memory.clone(), default: default_byte, registers: registers.clone(), reads: &host_reads,
            events: Vec::new(), faulted: false,
        });
        let mut exits = Vec::new();
        for (f, host) in [left, right].into_iter().zip(&mut hosts) {
            let exit = Executable::new(f)?.start(&inputs)?.run(host, fuel);
            exits.push(match exit {
                Ok(Exit::Return(values)) => RamExit::Return(values),
                Ok(Exit::IndirectJump(address)) => RamExit::IndirectJump(address),
                Ok(Exit::Call(_) | Exit::Trap(_)) => return Err("RAM replay reached an unmodeled exit".into()),
                Err(_) if host.faulted => RamExit::Fault,
                Err(error) => return Err(format!("RAM replay failed: {error}")),
            });
        }
        let touched: Vec<u64> = hosts.iter().flat_map(|h| h.memory.keys().copied())
            .filter(|&a| window.is_none_or(|(lo, size)| a.wrapping_sub(lo) >= size)).collect();
        let [l, r] = hosts;
        let [le, re]: [RamExit; 2] = exits.try_into().map_err(|_| "missing replay exit")?;
        let outcome = |host: Host<'_>, exit: RamExit| {
            let memory = touched.iter().map(|&a| (a, host.byte(a))).collect();
            let registers = if exit == RamExit::Fault { BTreeMap::new() } else { host.registers };
            RamOutcome { exit, registers, events: host.events, memory }
        };
        let (left, right) = (outcome(l, le), outcome(r, re));
        Ok(RamCounterexample { inputs, registers, memory, default_byte, host_reads, left, right })
    }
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
    for (i, (tag, value)) in state.events.into_iter().enumerate() {
        if let Some((present, out_tag, out_value)) = summary.events.get_mut(i) {
            *present = s.or2(*present, path);
            merge(s, path, out_tag, tag);
            merge(s, path, out_value, value);
        } else {
            summary.events.push((path, tag, value));
        }
    }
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
    let regs: Vec<Term> = l.registers.iter().zip(&r.registers).map(|(&a, &b)| unequal(s, a, b)).collect();
    let regs = s.or(&regs);
    let live = s.not(faulted);
    same_kind.push(s.and2(live, regs));
    // Some byte outside the private frame differs.
    let k = s.declare_bv("ram_witness", 64);
    let (a, b) = (s.select(l.memory, k), s.select(r.memory, k));
    let byte = unequal(s, a, b);
    let visible = match window {
        None => s.tt(),
        Some((lo, size, _)) => {
            let into = s.bvsub(k, lo);
            let size = s.bv_u64(size, 64);
            s.bvuge(into, size)
        }
    };
    same_kind.push(s.and2(visible, byte));
    for ((lp, lt, lv), (rp, rt, rv)) in l.events.iter().zip(&r.events) {
        let presence = s.xor(*lp, *rp);
        let tag = unequal(s, *lt, *rt);
        let value = unequal(s, *lv, *rv);
        let changed = s.or2(tag, value);
        let changed = s.and2(*lp, changed);
        same_kind.push(s.or2(presence, changed));
    }
    let (long, short) = if l.events.len() >= r.events.len() { (&l.events, &r.events) } else { (&r.events, &l.events) };
    if let Some((extra, _, _)) = long.get(short.len()) {
        same_kind.push(*extra);
    }
    same_kind.push(kind);
    s.or(&same_kind)
}

/// Sparse flat RAM for concrete replay, with the counterexample's host responses.
struct Host<'a> {
    memory: BTreeMap<u64, u8>,
    default: u8,
    registers: BTreeMap<RegId, Bits>,
    reads: &'a BTreeMap<(usize, Width), Bits>,
    events: Vec<(ObservationKind, Option<Bits>)>,
    faulted: bool,
}

impl Host<'_> {
    fn byte(&self, address: u64) -> u8 {
        self.memory.get(&address).copied().unwrap_or(self.default)
    }

    fn range(&mut self, address: u64, access: Access) -> Result<u64, String> {
        let count = u64::from(access.width.bits() / 8);
        if !address.is_multiple_of(u64::from(access.align)) || address.checked_add(count - 1).is_none() {
            self.faulted = true;
            return Err(format!("memory fault at {address:#x}"));
        }
        Ok(count)
    }

    fn read(&mut self, ordinal_kind: ObservationKind, width: Width) -> Bits {
        let ordinal = self.events.len();
        self.events.push((ordinal_kind, None));
        self.reads.get(&(ordinal, width)).cloned().unwrap_or_else(|| Bits::from_u64(width, 0))
    }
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
                let count = self.range(address, access)?;
                let bytes: Vec<u8> = (0..count).map(|i| self.byte(address + i)).collect();
                Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                })
            }
            Event::WriteMem(address, access, value) => {
                let count = self.range(address, access)?;
                let mut bytes = value.to_le_bytes();
                bytes.resize(count as usize, 0);
                if access.endian == Endian::Big {
                    bytes.reverse();
                }
                for (i, byte) in (0..count).zip(bytes) {
                    self.memory.insert(address + i, byte);
                }
                None
            }
            Event::ReadInput(id, width) => Some(self.read(ObservationKind::ReadInput(id, width), width)),
            Event::DeviceRead(id, width) => Some(self.read(ObservationKind::DeviceRead(id, width), width)),
            Event::DeviceWrite(id, value) => {
                self.events.push((ObservationKind::DeviceWrite(id, value.width()), Some(value.clone())));
                None
            }
            Event::Barrier(reason) => {
                self.events.push((ObservationKind::Barrier(reason), None));
                None
            }
            Event::Trap(_) => return Err("RAM replay reached an unmodeled trap".into()),
        })
    }
}
