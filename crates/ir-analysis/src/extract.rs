use crate::{
    ImmutableLiteral, Signature,
    frame::Frame,
    l3::{StatefulCall, state::Sites},
    model::{
        Direction::{Produces, Requires},
        Strength::{Strong, Weak},
        *,
    },
    module::Bodies,
    stride::{AddressArithmetic, IndexedObservation},
    value::{AbsVal, ValueAnalysis},
};
use arch_common::{Abi, PointerDisplacement};
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Provenance, Site},
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod reg_uses;
use reg_uses::RegUses;

pub(crate) struct Local {
    pub graph: Graph,
    pub values: BTreeMap<ValueId, Node>,
    pub widths: BTreeMap<Node, Width>,
    pub facts: BTreeMap<Node, AbsVal>,
    pub scoped_nodes: Vec<Node>,
    pub signature: Signature,
    pub calls: BTreeMap<BlockId, LocalCall>,
    pub constant_accesses: Vec<(Site, ConstantAccess)>,
    pub strided: BTreeMap<Site, StridedAccess>,
}

pub(crate) struct LocalCall {
    pub target: Option<Address>,
    pub signature: Signature,
    pub return_token_bit: Option<bool>,
}

pub(crate) struct ExtractContext<'a> {
    pub indexed: Vec<IndexedObservation>,
    pub ranges: &'a ValueAnalysis,
    pub immutable_literals: &'a BTreeMap<Site, ImmutableLiteral>,
    pub call_tokens: &'a CallTokens,
    pub stateful: Option<&'a BTreeMap<BlockId, StatefulCall>>,
    pub canonical_blocks: Option<&'a [BlockId]>,
    pub canonical_insts: Option<&'a [Vec<usize>]>,
    /// Code-pointer facts of an index's catalog; `None` marks no constant as code.
    pub code: Option<&'a CodeFacts<'a>>,
}

/// Code-pointer facts of an index's catalog for type extraction.
pub struct CodeFacts<'a> {
    /// Values that are code pointers to known entries: their immutable literals are code.
    pub value: &'a dyn Fn(u64) -> bool,
    /// Indirect terminators `(function, canonical block)` proved to have no feasible
    /// target: never taken, so they require nothing of their target.
    pub dead: &'a dyn Fn(Address, BlockId) -> bool,
    /// Canonical return verdicts refined by the catalog's bounded loans.
    pub bounded_returns: Option<&'a BTreeMap<Address, crate::frame::LoanReturns>>,
    /// A declaration replaced the lifted body at this entry.
    pub declared_body: &'a dyn Fn(Address) -> bool,
    /// Analysis of this body may rely on a declared callee, directly or below.
    pub depends_on_declarations: &'a dyn Fn(Address) -> bool,
    /// Validated local postconditions; never a source of machine structure.
    pub return_bounds: Option<&'a BTreeMap<Address, std::sync::Arc<crate::value::ReturnValues>>>,
}

type Regs = BTreeSet<RegId>;
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(crate) struct Interface {
    pub inputs: Regs,
    pub outputs: Regs,
    /// Full definitions on every modeled returning path; partial writes may retain old data.
    pub definite: Regs,
    /// Net may-writes on returning paths, including bookkeeping not shown as data ports.
    pub clobbers: Regs,
    /// Individually proved kept lanes even when the returning write set is open.
    pub returning_preserved: Regs,
    pub fixed_writes: Option<(bool, Regs)>,
    /// An uncovered call or host effect could change registers not listed as outputs.
    pub opaque: bool,
    /// This body, or a body it calls, holds an instruction the lifter did not
    /// model. The IR stops there; the machine goes on in a way it does not
    /// describe. The other fields then describe the modeled paths only: they
    /// still say which registers may flow through a call, but prove no
    /// register kept across one and no value at a return.
    pub unmodeled: bool,
    /// There is no normal continuation under a declared callee contract.
    pub declared_noreturn: bool,
    /// The stack pointer's displacement from its entry value at every
    /// modeled return, proved under this interface's own calls (see
    /// [`Frame`]'s `exit_sp`); `None` where it is not one proved value.
    pub sp_exit: Option<i64>,
}
pub fn destination(term: &Term) -> Option<Address> {
    if let Term::Call {
        context: Operand::Imm(c),
        target: Operand::Imm(t),
        ..
    } = term
    {
        Some(Address {
            context: ContextId(c.low_u64() as u32),
            pc: t.low_u64(),
        })
    } else {
        None
    }
}

/// A checked architectural link value on the call edge, not its callee's mode.
/// Equal call terms share a key only if every such site establishes the same bit.
#[derive(Default)]
pub struct CallTokens(BTreeMap<(Address, BlockId), Option<bool>>);

impl CallTokens {
    pub fn collect(f: &Function, abi: &Abi<'_>) -> Self {
        let arch_common::ReturnAddress::Interwork { reg: lr } = abi.return_address else { return Self::default() };
        let mut tokens = BTreeMap::new();
        for b in &f.blocks {
            let Some(key) = Self::at(&b.term) else { continue };
            let bit = b.insts.iter().rev().find(|i| opaque(&i.op)
                || matches!(i.op, Op::WriteReg(reg, _) if reg == lr))
                .and_then(|i| match (&i.op, i.args.as_slice()) {
                    (Op::WriteReg(_, width), [Operand::Imm(value)]) if *width == abi.pointer_width => {
                        abi.code_pointer.decode(value.low_u64()).map(|_| value.low_u64() & 1 != 0)
                    }
                    _ => None,
                });
            tokens.entry(key).and_modify(|previous| {
                if *previous != bit { *previous = None; }
            }).or_insert(bit);
        }
        Self(tokens)
    }

    fn at(term: &Term) -> Option<(Address, BlockId)> {
        let Term::Call { continuation, .. } = term else { return None };
        Some((destination(term)?, continuation.block))
    }

    pub fn bit(&self, term: &Term) -> Option<bool> {
        *self.0.get(&Self::at(term)?)?
    }
}

/// The value an indirect transfer target is derived from by clearing mode or alignment
/// bits (an `and` with an alignment mask, or a mode-selected choice of them); otherwise
/// the target value itself. Other arithmetic does not preserve a pointer.
fn transfer_root(defs: &BTreeMap<ValueId, &Inst>, target: &Operand) -> Option<ValueId> {
    // Clears some of the three lowest bits, from bit 0 up, and nothing else.
    let alignment = |operand: &Operand| match operand {
        Operand::Imm(bits) => {
            let width = u32::from(bits.width().bits());
            let all = u64::MAX >> (64 - width.min(64));
            let cleared = !bits.low_u64() & all;
            width <= 64 && (1..8).contains(&cleared) && (cleared + 1).is_power_of_two()
        }
        Operand::Value(_) => false,
    };
    let constant = |operand: &Operand| match operand {
        Operand::Imm(_) => alignment(operand),
        Operand::Value(id) => defs.get(id).is_some_and(|inst| {
            inst.op == Op::Select && matches!(inst.args.as_slice(), [_, yes, no] if alignment(yes) && alignment(no))
        }),
    };
    let &Operand::Value(mut id) = target else { return None };
    loop {
        let Some(inst) = defs.get(&id).filter(|inst| inst.op == Op::Binary(Binary::And)) else { return Some(id) };
        let next = match inst.args.as_slice() {
            [Operand::Value(value), mask] | [mask, Operand::Value(value)] if constant(mask) => *value,
            [_, _] | [] | [_] | [_, _, _, ..] => return Some(id),
        };
        id = next;
    }
}
fn ordinary_exit(t: &Term) -> bool {
    matches!(t, Term::Return(_) | Term::IndirectJump { .. })
}
fn opaque(op: &Op) -> bool {
    MemoryContract::Normal.register_effect(op) == RegisterEffect::Clobber
}
fn preserved(abi: &Abi<'_>, r: RegId) -> bool {
    r == abi.stack_pointer || abi.callee_saved.contains(&r)
}

// SP and the return token have their own architectural bindings. Neither is
// an argument simply because a prologue or a machine return reads it.
fn data_lane(abi: &Abi<'_>, r: RegId) -> bool {
    use arch_common::ReturnAddress;
    r != abi.stack_pointer && Some(r) != abi.program_counter && !matches!(abi.return_address,
        ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } if reg == r)
}

fn transfer_use(abi: &Abi<'_>, block: &Block, continuation: Option<&Block>) -> TransferUse {
    let mut inputs = BTreeMap::new();
    for inst in block.insts.iter().rev().take_while(|i| !opaque(&i.op)) {
        if let Op::WriteReg(r, w) = inst.op && abi.is_arg_register(r) {
            inputs.entry(r.0).or_insert(w);
        }
    }
    let mut outputs = BTreeMap::new();
    let mut replaced = BTreeSet::new();
    for inst in continuation.into_iter().flat_map(|b| &b.insts).take_while(|i| !opaque(&i.op)) {
        if let Op::WriteReg(r, _) = inst.op {
            replaced.insert(r);
        } else if let Op::ReadReg(r, w) = inst.op && abi.is_result_register(r) && !replaced.contains(&r) {
            outputs.entry(r.0).or_insert(w);
        }
    }
    TransferUse { abi: abi.name.into(), jump: continuation.is_none(), inputs: inputs.into_iter().collect(), outputs: outputs.into_iter().collect() }
}

impl Interface {
    fn checked_writes(&self, bit: Option<bool>) -> Option<&Regs> {
        self.fixed_writes.as_ref().and_then(|(required, writes)| (bit == Some(*required)).then_some(writes))
    }

    fn writes(&self, bit: Option<bool>) -> Option<&Regs> {
        self.checked_writes(bit).or_else(|| (!self.opaque).then_some(&self.clobbers))
    }

    pub(crate) fn preserves(&self, bit: Option<bool>, reg: RegId) -> bool {
        !self.unmodeled
            && self.writes(bit).map_or_else(|| self.returning_preserved.contains(&reg), |writes| !writes.contains(&reg))
    }

    /// Where a return pops the return address, whether a call returns with
    /// the stack pointer advanced by exactly that much: its pre-call value.
    pub(crate) fn advances_stack(&self, bit: Option<bool>, abi: &Abi<'_>) -> bool {
        abi.call_return_stack_adjust != 0 && !self.unmodeled && self.writes(bit).is_some()
            && self.sp_exit == Some(i64::from(abi.call_return_stack_adjust))
    }

    fn forwards(&self, abi: &Abi<'_>, r: RegId) -> bool {
        !self.definite.contains(&r) && (preserved(abi, r) || !self.opaque && data_lane(abi, r))
    }
}
pub(crate) fn fallback_interface(abi: &Abi<'_>) -> Interface {
    // An opaque target gives no evidence that any FP/vector lane is used.
    // In a paired layout those lanes are alternatives, not extra arguments.
    Interface {
        inputs: abi.args.iter().copied().collect(),
        outputs: abi.results.iter().copied().collect(),
        definite: abi.results.iter().copied().collect(),
        clobbers: Regs::new(), // opaque: no closed write set
        returning_preserved: Regs::new(),
        fixed_writes: None,
        opaque: true,
        unmodeled: false,
        declared_noreturn: false,
        sp_exit: None,
    }
}

/// A lifter placeholder for an instruction it does not model.
fn unmodeled(block: &Block) -> bool {
    matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
}

struct Calls<'a> {
    known: &'a BTreeMap<Address, Interface>,
    stateful: Option<&'a BTreeMap<BlockId, StatefulCall>>,
    tokens: &'a CallTokens,
    fallback: &'a Interface,
}

impl<'a> Calls<'a> {
    fn interface(&self, block: BlockId, term: &Term) -> &'a Interface {
        destination(term)
            .and_then(|a| self.known.get(&a))
            .or_else(|| self.stateful?.get(&block)?.interface())
            .unwrap_or(self.fallback)
    }

    fn writes(&self, block: BlockId, term: &Term) -> Option<&'a Regs> {
        self.interface(block, term).writes(self.tokens.bit(term))
    }

    fn advances_stack(&self, block: BlockId, term: &Term, abi: &Abi<'_>) -> bool {
        self.interface(block, term).advances_stack(self.tokens.bit(term), abi)
    }
}
fn liveness(
    f: &Function,
    outputs: &Regs,
    calls: &Calls<'_>,
    abi: &Abi<'_>,
    frame: &Frame,
    report_inputs: Option<&RegUses>,
) -> Vec<BTreeMap<RegId, u128>> {
    let mut before = vec![BTreeMap::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (n, b) in f.blocks.iter().enumerate().rev() {
            let mut live = BTreeMap::<_, u128>::new();
            for e in b.term.edges() {
                for (&reg, &bits) in &before[e.block.0 as usize] {
                    *live.entry(reg).or_default() |= bits;
                }
            }
            if matches!(b.term, Term::Call { .. }) {
                let id = BlockId(n as u32);
                let callee = calls.interface(id, &b.term);
                if callee.declared_noreturn { live.clear(); }
                let bit = calls.tokens.bit(&b.term);
                live.retain(|&r, _| callee.preserves(bit, r) || callee.forwards(abi, r));
                live.extend(callee.inputs.iter().map(|&r| (r, u128::MAX)));
            }
            if ordinary_exit(&b.term) {
                let scratch = frame.machine_returns.get(&BlockId(n as u32)).and_then(|ret| ret.scratch);
                live.extend(outputs.iter().filter(|&&r| Some(r) != scratch).map(|&r| (r, u128::MAX)));
            }
            for (j, i) in b.insts.iter().enumerate().rev() {
                let site = Site::Inst(BlockId(n as u32), j);
                if let Op::ReadReg(r, _) = i.op {
                    if report_inputs.is_none() || !frame.save_reads.contains(&site) {
                        let bits = report_inputs.map_or(u128::MAX, |uses| uses.read(site));
                        if bits != 0 { *live.entry(r).or_default() |= bits; }
                    }
                } else if let Op::WriteReg(r, _) = i.op {
                    if let Some(bits) = live.get_mut(&r) {
                        *bits &= !report_inputs.map_or(u128::MAX, |uses| uses.write(site));
                        if *bits == 0 { live.remove(&r); }
                    }
                } else if opaque(&i.op) {
                    live.clear();
                }
            }
            if live != before[n] {
                before[n] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    before
}
/// May-definitions of data registers, restricted to paths reaching a normal exit.
/// A callee can produce a new return or clobber a caller-saved value; neither a dead-end
/// trap branch nor a pre-call value killed on every path contributes a return register.
fn returned(
    f: &Function, abi: &Abi<'_>, calls: &Calls<'_>, frame: &Frame, restored: &Regs,
    definite: Option<&RegUses>,
) -> Regs {
    let join = |prior: &mut Regs, next: &Regs| {
        if definite.is_some() { prior.retain(|r| next.contains(r)); } else { prior.extend(next); }
    };
    let mut before = vec![None; f.blocks.len()];
    before[0] = Some(Regs::new());
    let mut work = VecDeque::from([0]);
    let mut queued = vec![false; f.blocks.len()];
    let mut results: Option<Regs> = None;
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let b = &f.blocks[n];
        let mut state = before[n].as_ref().expect("reached").clone();
        let block = BlockId(n as u32);
        for (j, i) in b.insts.iter().enumerate() {
            if let Op::WriteReg(r, _) = i.op {
                if data_lane(abi, r) && !restored.contains(&r)
                    && definite.is_none_or(|uses| uses.write(Site::Inst(block, j)) == u128::MAX)
                {
                    state.insert(r);
                }
            } else if definite.is_none() && opaque(&i.op) {
                state.clear();
            }
        }
        if matches!(b.term, Term::Call { .. }) {
            let callee = calls.interface(block, &b.term);
            if callee.declared_noreturn { continue; }
            let bit = calls.tokens.bit(&b.term);
            if definite.is_some() {
                state.extend(callee.definite.iter().filter(|&&r| !callee.preserves(bit, r)));
            } else {
                state.retain(|&r| callee.preserves(bit, r) || callee.forwards(abi, r));
                state.extend(callee.outputs.iter().filter(|&&r| !callee.preserves(bit, r)));
            }
        }
        if ordinary_exit(&b.term) {
            let scratch = frame.machine_returns.get(&BlockId(n as u32)).and_then(|ret| ret.scratch);
            let valid = |r: &RegId| (definite.is_some() || Some(*r) != scratch) && !restored.contains(r);
            if let Some(out) = &mut results {
                if definite.is_some() { out.retain(|r| valid(r) && state.contains(r)); }
                else { out.extend(state.iter().copied().filter(valid)); }
            } else { results = Some(state.iter().copied().filter(valid).collect()); }
        }
        for e in b.term.edges() {
            let idx = e.block.0 as usize;
            let changed = if let Some(prev) = before[idx].as_mut() {
                let len = prev.len();
                join(prev, &state);
                prev.len() != len
            } else {
                before[idx] = Some(state.clone());
                true
            };
            if changed && !queued[idx] {
                work.push_back(idx);
                queued[idx] = true;
            }
        }
    }
    results.unwrap_or_default()
}
/// Total register entries allowed in the initial optimistic interfaces of one SCC.
const SCC_DEFINITE_ROWS: usize = 1_000_000;

fn scc_candidates(registers: impl Iterator<Item = RegId>, rows_per_member: usize) -> Option<Regs> {
    let mut candidates = Regs::new();
    for reg in registers {
        if candidates.len() < rows_per_member {
            candidates.insert(reg);
        } else if !candidates.contains(&reg) {
            return None;
        }
    }
    Some(candidates)
}

/// Syntactic overapproximation of paths that can return. An open jump might
/// eventually return, but a trap exit and its exclusive predecessors cannot.
struct ReturnPaths {
    writes: Regs,
    calls: Vec<BlockId>,
    opaque: bool,
    machine_return: bool,
    fixed: Option<bool>,
}

impl ReturnPaths {
    fn new(f: &Function, frame: &Frame, dead: impl Fn(BlockId) -> bool, stops: impl Fn(&Term) -> bool) -> Self {
        let reached = reached_before_sinks(f, &stops);
        let mut predecessors = vec![Vec::new(); f.blocks.len()];
        let mut pending = Vec::new();
        let mut returns = vec![false; f.blocks.len()];
        for (n, b) in f.blocks.iter().enumerate() {
            if reached.as_ref().is_some_and(|active| !active[n]) { continue; }
            if stops(&b.term) { continue; }
            for edge in b.term.edges() {
                predecessors[edge.block.0 as usize].push(n);
            }
            if ordinary_exit(&b.term) && !dead(BlockId(n as u32)) {
                returns[n] = true;
                pending.push(n);
            }
        }
        let mut paths = Self { writes: Regs::new(), calls: Vec::new(), opaque: false, machine_return: false, fixed: None };
        while let Some(n) = pending.pop() {
            let block = BlockId(n as u32);
            let body = &f.blocks[n];
            if matches!(body.term, Term::IndirectJump { .. }) {
                let proved = frame.machine_returns.contains_key(&block);
                paths.opaque |= !proved && !frame.fixed_returns.contains_key(&block);
                paths.machine_return |= proved || frame.fixed_returns.contains_key(&block);
                if let Some(&bit) = frame.fixed_returns.get(&block) {
                    paths.fixed = Some(bit);
                }
            }
            for inst in &body.insts {
                if let Op::WriteReg(reg, _) = inst.op {
                    paths.writes.insert(reg);
                }
                paths.opaque |= opaque(&inst.op);
            }
            if matches!(body.term, Term::Call { .. }) {
                paths.calls.push(block);
            }
            for &pred in &predecessors[n] {
                if !std::mem::replace(&mut returns[pred], true) {
                    pending.push(pred);
                }
            }
        }
        paths
    }

    /// The base frame assumed the ABI at every call: each callee keeps the
    /// preserved registers and, where a return pops, advances the stack
    /// pointer by exactly that much. Its restores hold when every callee
    /// on a returning path proves so.
    fn permits_restores(&self, f: &Function, calls: &Calls<'_>, abi: &Abi<'_>) -> bool {
        !self.opaque && self.calls.iter().all(|&block| {
            let term = &f.blocks[block.0 as usize].term;
            let advances = calls.advances_stack(block, term, abi);
            (abi.call_return_stack_adjust == 0 || advances) && calls.writes(block, term)
                .is_some_and(|writes| !writes.iter().any(|&r| preserved(abi, r) && !(r == abi.stack_pointer && advances)))
        })
    }
}

/// Entry reachability with only declared non-returning calls cut. `None`
/// leaves default analysis unchanged and avoids allocating a worklist.
fn reached_before_sinks(f: &Function, stops: &impl Fn(&Term) -> bool) -> Option<Vec<bool>> {
    if !f.blocks.iter().any(|b| stops(&b.term)) { return None; }
    let mut reached = vec![false; f.blocks.len()];
    let mut pending = vec![0];
    reached[0] = true;
    while let Some(n) = pending.pop() {
        let term = &f.blocks[n].term;
        if stops(term) {
            continue;
        }
        for edge in term.edges() {
            let next = edge.block.0 as usize;
            if !std::mem::replace(&mut reached[next], true) { pending.push(next); }
        }
    }
    Some(reached)
}

pub(crate) fn may_trap_before_term(block: &Block) -> bool {
    block.insts.iter().any(|i| matches!(i.op, Op::Trap(_) | Op::Fp(_)))
}

/// Least fixed point of blocks guaranteed to reach an accepted exit.
/// Other leaves and any cycle without a cut edge stay out of the result.
/// A call must itself be an accepted exit: it need not return to its continuation.
pub(crate) fn must_reach(
    f: &Function,
    exit: impl Fn(BlockId, &Block) -> Option<bool>,
    edge: impl Fn(BlockId, usize) -> bool,
) -> Vec<bool> {
    let mut predecessors = vec![Vec::new(); f.blocks.len()];
    let mut remaining = vec![0; f.blocks.len()];
    let mut reached = vec![false; f.blocks.len()];
    let mut pending = Vec::new();
    for (n, block) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if may_trap_before_term(block) { continue; }
        match exit(id, block) {
            Some(true) => {
                reached[n] = true;
                pending.push(n);
            }
            Some(false) => {}
            None if matches!(block.term, Term::Call { .. }) => {}
            None => {
                for (i, next) in block.term.edges().enumerate() {
                    if edge(id, i) {
                        predecessors[next.block.0 as usize].push(n);
                        remaining[n] += 1;
                    }
                }
            }
        }
    }
    while let Some(n) = pending.pop() {
        for &pred in &predecessors[n] {
            remaining[pred] -= 1;
            if remaining[pred] == 0 {
                reached[pred] = true;
                pending.push(pred);
            }
        }
    }
    reached
}

/// Recompute only the resident functions; imported interfaces are fixed callee facts.
#[allow(clippy::too_many_arguments)]
pub(crate) fn interfaces(
    fs: Bodies<'_>,
    frames: &BTreeMap<Address, Frame>,
    abi: &Abi<'_>,
    tokens: &BTreeMap<Address, CallTokens>,
    components: impl IntoIterator<Item = impl IntoIterator<Item = Address>>,
    mut known: BTreeMap<Address, Interface>,
    stateful: &Sites,
    dead: impl Fn(Address, BlockId) -> bool,
    declared: impl Fn(Address) -> bool,
) -> BTreeMap<Address, Interface> {
    known.extend(fs.iter().map(|(&a, _)| (a, Interface::default())));
    let fallback = fallback_interface(abi);
    for members in components {
        let members: Vec<_> = members.into_iter().collect();
        let recursive = members.len() > 1 || fs[&members[0]].blocks.iter()
            .any(|b| destination(&b.term) == Some(members[0]));
        // The modeled contract has an explicit machine return or a halt.
        // Lifted non-returning functions alone do not enable this projection.
        for &a in &members {
            if declared(a) && !fs[&a].blocks.iter().any(|b| ordinary_exit(&b.term)) {
                known.get_mut(&a).expect("resident interface").declared_noreturn = true;
            }
        }
        for &a in &members {
            if known[&a].declared_noreturn { continue; }
            let f = &fs[&a];
            let stops = |term: &Term| destination(term).is_some_and(|callee| {
                !members.contains(&callee) && known.get(&callee).is_some_and(|i| i.declared_noreturn)
            });
            if f.blocks.iter().any(|b| stops(&b.term)) && must_reach(f, |_, b| {
                stops(&b.term).then_some(true)
            }, |_, _| true)[0] {
                known.get_mut(&a).expect("resident interface").declared_noreturn = true;
            }
        }
        let stops = |term: &Term| destination(term).is_some_and(|callee| {
            known.get(&callee).is_some_and(|i| i.declared_noreturn)
        });
        let mut paths: Vec<_> = members.iter().map(|&a|
            ReturnPaths::new(&fs[&a], &frames[&a], |b| dead(a, b), stops)).collect();
        let rechecked = if !recursive {
            let a = members[0];
            let f = &fs[&a];
            let calls = Calls { known: &known, stateful: stateful.get(&a), tokens: &tokens[&a], fallback: &fallback };
            // A stable callee graph allows us to recheck a wrapper without the
            // ABI defaults, including saves held in immutable pre-call SSA.
            if !paths[0].calls.is_empty()
                && (paths[0].machine_return || paths[0].writes.iter().any(|&r| preserved(abi, r)))
                && !paths[0].permits_restores(f, &calls, abi)
            {
                // Where a return pops, a proof for SP is an exact advance (see `Preserves`).
                let keeps = |term: &Term, reg| destination(term).and_then(|a| known.get(&a)).is_some_and(|callee| {
                    let bit = tokens[&a].bit(term);
                    if reg == abi.stack_pointer && abi.call_return_stack_adjust != 0 {
                        callee.advances_stack(bit, abi)
                    } else {
                        callee.preserves(bit, reg)
                    }
                });
                crate::frame::recover_with_preservation(f, abi, a.context, &keeps).ok()
            } else {
                None
            }
        } else {
            None
        };
        if let Some(frame) = &rechecked {
            paths[0] = ReturnPaths::new(&fs[&members[0]], frame, |b| dead(members[0], b), stops);
        }
        loop {
            let mut changed = false;
            let empty = Regs::new();
            for (&a, paths) in members.iter().zip(&paths) {
                let f = &fs[&a];
                let calls = Calls { known: &known, stateful: stateful.get(&a), tokens: &tokens[&a], fallback: &fallback };
                let children = paths.calls.iter().map(|&b| calls.writes(b, &f.blocks[b.0 as usize].term));
                let restores = paths.permits_restores(f, &calls, abi);
                let restoration = if let Some(frame) = &rechecked { &frame.preserved_registers }
                    else if restores { &frames[&a].preserved_registers } else { &empty };
                // Every call counts, on a returning path or not: the callee's
                // unmodeled instruction may itself be what returns. The write
                // sets below stay those of the modeled paths, which liveness
                // needs; `preserves` is what refuses to prove anything kept.
                let unmodeled = f.blocks.iter().enumerate().any(|(n, block)| unmodeled(block)
                    || matches!(block.term, Term::Call { .. }) && calls.interface(BlockId(n as u32), &block.term).unmodeled);
                let closed = !paths.opaque && (!paths.machine_return || restores || rechecked.is_some())
                    && children.clone().all(|writes| writes.is_some());
                let opaque = !closed || paths.fixed.is_some();
                let mut clobbers = Regs::new();
                let mut fixed_writes = None;
                if closed {
                    clobbers.clone_from(&paths.writes);
                    for child in children.flatten() {
                        clobbers.extend(child);
                    }
                    if let Some(bit) = paths.fixed {
                        let frame = rechecked.as_ref().unwrap_or(&frames[&a]);
                        clobbers.retain(|r| !frame.fixed_preserved.contains(r));
                        fixed_writes = Some((bit, std::mem::take(&mut clobbers)));
                    } else {
                        clobbers.retain(|r| !restoration.contains(r));
                    }
                }
                let positive = if opaque && !unmodeled && paths.fixed.is_none() && rechecked.is_some() { restoration } else { &empty };
                // The recheck proves its calls; the base frame assumed the ABI
                // at each call, which holds where restores are permitted.
                let sp_exit = if !closed { None }
                    else if let Some(frame) = &rechecked { frame.exit_sp }
                    else if restores { frames[&a].exit_sp } else { None };
                let prior = known.get_mut(&a).expect("resident interface");
                if prior.opaque != opaque || prior.clobbers != clobbers || prior.unmodeled != unmodeled
                    || prior.returning_preserved != *positive || prior.fixed_writes != fixed_writes
                    || prior.sp_exit != sp_exit
                {
                    prior.unmodeled = unmodeled;
                    prior.opaque = opaque;
                    prior.clobbers = clobbers;
                    prior.fixed_writes = fixed_writes;
                    prior.returning_preserved.clone_from(positive);
                    prior.sp_exit = sp_exit;
                    changed = true;
                }
            }
            if !changed { break; }
        }
        let empty = Regs::new();
        let restored: Vec<_> = members.iter().zip(&paths).map(|(&a, paths)| {
            let calls = Calls { known: &known, stateful: stateful.get(&a), tokens: &tokens[&a], fallback: &fallback };
            if let Some(frame) = &rechecked { &frame.preserved_registers }
            else if paths.permits_restores(&fs[&a], &calls, abi) { &frames[&a].preserved_registers } else { &empty }
        }).collect();
        let reg_uses: Vec<_> = members.iter().map(|a| RegUses::find(&fs[a])).collect();
        // Definite writes are universal over finite returns. In a cycle,
        // start at the finite candidate universe and intersect down: a
        // recursive arm which returns via its base case inherits its kills.
        let mut track_definite = true;
        if recursive {
            let registers = members.iter().zip(&reg_uses).flat_map(|(a, uses)| {
                let calls = Calls { known: &known, stateful: stateful.get(a), tokens: &tokens[a], fallback: &fallback };
                fs[a].blocks.iter().enumerate().flat_map(move |(n, b)| {
                    let writes = b.insts.iter().enumerate().filter_map(move |(j, i)| {
                        let Op::WriteReg(r, _) = i.op else { return None };
                        (data_lane(abi, r)
                            && uses.write(Site::Inst(BlockId(n as u32), j)) == u128::MAX).then_some(r)
                    });
                    let kills = if matches!(b.term, Term::Call { .. }) {
                        Some(&calls.interface(BlockId(n as u32), &b.term).definite)
                    } else {
                        None
                    };
                    writes.chain(kills.into_iter().flatten().copied())
                })
            });
            if let Some(candidates) = scc_candidates(registers, SCC_DEFINITE_ROWS / members.len()) {
                for a in &members {
                    known.get_mut(a).expect("resident interface").definite.clone_from(&candidates);
                }
            } else {
                // Withhold must-writes, rather than approximating too many kills or
                // letting iteration recreate the same dense matrix after seeding.
                track_definite = false;
            }
        }
        loop {
            let mut changed = false;
            for ((&a, restored), uses) in members.iter().zip(&restored).zip(&reg_uses) {
                let f = &fs[&a];
                let calls = Calls { known: &known, stateful: stateful.get(&a), tokens: &tokens[&a], fallback: &fallback };
                let definite = if track_definite {
                    returned(f, abi, &calls, &frames[&a], restored, Some(uses))
                } else {
                    Regs::new()
                };
                let prior = known.get_mut(&a).expect("resident interface");
                if prior.definite != definite {
                    prior.definite = definite;
                    changed = true;
                }
            }
            if !changed { break; }
        }
        // Transfer kills are now fixed; both may-outputs and entry reads
        // grow monotonically, even on recursive call cycles.
        loop {
            let mut changed = false;
            for ((&a, reg_uses), restored) in members.iter().zip(&reg_uses).zip(&restored) {
                let calls = Calls { known: &known, stateful: stateful.get(&a), tokens: &tokens[&a], fallback: &fallback };
                let outputs = returned(&fs[&a], abi, &calls, &frames[&a], restored, None);
                let mut live = liveness(&fs[&a], &Regs::new(), &calls, abi, &frames[&a], Some(reg_uses));
                let inputs = std::mem::take(&mut live[0]).into_keys()
                    .filter(|&r| data_lane(abi, r)).collect();
                let prior = known.get_mut(&a).expect("resident interface");
                if prior.inputs != inputs || prior.outputs != outputs {
                    prior.inputs = inputs;
                    prior.outputs = outputs;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    known
}

fn signed_constant(b: &Bits) -> Option<i64> {
    let w = b.width().bits();
    (w <= 64).then(|| ((b.low_u64() << (64 - w)) as i64) >> (64 - w))
}
#[derive(Clone, Copy)]
struct Sources<'a> {
    function: Address,
    provenance: Option<&'a Provenance>,
    canonical_blocks: Option<&'a [BlockId]>,
    canonical_insts: Option<&'a [Vec<usize>]>,
}

impl Sources<'_> {
    fn at(self, site: Site) -> Witnesses {
        let canonical = self.canonical_blocks.map_or(site, |blocks| match site {
            Site::Term(block) => Site::Term(blocks[block.0 as usize]),
            Site::Inst(block, idx) => Site::Inst(blocks[block.0 as usize],
                self.canonical_insts.map_or(idx, |indices| indices[block.0 as usize][idx])),
        });
        Witnesses::at_origin(self.function, site, canonical, self.provenance)
    }
}

fn stack_order(f: &Function, site: Site) -> Endian {
    let Site::Inst(block, index) = site else {
        unreachable!("stack accesses are instructions");
    };
    match f.blocks[block.0 as usize].insts[index].op {
        Op::ReadMem(access) | Op::WriteMem(access) => {
            // A single byte has no byte order.
            if access.width == Width::B8 {
                Endian::Little
            } else {
                access.endian
            }
        }
        Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
        | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
        | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
        | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) =>
            unreachable!("stack accesses are ordinary memory operations"),
    }
}

fn known_bit(ranges: &ValueAnalysis, block: BlockId, arg: &Operand) -> Option<bool> {
    let (lo, hi) = ranges.operand(block, arg)?.unsigned()?;
    (lo == hi).then_some(lo != 0)
}

struct Extract<'a> {
    g: Graph,
    ids: BTreeMap<ValueId, Node>,
    defs: BTreeMap<ValueId, &'a Inst>,
    projection_barriers: BTreeSet<ValueId>,
    register_widths: BTreeMap<RegId, Width>,
    widths: BTreeMap<Node, Width>,
    facts: BTreeMap<Node, AbsVal>,
    sources: Sources<'a>,
    pointer_width: Width,
    pointer_displacement: PointerDisplacement,
    mem: Vec<(Site, Node, Field, Node)>,
    constant_accesses: Vec<(Site, ConstantAccess)>,
}
impl Extract<'_> {
    fn typed(&mut self, width: Width) -> Node {
        let node = self.g.fresh();
        self.widths.insert(node, width);
        node
    }

    fn register(&mut self, reg: RegId) -> Node {
        if let Some(&width) = self.register_widths.get(&reg) {
            self.typed(width)
        } else {
            self.g.fresh()
        }
    }

    fn record_fact(&mut self, node: Node, fact: AbsVal) {
        if fact != AbsVal::top(fact.width()) {
            self.facts.insert(node, fact);
        }
    }

    fn bit_constant(&mut self, node: Node, bits: &Bits) {
        self.record_fact(node, AbsVal::constant(bits.width(), bits.low_u64()));
    }

    fn definition_fact(&mut self, id: ValueId, block: BlockId, ranges: &ValueAnalysis) {
        // The defining block's exit covers every execution of this definition.
        // A successor's exit can refine that same value for only one path.
        if let Some(fact) = ranges.operand(block, &Operand::Value(id)) {
            self.record_fact(self.ids[&id], fact);
        }
    }

    fn require(&mut self, node: Node, tag: Tag, strength: Strength, origins: &Witnesses) {
        self.g.observe(
            node,
            Claim {
                direction: Requires,
                strength,
                tag,
            },
            origins,
        );
    }

    fn produce(&mut self, node: Node, tag: Tag, strength: Strength, origins: &Witnesses) {
        self.g.observe(
            node,
            Claim {
                direction: Produces,
                strength,
                tag,
            },
            origins,
        );
    }

    fn field(&mut self, base: Node, field: Field, value: Node, origins: &Witnesses) {
        self.g.field(base, field, value);
        self.g
            .field_origins
            .entry((base, field, value))
            .or_default()
            .merge(origins);
        self.require(base, Tag::Pointer, Strong, origins);
    }

    fn arg(&mut self, v: &Operand) -> Node {
        match v {
            Operand::Value(id) => self.ids[id],
            Operand::Imm(bits) => {
                let node = self.typed(bits.width());
                self.bit_constant(node, bits);
                node
            }
        }
    }

    fn defining_inst(&self, operand: &Operand) -> Option<&Inst> {
        match operand {
            Operand::Value(id) => self.defs.get(id).copied(),
            Operand::Imm(_) => None,
        }
    }

    fn constant<'a>(&'a self, operand: &'a Operand) -> Option<&'a Bits> {
        if let Operand::Imm(bits) = operand {
            return Some(bits);
        }
        let Op::Const(bits) = &self.defining_inst(operand)?.op else {
            return None;
        };
        Some(bits)
    }

    fn constant_displacement(&self, i: &Inst, sub: bool) -> Option<(usize, i64)> {
        // Absolute indexed accesses are not object displacements from their
        // scaled scalar. This also applies when projecting an ABI address word.
        if self.projection_barriers.contains(&i.results[0].id) {
            return None;
        }
        let lhs = self.constant(&i.args[0]).and_then(signed_constant);
        let rhs = self.constant(&i.args[1]).and_then(signed_constant);
        match (lhs, rhs) {
            (None, Some(k)) => Some((0, if sub { k.wrapping_neg() } else { k })),
            (Some(k), None) if !sub => Some((1, k)),
            _ => None,
        }
    }

    fn known_noncanonical(&self, node: Node, word: Width, exact: Option<u64>) -> bool {
        let width = self.widths[&node];
        if width != self.pointer_width {
            return false;
        }
        let fact = exact
            .map(|bits| AbsVal::constant(width, bits))
            .or_else(|| self.facts.get(&node).copied());
        fact.is_some_and(|fact| !fact.may_be_sign_extended(word))
    }

    fn word_projection(&mut self, operand: &Operand, input: Node, result: Node) {
        let PointerDisplacement::SignExtended(word) = self.pointer_displacement else {
            return;
        };
        if self.widths[&input] != word || self.widths[&result] != self.pointer_width {
            return;
        }
        let (base, delta) = self
            .defining_inst(operand)
            .and_then(|i| {
                let Op::Binary(op @ (Binary::Add | Binary::Sub)) = i.op else {
                    return None;
                };
                let (base, delta) = self.constant_displacement(i, op == Binary::Sub)?;
                Some((&i.args[base], delta))
            })
            .unwrap_or((operand, 0));
        let Operand::Value(id) = base else { return };
        let narrow = self.ids[id];
        let wide = self
            .defining_inst(base)
            .filter(|i| matches!(i.op, Op::Trunc(_) | Op::Extract { lo: 0, .. }))
            .and_then(|i| match &i.args[0] {
                Operand::Value(id) => {
                    let candidate = self.ids[id];
                    (self.widths[&candidate] == self.pointer_width
                        && !self.known_noncanonical(
                            candidate,
                            word,
                            self.constant(&i.args[0]).map(Bits::low_u64),
                        ))
                    .then_some(candidate)
                }
                Operand::Imm(_) => None,
            });
        let shift = 64 - word.bits();
        self.g.affine(Affine {
            base: wide.unwrap_or(narrow),
            result,
            delta: (delta << shift) >> shift,
            width: word,
            kind: AffineKind::AbiWord,
        });
    }

    fn arithmetic(&mut self, i: &Inst, x: Node, y: Node, result: Node, sub: bool) {
        let width = i.results[0].width;
        if width.bits() > 64 {
            return;
        }
        let Some((base, delta)) = self.constant_displacement(i, sub) else {
            return;
        };
        let base = if base == 0 { x } else { y };
        self.g.affine(Affine {
            base,
            result,
            delta,
            width,
            kind: AffineKind::Exact,
        });
    }

    fn word_load_rotate(&self, i: &Inst) -> bool {
        if self.pointer_width != Width::B32 {
            return false;
        }
        // ARM7TDMI word reads rotate an unextended bus word right by 8 * (EA & 3).
        // A possibly-zero rotate count, a different EA, or a narrow load does not
        // make the source a witness for the resulting value.
        let Some(load) = self.defining_inst(&i.args[0]) else {
            return false;
        };
        if load.op
            != Op::ReadMem(Access {
                width: Width::B32,
                endian: Endian::Little,
                align: 1,
            })
        {
            return false;
        }
        let Some(shift) = self.defining_inst(&i.args[1]) else {
            return false;
        };
        let is_three = |operand: &Operand| {
            self.constant(operand)
                .is_some_and(|k| k.width() == Width::B32 && k.low_u64() == 3)
        };
        if shift.op != Op::Binary(Binary::Shl) || !is_three(&shift.args[1]) {
            return false;
        }
        let Some(mask) = self.defining_inst(&shift.args[0]) else {
            return false;
        };
        mask.op == Op::Binary(Binary::And)
            && ((mask.args[0] == load.args[0] && is_three(&mask.args[1]))
                || (mask.args[1] == load.args[0] && is_three(&mask.args[0])))
    }

    fn memory(&mut self, i: &Inst, site: Site, addr: Node, value: Node, field: Field) {
        if let Some(address) = self.constant(&i.args[0]).map(Bits::low_u64) {
            self.constant_accesses.push((
                site,
                ConstantAccess {
                    address,
                    address_node: addr,
                    field,
                    payload: value,
                },
            ));
        }
        self.mem.push((site, addr, field, value));
    }

    fn extend(&mut self, i: &Inst, x: Node, n: Node, tag: Tag, origins: &Witnesses) {
        // Register normalization alone is not a scalar interpretation of
        // a narrow load. Only matching strong demands on the extended
        // value can travel back along this relation.
        self.numeric(Some(n), &[x], origins);
        self.require(x, tag, Weak, origins);
        self.produce(n, tag, Weak, origins);
        self.g.extensions.insert((x, n, tag));
        if tag == Tag::Signed {
            self.word_projection(&i.args[0], x, n);
        }
    }

    // The value graph models possible operands, not syntactic alternatives
    // excluded by facts at the use. Their type evidence must not taint joins.
    fn ordinary(&mut self, i: &Inst, block: BlockId, index: usize, ranges: &ValueAnalysis) {
        let site = Site::Inst(block, index);
        let witnesses = std::cell::OnceCell::new();
        let sources = self.sources;
        let origins = || witnesses.get_or_init(|| sources.at(site));
        let mut args = i.args.iter().map(|x| self.arg(x));
        let a = args.next();
        let b = args.next();
        let c = args.next();
        let d = args.next();
        let result = i.results.first().map(|p| self.ids[&p.id]);
        let ab = || (a.expect("verified lhs"), b.expect("verified rhs"));
        let carry_arithmetic = |this: &mut Self, sub| {
            let (x, y) = ab();
            let n = result.expect("arithmetic result");
            this.numeric(Some(n), &[x, y], origins());
            if this
                .constant(&i.args[2])
                .is_some_and(|flag| flag.low_u64() == 0)
            {
                this.arithmetic(i, x, y, n, sub);
            }
            this.require(c.expect("flag"), Tag::Boolean, Strong, origins());
        };
        let addr = || a.expect("verified address");
        let extension = |this: &mut Self, tag| {
            let x = a.expect("extension input");
            let n = result.expect("extension result");
            if this.widths[&x] == this.widths[&n] {
                this.g.flow(x, n);
            } else {
                this.extend(i, x, n, tag, origins());
            }
        };
        for p in &i.results {
            if p.width == Width::B1 {
                self.produce(self.ids[&p.id], Tag::Boolean, Strong, origins());
            }
        }
        match &i.op {
            Op::ReadMem(m) => self.memory(
                i,
                site,
                addr(),
                result.expect("load result"),
                Field::observed(m.width, m.endian, AccessKind::Load),
            ),
            Op::WriteMem(m) => self.memory(
                i,
                site,
                addr(),
                b.expect("verified store"),
                Field::observed(m.width, m.endian, AccessKind::Store),
            ),
            Op::Const(bits) => self.bit_constant(result.expect("constant result"), bits),
            Op::Select => {
                let n = result.expect("select result");
                self.require(a.expect("condition"), Tag::Boolean, Strong, origins());
                let choice = known_bit(ranges, block, &i.args[0]);
                if choice != Some(false) { self.g.flow(b.expect("true"), n); }
                if choice != Some(true) { self.g.flow(c.expect("false"), n); }
            }
            Op::Binary(op) => {
                let (x, y) = ab();
                let n = result.expect("binary result");
                match op {
                    Binary::Add | Binary::Sub => {
                        self.numeric(Some(n), &[x, y], origins());
                        self.arithmetic(i, x, y, n, *op == Binary::Sub);
                    }
                    Binary::And => {
                        let align_mask = |operand: &Operand| {
                            self.constant(operand)
                                .and_then(signed_constant)
                                .is_some_and(|s| [-2, -4, -8, -16].contains(&s))
                        };
                        if let Some(idx) = i.args.iter().position(align_mask) {
                            self.g.affine(Affine {
                                base: if idx == 0 { y } else { x },
                                result: n,
                                delta: 0,
                                width: i.results[0].width,
                                kind: AffineKind::Alignment,
                            });
                        } else {
                            self.numeric(Some(n), &[x, y], origins());
                        }
                    }
                    Binary::SDiv | Binary::SRem => {
                        self.typed_numeric(Some(n), &[x, y], Tag::Signed, origins());
                    }
                    Binary::UDiv | Binary::URem => {
                        self.typed_numeric(Some(n), &[x, y], Tag::Unsigned, origins());
                    }
                    Binary::SLt | Binary::SLe => {
                        self.typed_numeric(None, &[x, y], Tag::Signed, origins());
                    }
                    Binary::ULt | Binary::ULe => {
                        self.typed_numeric(None, &[x, y], Tag::Unsigned, origins());
                    }
                    Binary::AShr => {
                        self.typed_numeric(Some(n), &[x], Tag::Signed, origins());
                        self.require(y, Tag::Integer, Weak, origins());
                    }
                    Binary::Rol | Binary::Ror => {
                        let identity = self.constant(&i.args[1]).is_some_and(|k| {
                            let width = u64::from(i.results[0].width.bits());
                            k.as_biguint().map_or_else(
                                || k.low_u64().is_multiple_of(width),
                                |n| {
                                    n.iter_u32_digits()
                                        .rev()
                                        .fold(0u64, |rem, d| ((rem << 32) | u64::from(d)) % width)
                                        == 0
                                },
                            )
                        });
                        if identity || (*op == Binary::Ror && self.word_load_rotate(i)) {
                            self.g.flow(x, n);
                        }
                        self.require(y, Tag::Integer, Weak, origins());
                    }
                    Binary::Eq | Binary::Ne => {}
                    Binary::Xor | Binary::Or | Binary::Shl | Binary::LShr | Binary::Mul => {
                        self.numeric(Some(n), &[x, y], origins());
                    }
                }
            }
            Op::Adc => carry_arithmetic(self, false),
            Op::Sbb => carry_arithmetic(self, true),
            Op::SExt(_) => extension(self, Tag::Signed),
            Op::ZExt(_) => extension(self, Tag::Unsigned),
            Op::Trunc(_) | Op::Extract { .. } => {
                self.numeric(result, &[a.expect("slice input")], origins());
            }
            Op::Unary(_) => self.numeric(result, &[a.expect("unary input")], origins()),
            Op::Concat | Op::LaneMap { .. } | Op::ByteSelect => {
                let (x, y) = ab();
                self.numeric(result, &[x, y], origins());
            }
            Op::Fp(i) => {
                let float = |f| match f {
                    FpFormat::F32 => Tag::Float32,
                    FpFormat::F64 => Tag::Float64,
                };
                let tag = float(i.format);
                let args = [a, b, c, d];
                let count = args.iter().flatten().count();
                let integer = |signed| if signed { Tag::Signed } else { Tag::Unsigned };
                let (input_tag, output_tag) = match i.kind {
                    FpKind::Convert(dst) => (tag, float(dst)),
                    FpKind::ToInt { signed, .. } => (tag, integer(signed)),
                    FpKind::FromInt { signed, .. } => (integer(signed), tag),
                    FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => (tag, Tag::Boolean),
                    FpKind::Add | FpKind::Sub | FpKind::Mul | FpKind::Div | FpKind::Fma
                    | FpKind::Sqrt => (tag, tag),
                };
                for x in args[..count - 1].iter().flatten() {
                    self.require(*x, input_tag, Strong, origins());
                }
                if output_tag != Tag::Boolean {
                    self.produce(result.expect("FP result"), output_tag, Strong, origins());
                }
            }
            Op::ReadReg(..) | Op::WriteReg(..) => unreachable!("versioned register handling"),
            Op::Barrier(_)
            | Op::Trap(_)
            | Op::DeviceWrite(..)
            | Op::DeviceRead(..)
            | Op::ReadInput(..) | Op::Havoc(_) => {}
        }
    }
    fn numeric(&mut self, result: Option<Node>, args: &[Node], origins: &Witnesses) {
        if let Some(result) = result {
            self.produce(result, Tag::Integer, Weak, origins);
        }
        for &arg in args {
            self.require(arg, Tag::Integer, Weak, origins);
        }
    }

    fn typed_numeric(
        &mut self,
        result: Option<Node>,
        args: &[Node],
        tag: Tag,
        origins: &Witnesses,
    ) {
        self.numeric(result, args, origins);
        if let Some(result) = result {
            self.produce(result, tag, Strong, origins);
        }
        for &arg in args {
            self.require(arg, tag, Strong, origins);
        }
    }
}

pub(crate) fn extract(
    key: Address,
    f: &Function,
    abi: &Abi<'_>,
    known: &BTreeMap<Address, Interface>,
    frame: &Frame,
    ExtractContext { indexed, ranges, immutable_literals, call_tokens, stateful, canonical_blocks, canonical_insts, code }: ExtractContext<'_>,
    provenance: Option<&Provenance>,
) -> Local {
    let mut x = Extract {
        g: Graph::default(),
        ids: BTreeMap::new(),
        defs: BTreeMap::new(),
        projection_barriers: indexed.iter().filter_map(|a| a.projection_barrier).collect(),
        register_widths: BTreeMap::new(),
        widths: BTreeMap::new(),
        facts: BTreeMap::new(),
        sources: Sources { function: key, provenance, canonical_blocks, canonical_insts },
        pointer_width: abi.pointer_width,
        pointer_displacement: abi.pointer_displacement,
        mem: vec![],
        constant_accesses: vec![],
    };
    for p in &f.params {
        let node = x.typed(p.width);
        x.ids.insert(p.id, node);
    }
    for (n, bb) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        for p in &bb.params {
            let node = x.typed(p.width);
            x.ids.insert(p.id, node);
            x.definition_fact(p.id, block, ranges);
        }
        for i in &bb.insts {
            if let Op::ReadReg(r, w) | Op::WriteReg(r, w) = i.op {
                x.register_widths.insert(r, w);
            }
            for p in &i.results {
                let node = x.typed(p.width);
                x.ids.insert(p.id, node);
                x.defs.insert(p.id, i);
                if !matches!(i.op, Op::Const(_)) {
                    x.definition_fact(p.id, block, ranges);
                }
            }
        }
    }
    x.register_widths
        .entry(abi.stack_pointer)
        .or_insert(abi.pointer_width);
    let interface = &known[&key];
    let fallback = fallback_interface(abi);
    let call_interfaces = Calls { known, stateful, tokens: call_tokens, fallback: &fallback };
    let mut live = liveness(f, &interface.outputs, &call_interfaces, abi, frame, None);
    if canonical_blocks.is_some() {
        live[0].extend(interface.inputs.iter().map(|&r| (r, u128::MAX)));
    }
    let entries: Vec<BTreeMap<_, _>> = live
        .iter()
        .map(|rs| rs.keys().map(|&r| (r, x.register(r))).collect())
        .collect();
    let mut initial = entries[0].clone();
    if f.blocks
        .iter()
        .any(|b| b.term.edges().any(|e| e.block == BlockId(0)))
    {
        // The external entry is an additional predecessor, not the loop backedge.
        for (&r, value) in &mut initial {
            let external = x.register(r);
            x.g.flow(external, *value);
            *value = external;
        }
    }
    let signature = Signature {
        params: f.params.iter().map(|p| x.ids[&p.id]).collect(),
        returns: f.returns.iter().map(|&w| x.typed(w)).collect(),
        inputs: interface.inputs.iter().map(|r| (*r, initial[r])).collect(),
        outputs: interface
            .outputs
            .iter()
            .map(|&r| (r, x.register(r)))
            .collect(),
    };
    let mut calls = BTreeMap::new();
    for (n, bb) in f.blocks.iter().enumerate() {
        let mut regs = entries[n].clone();
        let block = BlockId(n as u32);
        for (index, i) in bb.insts.iter().enumerate() {
            let site = Site::Inst(block, index);
            if let Op::ReadReg(r, _) = i.op {
                let val = *regs.entry(r).or_insert_with(|| x.register(r));
                // This SSA read and the current register version are the *same* value, not
                // independent subtype witnesses. A later write creates a different version.
                let result = x.ids[&i.results[0].id];
                x.g.flow(val, result);
                x.g.flow(result, val);
                if r == abi.stack_pointer {
                    let origins = x.sources.at(site);
                    x.produce(result, Tag::Pointer, Weak, &origins);
                }
            } else if let Op::WriteReg(r, _) = i.op {
                let val = x.arg(&i.args[0]);
                if r == abi.stack_pointer {
                    let origins = x.sources.at(site);
                    x.require(val, Tag::Pointer, Weak, &origins);
                }
                regs.insert(r, val);
            } else if let Some(literal) = immutable_literals.get(&site) {
                // An immutable word holding a known entry: a code pointer value.
                if code.is_some_and(|code| literal.value.width() == abi.pointer_width && (code.value)(literal.value.low_u64())) {
                    let (result, origins) = (x.ids[&i.results[0].id], x.sources.at(site));
                    x.produce(result, Tag::CodePointer, Weak, &origins);
                }
            } else {
                x.ordinary(i, block, index, ranges);
                if opaque(&i.op) {
                    regs.clear();
                }
            }
        }
        match &bb.term {
            Term::Call { target, continuation, .. } => {
                if destination(&bb.term).is_none() {
                    // A computed call target is a code pointer, and so is the value
                    // it is derived from by clearing mode or alignment bits.
                    let node = match transfer_root(&x.defs, target) {
                        Some(id) => x.ids[&id],
                        None => x.arg(target),
                    };
                    let origins = x.sources.at(Site::Term(block));
                    x.require(node, Tag::CodePointer, Strong, &origins);
                    let usage = transfer_use(abi, bb, Some(&f.blocks[continuation.block.0 as usize]));
                    for &o in origins.iter() { x.g.transfer_sites.entry(o).or_default().insert(usage.clone()); }
                }
                let footprint = call_interfaces.interface(block, &bb.term);
                let mode = call_tokens.bit(&bb.term);
                let mut sig = Signature::default();
                for &r in &footprint.inputs {
                    sig.inputs
                        .insert(r, *regs.entry(r).or_insert_with(|| x.register(r)));
                }
                // Where a return pops, the stack pointer comes back advanced
                // by the ABI's adjustment: assumed of an opaque callee, proved
                // by one whose returns advance it exactly so.
                let conditional_sp = abi.call_return_stack_adjust != 0 && !footprint.preserves(mode, abi.stack_pointer)
                    && (footprint.opaque || footprint.advances_stack(mode, abi));
                // May-pass liveness is not identity. A conditional data output
                // joins an opaque new value below; return scratch has no data port.
                regs.retain(|&r, _| footprint.preserves(mode, r)
                    || footprint.outputs.contains(&r) && footprint.forwards(abi, r)
                    || conditional_sp && r == abi.stack_pointer);
                if conditional_sp
                    && let Some(sp) = regs.get_mut(&abi.stack_pointer)
                {
                    let result = x.typed(abi.pointer_width);
                    x.g.affine(Affine {
                        base: *sp,
                        result,
                        delta: i64::from(abi.call_return_stack_adjust),
                        width: abi.pointer_width,
                        kind: if footprint.advances_stack(mode, abi) && !footprint.opaque {
                            AffineKind::Exact
                        } else { AffineKind::AbiCallStack },
                    });
                    *sp = result;
                }
                for &r in footprint.outputs.iter().filter(|&&r| !footprint.preserves(mode, r)) {
                    let val = x.register(r);
                    sig.outputs.insert(r, val);
                    if let Some(previous) = regs.insert(r, val) {
                        let joined = x.register(r);
                        x.g.flow(previous, joined);
                        x.g.flow(val, joined);
                        regs.insert(r, joined);
                    }
                }
                calls.insert(
                    block,
                    LocalCall {
                        target: destination(&bb.term),
                        signature: sig,
                        return_token_bit: mode,
                    },
                );
            }
            Term::Return(values) => {
                for (o, &ret) in values.iter().zip(&signature.returns) {
                    let arg = x.arg(o);
                    x.g.flow(arg, ret);
                }
            }
            Term::BranchIf { cond, .. } => {
                let v = x.arg(cond);
                let origins = x.sources.at(Site::Term(block));
                x.require(v, Tag::Boolean, Strong, &origins);
            }
            Term::IndirectJump { .. } if code.is_some_and(|code| {
                (code.dead)(key, canonical_blocks.map_or(block, |blocks| blocks[block.0 as usize]))
            }) => {}
            Term::IndirectJump { target, .. } if !frame.machine_returns.contains_key(&block) => {
                let node = match transfer_root(&x.defs, target) {
                        Some(id) => x.ids[&id],
                        None => x.arg(target),
                    };
                let origins = x.sources.at(Site::Term(block));
                x.require(node, Tag::CodePointer, Strong, &origins);
                let usage = transfer_use(abi, bb, None);
                for &o in origins.iter() { x.g.transfer_sites.entry(o).or_default().insert(usage.clone()); }
            }
            Term::IndirectJump { .. } | Term::Jump(_) | Term::TrapExit(_) => {}
        }
        if ordinary_exit(&bb.term) {
            let scratch = frame.machine_returns.get(&block).and_then(|ret| ret.scratch);
            for (&r, &v) in &signature.outputs {
                if Some(r) != scratch && let Some(&src) = regs.get(&r) {
                    x.g.flow(src, v);
                }
            }
        }
        if !ranges.reachable(block) { continue; }
        let selected = if let Term::BranchIf { cond, .. } = &bb.term {
            known_bit(ranges, block, cond).map(|bit| usize::from(!bit))
        } else { None };
        for (arm, edge) in bb.term.edges().enumerate() {
            if selected.is_some_and(|taken| arm != taken) { continue; }
            let idx = edge.block.0 as usize;
            for (&r, &dst) in &entries[idx] {
                let src = *regs.entry(r).or_insert_with(|| x.register(r));
                x.g.flow(src, dst);
            }
            for (p, o) in f.blocks[idx].params.iter().zip(&edge.args) {
                let src = x.arg(o);
                x.g.flow(src, x.ids[&p.id]);
            }
        }
    }
    enum Content {
        Web(Option<Node>),
        Stack { offset: i64, realigned: bool },
    }
    let mut slots = BTreeMap::new();
    let scoped_nodes = frame
        .scoped
        .iter()
        .map(|web| {
            let n = x.typed(web.width);
            // The web connects byte definitions, not necessarily equal scalar values.
            // A single scalar representation can summarize homogeneous definitions;
            // reads in another order use the bytes without inheriting that scalar.
            let definitions = if web.writes.is_empty() { &web.reads } else { &web.writes };
            let mut orders = definitions.iter().map(|&s| stack_order(f, s));
            let order = orders.next().filter(|&order| orders.all(|other| other == order));
            let stored = order.map(|_| n);
            slots.extend(web.writes.iter().map(|&s| (s, Content::Web(stored))));
            slots.extend(web.reads.iter().map(|&s| {
                let loaded = stored.filter(|_| order == Some(stack_order(f, s)));
                (s, Content::Web(loaded))
            }));
            n
        })
        .collect();
    let mut stack = [[None; 2]; 2];
    for (realigned, slot) in frame.slots.values().map(|slot| (false, slot))
        .chain(frame.realigned_slots.values().map(|slot| (true, slot)))
        .filter(|(_, slot)| slot.lifetime == crate::frame::SlotLifetime::Escaping)
    {
        for &site in slot.reads.iter().chain(&slot.writes) {
            slots.insert(site, Content::Stack { offset: slot.offset, realigned });
        }
    }
    let indexed: BTreeMap<_, _> = indexed.into_iter().map(|a| (a.access.site, a)).collect();
    let mut strided = BTreeMap::new();
    for (site, addr, mut field, val) in std::mem::take(&mut x.mem) {
        let origins = x.sources.at(site);
        if let Some(observation) = indexed.get(&site) {
            let a = &observation.access;
            let base = x.arg(&a.base);
            let constant_base = observation.constant_base;
            if !matches!(
                a.arithmetic,
                AddressArithmetic::SignExtended { word, .. }
                    if x.known_noncanonical(base, word, constant_base)
            ) {
                x.require(base, Tag::Pointer, Strong, &origins);
            }
            let constant_base =
                constant_base.map(|base| a.arithmetic.canonical_base(base, x.pointer_width));
            let field_offset = a.arithmetic.object_offset(a.offset).expect("checked logical offset");
            strided.insert(
                site,
                StridedAccess {
                    base,
                    constant_base,
                    offset: a.offset,
                    arithmetic: a.arithmetic,
                    stride: a.stride,
                    index: a.index,
                    index_kind: a.index_kind,
                    count_bound: a.count_bound,
                    symbolic_bound: a.symbolic_bound,
                    field: Field { offset: field_offset, ..field },
                    payload: val,
                },
            );
        }
        match slots.get(&site) {
            Some(Content::Web(web)) => {
                x.require(addr, Tag::Pointer, Strong, &origins);
                if let Some(web) = web {
                    match field.access {
                        AccessKind::Load => x.g.flow(*web, val),
                        AccessKind::Store => x.g.flow(val, *web),
                    }
                }
            }
            Some(Content::Stack { offset, realigned }) => {
                x.require(addr, Tag::Pointer, Strong, &origins);
                field.offset = *offset;
                // A shared field base would let closure synthesize a store-to-load
                // copy even across different byte orders. Keep the two views disjoint.
                let order = usize::from(stack_order(f, site) == Endian::Big);
                let base = *stack[usize::from(*realigned)][order].get_or_insert_with(|| x.typed(abi.pointer_width));
                x.field(base, field, val, &origins);
            }
            None => x.field(addr, field, val, &origins),
        }
    }
    Local {
        graph: x.g,
        values: x.ids,
        widths: x.widths,
        facts: x.facts,
        scoped_nodes,
        signature,
        calls,
        strided,
        constant_accesses: x.constant_accesses,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_gba::{AAPCS, ARM};
    use ir_core::{provenance::SourceInst, text::parse};

    #[test]
    fn recursive_definite_seed_counts_distinct_candidates_and_stops_before_overflow() {
        let (a, b, c) = (RegId(0), RegId(1), RegId(2));
        assert_eq!(scc_candidates([a, a, b].into_iter(), 2), Some(Regs::from([a, b])));
        // A tight row budget may withhold the entire must-write seed, never a partial top.
        let trailing = std::iter::from_fn(|| -> Option<RegId> { panic!("ran past candidate budget") });
        assert!(scc_candidates([a, b, c].into_iter().chain(trailing), 2).is_none());
    }

    #[test]
    fn ordinary_witnesses_on_a_guarded_slice_keep_canonical_sites() -> Result<(), String> {
        let f = parse(
            "fn @guarded(%x: bv32) -> (bv1, bv1) {
            entry:
                br_if 0:bv1, discarded, kept
            discarded:
                %dead: bv1 = slt %x, 0:bv32
                ret %dead, 0:bv1
            kept:
                %signed: bv1 = slt %x, 0:bv32
                %unsigned: bv1 = ult %x, 0:bv32
                ret %signed, %unsigned
            }",
        )?;
        let key = Address { context: ARM, pc: 0x1000 };
        let signed_site = Site::Inst(BlockId(2), 0);
        let source = Address { pc: 0x1008, ..key };
        let provenance = Provenance::from([
            (Site::Inst(BlockId(1), 0), vec![SourceInst {
                address: Address { pc: 0x1004, ..key },
                bytes: Box::new([0; 4]),
            }].into()),
            (signed_site, vec![SourceInst { address: source, bytes: Box::new([0; 4]) }].into()),
        ]);
        let sliced = crate::specialization::slice(&f, &crate::value::analyze_verified(&f)?, &provenance)
            .expect("reachable guarded slice");
        assert_eq!(sliced.canonical_blocks, [BlockId(0), BlockId(2)]);

        let local = extract(
            key,
            &sliced.function,
            &AAPCS,
            &BTreeMap::from([(key, Interface::default())]),
            &Frame::default(),
            ExtractContext {
                indexed: Vec::new(),
                ranges: &crate::value::analyze_verified(&sliced.function)?,
                immutable_literals: &BTreeMap::new(),
                call_tokens: &CallTokens::default(),
                stateful: None,
                canonical_blocks: Some(&sliced.canonical_blocks),
                canonical_insts: None,
                code: None,
            },
            Some(&sliced.provenance),
        );
        for (tag, site, address) in [
            (Tag::Signed, signed_site, Some(source)),
            (Tag::Unsigned, Site::Inst(BlockId(2), 1), None),
        ] {
            let origins = &local.graph.tag_origins[&(
                local.signature.params[0],
                Claim { direction: Requires, strength: Strong, tag },
            )];
            assert!(origins.iter().copied().eq([Origin { image: None, function: key, site, address }]));
        }
        Ok(())
    }
}
