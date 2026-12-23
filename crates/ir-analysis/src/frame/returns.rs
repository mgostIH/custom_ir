use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use arch_common::{Abi, PointerDisplacement, ReturnAddress};
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::Site,
};

use super::{Frame, ReturnRejection, token::Capture};

/// The indirect L1 exit transfers to the ABI's actual entry return address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MachineReturn {
    /// A result register carrying the restored link token, not a result at this exit.
    pub scratch: Option<RegId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Entry {
    Register(RegId),
    ReturnSlot,
    LinkWord(RegId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Pending,
    Exact { entry: Entry, load: Option<Site> },
    Unknown,
}

impl Fact {
    fn entry(entry: Entry) -> Self {
        Self::Exact { entry, load: None }
    }

    fn is(self, origin: Entry) -> bool {
        matches!(self, Self::Exact { entry, .. } if entry == origin)
    }

    fn join(self, next: Self) -> Self {
        match (self, next) {
            (Self::Pending, x) | (x, Self::Pending) => x,
            (x, y) if x == y => x,
            (Self::Exact { entry, .. }, Self::Exact { entry: next, .. }) if entry == next => {
                Self::entry(entry)
            }
            _ => Self::Unknown,
        }
    }
}

type Id = usize;
const UNKNOWN: Id = 0;
// Bound the sparse register-version graph even for synthetic IR with huge register banks.
const MAX_REGISTER_FLOW: usize = 1 << 20;

#[derive(Default)]
enum Rule {
    #[default]
    Unknown,
    Entry(Entry),
    Copy(Id),
    Write(Id, Site),
    Select([Id; 3]),
    Join(Vec<Id>),
    Load(Id, Site),
    Convert(Id, Entry, Entry),
    // These operands may have real uses, but they do not prove an entry value.
    Other(Vec<Id>),
}

impl Rule {
    fn inputs(&self) -> &[Id] {
        match self {
            Self::Join(ids) | Self::Other(ids) => ids,
            Self::Select(ids) => ids,
            Self::Copy(id) | Self::Write(id, _) | Self::Load(id, _) | Self::Convert(id, ..) => std::slice::from_ref(id),
            Self::Entry(_) | Self::Unknown => &[],
        }
    }

    fn fact(&self, facts: &[Fact]) -> Fact {
        match self {
            Self::Entry(entry) => Fact::entry(*entry),
            Self::Unknown | Self::Other(_) => Fact::Unknown,
            Self::Copy(id) | Self::Write(id, _) => facts[*id],
            Self::Select([_, yes, no]) => facts[*yes].join(facts[*no]),
            Self::Join(ids) => ids.iter().fold(Fact::Pending, |a, &b| a.join(facts[b])),
            Self::Load(id, site) => match facts[*id] {
                Fact::Exact { entry, .. } => Fact::Exact { entry, load: Some(*site) },
                f @ (Fact::Pending | Fact::Unknown) => f,
            },
            Self::Convert(id, from, to) => match facts[*id] {
                Fact::Exact { entry, load } if entry == *from => Fact::Exact { entry: *to, load },
                Fact::Pending => Fact::Pending,
                Fact::Exact { .. } | Fact::Unknown => Fact::Unknown,
            },
        }
    }
}

#[derive(Default)]
struct ExitRegs {
    last: HashMap<RegId, Id>,
    opaque: bool,
}

struct Definition<'a> {
    id: Id,
    width: Width,
    inst: Option<&'a Inst>,
}

struct Flow<'a> {
    rules: Vec<Rule>,
    values: HashMap<ValueId, Definition<'a>>,
    regs: HashMap<(usize, RegId), Id>,
    requested: Vec<(usize, RegId)>,
}

impl<'a> Flow<'a> {
    fn new(f: &'a Function) -> Self {
        let mut flow = Self {
            rules: vec![Rule::Unknown],
            values: HashMap::new(),
            regs: HashMap::new(),
            requested: Vec::new(),
        };
        let mut define = |binding: &Binding, inst| {
            let id = flow.push(Rule::Unknown);
            flow.values.insert(binding.id, Definition { id, width: binding.width, inst });
        };
        for p in &f.params { define(p, None); }
        for block in &f.blocks {
            for p in &block.params { define(p, None); }
            for inst in &block.insts {
                for binding in &inst.results { define(binding, Some(inst)); }
            }
        }
        flow
    }

    fn push(&mut self, rule: Rule) -> Id {
        let id = self.rules.len();
        self.rules.push(rule);
        id
    }

    fn operand(&self, arg: &Operand) -> Id {
        match arg {
            Operand::Imm(_) => UNKNOWN,
            Operand::Value(id) => self.values[id].id,
        }
    }

    fn inst(&self, arg: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = arg else { return None };
        self.values[id].inst
    }

    fn width(&self, arg: &Operand) -> Width {
        match arg {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.values[id].width,
        }
    }

    fn imm(&self, arg: &Operand, width: Width) -> Option<u64> {
        let bits = match arg {
            Operand::Imm(bits) => bits,
            Operand::Value(_) => {
                let Op::Const(bits) = &self.inst(arg)?.op else { return None };
                bits
            }
        };
        (bits.width() == width).then(|| bits.low_u64())
    }

    fn reg(&mut self, n: usize, state: &ExitRegs, reg: RegId) -> Id {
        if let Some(&id) = state.last.get(&reg) { return id; }
        if state.opaque { return UNKNOWN; }
        if let Some(&id) = self.regs.get(&(n, reg)) { return id; }
        let id = self.push(Rule::Unknown);
        self.regs.insert((n, reg), id);
        self.requested.push((n, reg));
        id
    }

    // Follow only value-preserving edges from this exit. A hazard in
    // another branch, or on an unrelated load, is not a rejection cause.
    fn obstruction(&self, root: Id, captures: &BTreeMap<Site, Capture>) -> Option<(ReturnRejection, Site)> {
        if captures.is_empty() { return None; }
        let mut pending = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) { continue; }
            match &self.rules[id] {
                Rule::Load(_, site) => {
                    if let Some(Err(cause)) = captures.get(site) { return Some(*cause); }
                }
                Rule::Select([_, yes, no]) => pending.extend([yes, no]),
                Rule::Join(ids) => pending.extend(ids),
                Rule::Copy(id) | Rule::Write(id, _) | Rule::Convert(id, ..) => pending.push(*id),
                Rule::Other(_) | Rule::Unknown | Rule::Entry(_) => {}
            }
        }
        None
    }

    fn solve(&self) -> Vec<Fact> {
        let mut users = vec![Vec::new(); self.rules.len()];
        for (i, rule) in self.rules.iter().enumerate() {
            if !matches!(rule, Rule::Other(_)) {
                for &dep in rule.inputs() { users[dep].push(i); }
            }
        }
        // Pending is bottom, not unknown. Cycles with an entry dependency can prove
        // equality; cycles with no source never prove anything.
        let mut facts = vec![Fact::Pending; self.rules.len()];
        let mut queued = vec![true; self.rules.len()];
        let mut work: VecDeque<_> = (0..self.rules.len()).collect();
        while let Some(i) = work.pop_front() {
            queued[i] = false;
            let next = self.rules[i].fact(&facts);
            if next != facts[i] {
                facts[i] = next;
                for &user in &users[i] {
                    if !std::mem::replace(&mut queued[user], true) { work.push_back(user); }
                }
            }
        }
        facts
    }
}

fn at(f: &Function, site: Site) -> &Inst {
    let Site::Inst(block, index) = site else { unreachable!("stack access is an instruction") };
    &f.blocks[block.0 as usize].insts[index]
}

fn read_endian(inst: &Inst) -> Endian {
    let (Op::ReadMem(access) | Op::WriteMem(access)) = inst.op else {
        unreachable!("recovered stack access")
    };
    access.endian
}

/// Same target normalization as the interworking transfer, but under a
/// separately checked incoming token bit. Merely branching through LR is not enough.
fn fixed_token<'a>(
    flow: &Flow<'a>, abi: &Abi<'_>, context: Option<ContextId>, mode: &Operand, target: &Operand,
) -> Option<(bool, &'a Operand)> {
    let mode = ContextId(flow.imm(mode, Width::B32)? as u32);
    if abi.pointer_width != Width::B32 || context.is_some_and(|entry| entry != mode) { return None; }
    let thumb = abi.code_pointer.decode(1).is_some_and(|addr| addr.context == mode);
    if !thumb && !abi.code_pointer.decode(0).is_some_and(|addr| addr.context == mode) { return None; }
    let and = flow.inst(target)?;
    let [a, b] = and.args.as_slice() else { return None };
    if and.op != Op::Binary(Binary::And) { return None; }
    let mask = u64::from(if thumb { !1u32 } else { !3u32 });
    let raw = if flow.imm(a, Width::B32) == Some(mask) { b }
        else if flow.imm(b, Width::B32) == Some(mask) { a } else { return None };
    (flow.width(raw) == Width::B32).then_some((thumb, raw))
}


#[allow(clippy::too_many_arguments)]
pub(super) fn classify(
    f: &Function,
    abi: &Abi<'_>,
    context: Option<ContextId>,
    stack_at_exit: &[Option<i64>],
    frame: &mut Frame,
    preserves: Option<&crate::value::Preserves<'_>>,
    reachable: impl Fn(usize) -> bool,
    captures: &BTreeMap<Site, Capture>,
) {
    let link = match abi.return_address {
        ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
        ReturnAddress::None | ReturnAddress::Stack { .. } => None,
    };
    let mut widths = HashMap::new();
    let mut writes = BTreeSet::new();
    let mut restores_stack = false;
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op {
            widths.insert(reg, width);
            if matches!(inst.op, Op::WriteReg(..)) && abi.callee_saved.contains(&reg) {
                if reg == abi.stack_pointer {
                    restores_stack = true;
                } else {
                    writes.insert(reg);
                }
            }
        }
    }
    if writes.is_empty() && !restores_stack && (abi.return_address == ReturnAddress::None
        || !f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. }) || super::is_tail_call(f, &b.term))) {
        return;
    }
    let fp_args = || abi.fp_args.iter().copied().filter(|reg| widths.contains_key(reg));
    let fp_results = || abi.fp_results.iter().copied().filter(|reg| widths.contains_key(reg));
    let register_demand = widths.len().saturating_add(abi.args.len())
        .saturating_add(abi.results.len()).saturating_add(abi.callee_saved.len());
    if register_demand.saturating_mul(f.blocks.len()) > MAX_REGISTER_FLOW {
        for (i, b) in f.blocks.iter().enumerate() {
            if matches!(b.term, Term::IndirectJump { .. }) {
                frame.return_rejections.insert(BlockId(i as u32), ReturnRejection::RegisterFlowLimit);
            }
        }
        return;
    }
    // The link register also has its entry value where the function never touches it.
    let entry = |reg| (reg != abi.stack_pointer && abi.callee_saved.contains(&reg)
        || Some(reg) == link && widths.get(&reg).is_none_or(|&width| width == abi.pointer_width)).then_some(Entry::Register(reg));
    // Only the ABI's entry code pointer, not arbitrary 64-bit entry register data,
    // may be reconstructed from a sign-extended pointer word.
    let code_word = match (link, abi.pointer_displacement) {
        (Some(reg), PointerDisplacement::SignExtended(word)) => Some((reg, word)),
        _ => None,
    };
    let mut flow = Flow::new(f);
    let mut memory = BTreeMap::new();
    let mut stores = BTreeMap::new();
    for web in &frame.scoped {
        let stores_of_web = web.writes.iter().map(|&site| at(f, site));
        let deps: Vec<_> = stores_of_web.clone().map(|i| flow.operand(&i.args[1])).collect();
        let saved = flow.push(Rule::Join(deps));
        let stored_endian = web.writes.first().map(|&site| read_endian(at(f, site)))
            .filter(|&e| stores_of_web.clone().all(|i| read_endian(i) == e));
        // An implicit entry version is unknown except for the exact ABI return slot.
        for &read in &web.reads {
            let endian = read_endian(at(f, read));
            let id = if web.has_entry {
                if web.writes.is_empty() && web.offset == 0 && web.width == abi.pointer_width
                    && web.realigned.is_none()
                    && matches!(abi.return_address, ReturnAddress::Stack { endian: e, .. } if e == endian)
                {
                    flow.push(Rule::Entry(Entry::ReturnSlot))
                } else {
                    UNKNOWN
                }
            } else if stored_endian == Some(endian) {
                saved
            } else {
                UNKNOWN
            };
            memory.insert(read, id);
        }
        if !web.has_entry
            && (web.offset < 0 || frame.slot_for_web(web).is_private_local())
            && !web.reads.is_empty()
            && web.reads.iter().all(|&read| Some(read_endian(at(f, read))) == stored_endian)
        {
            for &site in &web.writes { stores.insert(site, saved); }
        }
    }
    let mut predecessors = vec![Vec::new(); f.blocks.len()];
    let mut states = Vec::with_capacity(f.blocks.len());
    let mut return_exits = Vec::new();
    let mut read_sites = Vec::new();
    for (n, b) in f.blocks.iter().enumerate() {
        let mut state = ExitRegs::default();
        for (i, inst) in b.insts.iter().enumerate() {
            let site = Site::Inst(BlockId(n as u32), i);
            if let Op::WriteReg(reg, _) = inst.op {
                let value = flow.operand(&inst.args[0]);
                state.last.insert(reg, flow.push(Rule::Write(value, site)));
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                state.last.clear();
                state.opaque = true;
            } else if let Some(binding) = inst.results.first() {
                let rule = match inst.op {
                    Op::ReadReg(reg, _) => {
                        let source = flow.reg(n, &state, reg);
                        read_sites.push((site, reg, flow.values[&binding.id].id));
                        Rule::Copy(source)
                    }
                    Op::ReadMem(_) => Rule::Load(memory.get(&site).copied().unwrap_or(UNKNOWN), site),
                    Op::Select => Rule::Select(std::array::from_fn(|i| flow.operand(&inst.args[i]))),
                    Op::Extract { lo: 0, .. } | Op::Trunc(_) | Op::SExt(_) | Op::ZExt(_)
                        if flow.width(&inst.args[0]) == binding.width => Rule::Copy(flow.operand(&inst.args[0])),
                    Op::Extract { lo: 0, .. } | Op::Trunc(_) | Op::SExt(_) if code_word.is_some() => {
                        let (reg, word) = code_word.expect("matched code word");
                        let input = flow.width(&inst.args[0]);
                        let id = flow.operand(&inst.args[0]);
                        if inst.op == Op::SExt(abi.pointer_width) && input == word {
                            Rule::Convert(id, Entry::LinkWord(reg), Entry::Register(reg))
                        } else if !matches!(inst.op, Op::SExt(_)) && input == abi.pointer_width && binding.width == word {
                            Rule::Convert(id, Entry::Register(reg), Entry::LinkWord(reg))
                        } else {
                            Rule::Other(vec![id])
                        }
                    }
                    Op::Const(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::DeviceRead(..) => Rule::Unknown,
                    Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Extract { .. }
                    | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. }
                    | Op::ByteSelect | Op::Fp(_) | Op::WriteReg(..) | Op::WriteMem(_)
                    | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceWrite(..) => {
                        Rule::Other(inst.args.iter().map(|arg| flow.operand(arg)).collect())
                    }
                };
                flow.rules[flow.values[&binding.id].id] = rule;
                for result in &inst.results[1..] {
                    flow.rules[flow.values[&result.id].id] = Rule::Other(inst.args.iter().map(|arg| flow.operand(arg)).collect());
                }
            }
        }
        for edge in b.term.edges() {
            predecessors[edge.block.0 as usize].push((n, edge));
        }
        states.push(state);
    }
    for (n, b) in f.blocks.iter().enumerate() {
        for (i, param) in b.params.iter().enumerate() {
            flow.rules[flow.values[&param.id].id] = Rule::Join(predecessors[n].iter()
                .map(|&(_, edge)| flow.operand(&edge.args[i])).collect());
        }
        if matches!(b.term, Term::Return(_) | Term::IndirectJump { .. }) {
            for &reg in &writes { flow.reg(n, &states[n], reg); }
            for reg in abi.results.iter().copied().chain(fp_results()) { flow.reg(n, &states[n], reg); }
            if matches!(abi.return_address, ReturnAddress::Interwork { .. }) {
                for &reg in widths.keys() { flow.reg(n, &states[n], reg); }
            }
        } else if matches!(b.term, Term::Call { .. }) {
            for reg in abi.args.iter().chain(abi.callee_saved).copied().chain(fp_args()) {
                flow.reg(n, &states[n], reg);
            }
        }
    }
    // A constant transfer with the entry stack pointer may be a tail call, and
    // a discovered tail call must still be one: with a link register, ask
    // whether it still holds its entry value.
    let constant = |context, target| flow.imm(context, Width::B32).is_some() && flow.imm(target, abi.pointer_width).is_some();
    let tails: Vec<usize> = f.blocks.iter().enumerate().filter(|&(n, b)| stack_at_exit[n] == Some(0) && match &b.term {
        Term::IndirectJump { context, .. } => flow.imm(context, Width::B32).is_some(),
        term @ Term::Call { context, target, .. } => super::is_tail_call(f, term) && constant(context, target),
        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => false,
    }).map(|(n, _)| n).collect();
    if let Some(reg) = link {
        for &n in &tails { flow.reg(n, &states[n], reg); }
    }
    let mut initial = HashMap::new();
    let mut i = 0;
    while let Some(&(n, reg)) = flow.requested.get(i) {
        i += 1;
        let mut deps = Vec::with_capacity(predecessors[n].len() + usize::from(n == 0));
        if n == 0 {
            let id = *initial.entry(reg).or_insert_with(|| entry(reg).map_or(UNKNOWN, |e| flow.push(Rule::Entry(e))));
            deps.push(id);
        }
        for &(from, _) in &predecessors[n] {
            let term = &f.blocks[from].term;
            let preserved = preserves.map_or_else(
                || reg == abi.stack_pointer || abi.callee_saved.contains(&reg),
                |proof| proof(term, reg),
            );
            deps.push(if !preserved && matches!(term, Term::Call { .. }) {
                UNKNOWN
            } else {
                flow.reg(from, &states[from], reg)
            });
        }
        let id = flow.regs[&(n, reg)];
        flow.rules[id] = Rule::Join(deps);
    }
    let facts = flow.solve();
    // Only the exit matcher gets this second solution. Even a perfect
    // return-token capture cannot justify restoring a GPR or a tail jump.
    let mut original = Vec::new();
    for (&read, &capture) in captures {
        let Ok(write) = capture else { continue };
        let load = at(f, read);
        let endian = read_endian(load);
        let source = if let Some(save) = write {
            let store = at(f, save);
            if read_endian(store) != endian { continue; }
            flow.operand(&store.args[1])
        } else if matches!(abi.return_address, ReturnAddress::Stack { endian: e, .. } if e == endian) {
            flow.push(Rule::Entry(Entry::ReturnSlot))
        } else { continue };
        let id = flow.values[&load.results[0].id].id;
        original.push((id, std::mem::replace(&mut flow.rules[id], Rule::Load(source, read))));
    }
    let alternate = (!original.is_empty()).then(|| flow.solve());
    for (id, rule) in original { flow.rules[id] = rule; }
    let tokens = alternate.as_deref().unwrap_or(&facts);
    let mut token_only = false;
    let reg_at_exit = |n: usize, reg| {
        let state = &states[n];
        state.last.get(&reg).copied().unwrap_or_else(|| {
            if state.opaque { UNKNOWN } else { *flow.regs.get(&(n, reg)).unwrap_or(&UNKNOWN) }
        })
    };
    let mut all_exits_known = true;
    let mut fixed_mode = None;
    let mut fixed_complete = true;
    let fact_at_exit = |n, reg| facts[reg_at_exit(n, reg)];
    for (n, b) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        if let Term::IndirectJump { context: mode, target } = &b.term {
            let interwork = matches!(abi.return_address, ReturnAddress::Interwork { .. })
                .then(|| ir_passes::returns::interwork_token(mode, target, |arg| flow.inst(arg))).flatten();
            let fixed = if matches!(abi.return_address, ReturnAddress::Interwork { .. }) && interwork.is_none() {
                fixed_token(&flow, abi, context, mode, target)
            } else { None };
            let raw = interwork.or(fixed.map(|(_, raw)| raw)).unwrap_or(target);
            let root = flow.operand(raw);
            let mut reject = |fallback| {
                if let Some((reason, site)) = flow.obstruction(root, captures) {
                    let seed = match reason {
                        ReturnRejection::PointerStoreBeforeLoad => ReturnRejection::PointerStore,
                        ReturnRejection::BranchConditionBeforeLoad => ReturnRejection::BranchCondition,
                        ReturnRejection::ArgumentConflict | ReturnRejection::CallArgumentAboveSpill => ReturnRejection::CallArgument,
                        ReturnRejection::FloorAboveSlot => ReturnRejection::CallFrame,
                        ReturnRejection::WrongContext
                        | ReturnRejection::UnsupportedWidth
                        | ReturnRejection::StackPointerLost
                        | ReturnRejection::WrongExitSp
                        | ReturnRejection::NoWeb
                        | ReturnRejection::EscapingReturnSlot
                        | ReturnRejection::Overlap
                        | ReturnRejection::NoEntryLinkProvenance
                        | ReturnRejection::InvalidInterworkTarget
                        | ReturnRejection::IncompleteFixedMode
                        | ReturnRejection::RegisterFlowLimit
                        | ReturnRejection::PointerStore
                        | ReturnRejection::BranchCondition
                        | ReturnRejection::CallArgument
                        | ReturnRejection::CallFrame
                        | ReturnRejection::CallTarget
                        | ReturnRejection::JumpTarget
                        | ReturnRejection::ReturnValue
                        | ReturnRejection::ResultEscape
                        | ReturnRejection::TrapOrBarrier
                        | ReturnRejection::OpaqueEffect
                        | ReturnRejection::StackUnknown
                        | ReturnRejection::UnknownStore
                        | ReturnRejection::NonEntryCanary
                        | ReturnRejection::UnknownBorrower
                        | ReturnRejection::BorrowerOverlap
                        | ReturnRejection::BorrowerBounds
                        | ReturnRejection::BorrowerLive
                        | ReturnRejection::BorrowerDepth => reason,
                    };
                    frame.return_causes.insert(block, (seed, site));
                    reason
                } else if fallback == ReturnRejection::EscapingReturnSlot && let Some((seed, site)) = frame.return_escape {
                    // A rejected cookie or strict-memory contract has no
                    // supplemental walk. Report its actual failed premise,
                    // not an invented path from a publication to this load.
                    frame.return_causes.insert(block, (seed, site));
                    if seed == ReturnRejection::ReturnValue { ReturnRejection::ResultEscape } else { seed }
                } else { fallback }
            };
            let matched = match abi.return_address {
                ReturnAddress::None => None,
                ReturnAddress::Stack { context: fixed, .. } => {
                    let wrong_exit_sp = stack_at_exit[n] != Some(i64::from(abi.pointer_width.bits() / 8));
                    #[cfg(test)]
                    let wrong_exit_sp = wrong_exit_sp && !super::oracle_tests::ignoring(super::oracle_tests::Mutant::ExitSp);
                    let failure = if context.is_some_and(|c| c != fixed) || flow.imm(mode, Width::B32) != Some(u64::from(fixed.0)) {
                        Some(ReturnRejection::WrongContext)
                    } else if flow.width(target) != abi.pointer_width { Some(ReturnRejection::UnsupportedWidth) }
                    else if stack_at_exit[n].is_none() { Some(ReturnRejection::StackPointerLost) }
                    else if wrong_exit_sp { Some(ReturnRejection::WrongExitSp) }
                    else if !tokens[root].is(Entry::ReturnSlot) { Some(reject(frame.return_slot_rejection.unwrap_or(ReturnRejection::NoWeb))) }
                    else { None };
                    if let Some(reason) = failure { frame.return_rejections.insert(block, reason); }
                    failure.is_none().then_some(None)
                }
                ReturnAddress::Link { reg, contexts } => {
                    if !contexts.iter().any(|&c| context.is_none_or(|source| source == c)
                        && flow.imm(mode, Width::B32) == Some(u64::from(c.0))) {
                        frame.return_rejections.insert(block, ReturnRejection::WrongContext);
                        None
                    } else if flow.width(target) != abi.pointer_width {
                        frame.return_rejections.insert(block, ReturnRejection::UnsupportedWidth);
                        None
                    } else { tokens[root].is(Entry::Register(reg)).then_some(None) }
                }
                ReturnAddress::Interwork { reg } => interwork.and_then(|raw| {
                    if flow.width(raw) != abi.pointer_width { return None; }
                    let fact = tokens[root];
                    #[cfg(test)]
                    if super::oracle_tests::ignoring(super::oracle_tests::Mutant::MissingLink) { return Some(None); }
                    if !fact.is(Entry::Register(reg)) { return None; }
                    let mut carriers = widths.keys().copied().filter(|&r| tokens[reg_at_exit(n, r)] == fact);
                    let scratch = if matches!(fact, Fact::Exact { load: Some(_), .. }) {
                        carriers.next().filter(|&r| r != reg && abi.results.contains(&r) && carriers.next().is_none())
                    } else {
                        None
                    };
                    Some(scratch)
                }),
            };
            if let Some(scratch) = matched {
                frame.machine_returns.insert(block, MachineReturn { scratch });
                token_only |= facts[root] != tokens[root];
            } else {
                if let ReturnAddress::Interwork { reg } = abi.return_address
                    && let Some((bit, _)) = fixed
                    && tokens[root].is(Entry::Register(reg))
                    && fixed_mode.is_none_or(|prior| prior == bit)
                {
                    fixed_mode = Some(bit);
                    token_only |= facts[root] != tokens[root];
                    frame.fixed_returns.insert(block, bit);
                } else {
                    fixed_complete = false;
                    if link.is_some() {
                        let failure = if matches!(abi.return_address, ReturnAddress::Interwork { .. })
                            && interwork.is_none() && fixed.is_none() { ReturnRejection::InvalidInterworkTarget }
                        else if stack_at_exit[n].is_none() { ReturnRejection::StackPointerLost }
                        else { ReturnRejection::NoEntryLinkProvenance };
                        frame.return_rejections.entry(block).or_insert_with(|| reject(failure));
                    }
                }
                all_exits_known = false;
            }
        }
        if matches!(b.term, Term::Return(_)) || frame.machine_returns.contains_key(&block)
            || frame.fixed_returns.contains_key(&block)
        {
            return_exits.push(n);
            writes.retain(|&r| fact_at_exit(n, r).is(Entry::Register(r)));
            restores_stack &= stack_at_exit[n] == Some(0);
        }
    }
    if !fixed_complete {
        for &block in frame.fixed_returns.keys() {
            frame.return_rejections.insert(block, ReturnRejection::IncompleteFixedMode);
        }
        frame.fixed_returns.clear();
    }
    for n in tails {
        let block = BlockId(n as u32);
        if frame.machine_returns.contains_key(&block) || frame.fixed_returns.contains_key(&block) {
            continue;
        }
        let intact = match abi.return_address {
            ReturnAddress::None => false,
            ReturnAddress::Stack { .. } => frame.return_slot_intact,
            ReturnAddress::Link { reg, .. } | ReturnAddress::Interwork { reg } => fact_at_exit(n, reg).is(Entry::Register(reg)),
        };
        if intact {
            frame.tail_ready.insert(block);
        }
    }
    if return_exits.is_empty() || token_only { return; }
    if !all_exits_known {
        if !frame.fixed_returns.is_empty() {
            if restores_stack { writes.insert(abi.stack_pointer); }
            frame.fixed_preserved = writes;
        }
        return;
    }
    if restores_stack {
        // SP reads and writes still participate in actual address computation.
        frame.preserved_registers.insert(abi.stack_pointer);
    }
    if writes.is_empty() { return; }
    frame.preserved_registers.extend(&writes);
    let mut restoring = BTreeMap::new();
    let mut seen = vec![false; facts.len()];
    let mut pending = Vec::new();
    for n in return_exits {
        pending.extend(writes.iter().map(|&r| reg_at_exit(n, r)));
    }
    // Only the writes actually reaching a normal exit are restoration candidates.
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut seen[id], true) { continue; }
        match &flow.rules[id] {
            Rule::Join(ids) => pending.extend(ids),
            Rule::Write(value, site) => { restoring.insert(*site, (id, *value)); }
            Rule::Unknown | Rule::Entry(_) | Rule::Copy(_) | Rule::Select(_)
            | Rule::Load(..) | Rule::Convert(..) | Rule::Other(_) => {}
        }
    }
    // A real payload use of any load in a save web walks back to its stores. As
    // a result, a save may also be a real entry-register input on the same path.
    let terminal_host = f.blocks.iter().enumerate().any(|(n, b)| reachable(n)
        && matches!(b.term, Term::TrapExit(_)) && b.insts.iter().any(|i| matches!(i.op, Op::Trap(_))));
    let save_only = |site| !terminal_host && stores.get(&site).is_some_and(|&id| {
        matches!(facts[id], Fact::Exact { entry: Entry::Register(reg), .. } if frame.preserved_registers.contains(&reg))
    });
    let mut bookkeeping = Vec::new();
    for (n, b) in f.blocks.iter().enumerate() {
        if !reachable(n) { continue; }
        for (i, inst) in b.insts.iter().enumerate() {
            let site = Site::Inst(BlockId(n as u32), i);
            if let Some(&(_, value)) = restoring.get(&site) {
                bookkeeping.push(value);
                continue;
            }
            if inst.op.is_pure() || matches!(inst.op, Op::ReadReg(..)) {
                continue;
            }
            let args = if matches!(inst.op, Op::WriteMem(_)) && save_only(site) {
                bookkeeping.push(flow.operand(&inst.args[1]));
                &inst.args[..1]
            } else {
                &inst.args
            };
            pending.extend(args.iter().map(|arg| flow.operand(arg)));
        }
        if matches!(b.term, Term::Return(_) | Term::IndirectJump { .. }) {
            let scratch = frame.machine_returns.get(&BlockId(n as u32)).and_then(|ret| ret.scratch);
            pending.extend(abi.results.iter().copied().chain(fp_results())
                .filter(|&reg| Some(reg) != scratch).map(|reg| reg_at_exit(n, reg)));
        } else if matches!(b.term, Term::Call { .. }) {
            // Explicit and implicit register arguments can make a restored value a real use.
            pending.extend(abi.args.iter().chain(abi.callee_saved).copied().chain(fp_args()).map(|reg| reg_at_exit(n, reg)));
        }
        match &b.term {
            Term::Jump(_) => (),
            Term::BranchIf { cond, .. } => pending.push(flow.operand(cond)),
            Term::Call { target, context, .. } | Term::IndirectJump { target, context } => {
                pending.extend([flow.operand(target), flow.operand(context)]);
            }
            Term::Return(args) => pending.extend(args.iter().map(|arg| flow.operand(arg))),
            Term::TrapExit(_) => (),
        }
    }
    let trace = |mut pending: Vec<Id>| {
        let mut visited = vec![false; facts.len()];
        while let Some(id) = pending.pop() {
            if id == UNKNOWN || std::mem::replace(&mut visited[id], true) { continue; }
            pending.extend(flow.rules[id].inputs());
        }
        visited
    };
    let real = trace(pending);
    let bookkeeping = trace(bookkeeping);
    frame.restore_writes.extend(restoring.into_iter().filter_map(|(site, (id, _))| (!real[id]).then_some(site)));
    for (site, reg, id) in read_sites {
        if frame.preserved_registers.contains(&reg) && bookkeeping[id] && !real[id] {
            frame.save_reads.insert(site);
        }
    }
}
