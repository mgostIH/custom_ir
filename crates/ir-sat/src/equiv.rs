//! Translation validation for verified, acyclic, bitvector L0 and L1 functions.
//!
//! Register operations access independent, initialized, infallible cells. The register
//! bank is the union of cells mentioned by either function. Ordinary memory and input
//! events are ordered; they expose registers only at a possible fault under
//! [`MemoryContract::PreciseFaults`]. Devices, barriers, explicit trap instructions,
//! and call suspensions expose the current bank and may replace it on continuation.
//! Terminal returns, indirect jumps, and trap exits always expose the bank.
//!
//! This compares host interactions, not a particular RAM, device, or callee. Read
//! results and replacement registers are arbitrary, shared by dynamic event ordinal
//! across both runs. No assumptions about address aliasing or host state are made.
//! Comparing every event (including possible fault snapshots) checks all fault prefixes
//! without choosing an address or fault schedule. Cycles and floating point are rejected.

use std::collections::{BTreeMap, HashMap, btree_map::Entry};

use ir_core::{
    MemoryContract,
    ast::{
        Access, BarrierReason, Bits, Edge, Function, Op, Operand, RegId, Term, TrapReason, ValueId,
        Width,
    },
    memory::RegisterEffect,
    verify::verify,
};

use crate::{Aig, Lit, Model, Word, blast};

mod ram;
pub use ram::{
    CallContract, OpaqueCalls, PrivateStack, RamCall, RamCallResult, RamContract, RamCounterexample, RamExit, RamHostState,
    RamLimits, RamOutcome, verify_ram_equivalence,
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ObservationKind {
    ReadMem(Access),
    WriteMem(Access),
    ReadInput(u32, Width),
    DeviceRead(u32, Width),
    DeviceWrite(u32, Width),
    Trap(TrapReason),
    Barrier(BarrierReason),
    Call,
    Return,
    IndirectJump,
    TrapExit(TrapReason),
}

/// One observable host request or control exit. Memory addresses and control targets are
/// zero-extended to 64 bits. `registers` is empty where no snapshot is observable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Observation {
    pub kind: ObservationKind,
    pub args: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Counterexample {
    /// Values in function parameter order, shared by both runs.
    pub inputs: Vec<Bits>,
    pub initial_registers: BTreeMap<RegId, Bits>,
    /// Shared host read values, keyed by zero-based event ordinal and result width.
    pub host_reads: BTreeMap<(usize, Width), Bits>,
    /// Shared host register replacements, keyed by event ordinal and register ID.
    pub host_registers: BTreeMap<(usize, RegId), Bits>,
    /// First mismatch in this model, counting both host events and control exits.
    /// Host witness tables can also contain values unused along the concrete prefix.
    pub ordinal: usize,
    pub left: Observation,
    pub right: Observation,
}

/// Checks equivalence under the normal memory contract.
pub fn equivalence(left: &Function, right: &Function) -> Result<Option<Counterexample>, String> {
    equivalence_with_contract(left, right, MemoryContract::Normal)
}

/// Returns `None` for equivalent functions, or concrete shared inputs and host responses
/// that distinguish their behavior. The functions must have identical parameter widths
/// and agree on the widths of all registers they both mention.
pub fn equivalence_with_contract(
    left: &Function,
    right: &Function,
    contract: MemoryContract,
) -> Result<Option<Counterexample>, String> {
    if left
        .params
        .iter()
        .map(|p| p.width)
        .ne(right.params.iter().map(|p| p.width))
    {
        return Err("function parameter widths differ".into());
    }
    let mut registers = BTreeMap::new();
    let left_plan = plan(left, &mut registers).map_err(|error| format!("left: {error}"))?;
    let right_plan = plan(right, &mut registers).map_err(|error| format!("right: {error}"))?;
    let registers: Vec<_> = registers.into_iter().collect();
    // Include the ordinal of the terminal observation, after the last host event.
    let mut encoding = Encoding::new(bit_length(left_plan.events.max(right_plan.events)));
    let inputs: Vec<_> = left
        .params
        .iter()
        .map(|p| encoding.fresh(p.width))
        .collect();
    let initial: Vec<_> = registers
        .iter()
        .map(|&(_, width)| encoding.fresh(width))
        .collect();
    let traces = [
        encoding
            .lower(left, left_plan, &registers, &inputs, &initial, contract)
            .map_err(|error| format!("left: {error}"))?,
        encoding
            .lower(right, right_plan, &registers, &inputs, &initial, contract)
            .map_err(|error| format!("right: {error}"))?,
    ];
    let traces = traces.each_ref().map(Vec::as_slice);
    let mismatch = encoding.difference(traces, &registers);
    let Some(model) = encoding.aig.solve(&[mismatch])? else {
        return Ok(None);
    };
    encoding
        .witness(&model, traces, &registers, &inputs, &initial)
        .map(Some)
}

fn bit_length(n: usize) -> usize {
    (usize::BITS - n.leading_zeros()).max(1) as usize
}

struct Plan {
    order: Vec<usize>,
    events: usize,
}

fn plan(function: &Function, registers: &mut BTreeMap<RegId, Width>) -> Result<Plan, String> {
    verify(function)?;
    let mut incoming = vec![0_usize; function.blocks.len()];
    for edge in function.blocks.iter().flat_map(|b| b.term.edges()) {
        incoming[edge.block.0 as usize] += 1;
    }
    let mut order = Vec::with_capacity(incoming.len());
    let mut before = vec![0; incoming.len()];
    let mut events = 0;
    if incoming[0] == 0 {
        order.push(0);
    }
    let mut i = 0;
    while let Some(&block) = order.get(i) {
        let body = &function.blocks[block];
        let mut after = before[block] + usize::from(matches!(body.term, Term::Call { .. }));
        for inst in &body.insts {
            match classify(&inst.op) {
                Instruction::Fp => {
                    return Err("SAT equivalence does not support floating point".into());
                }
                Instruction::Havoc => {
                    return Err("SAT equivalence compares executions; havoc leaves a value no execution determines".into());
                }
                Instruction::ReadReg(id, width) | Instruction::WriteReg(id, width) => {
                    if registers
                        .insert(id, width)
                        .is_some_and(|prior| prior != width)
                    {
                        return Err(format!(
                            "functions disagree on the width of register {}",
                            id.0
                        ));
                    }
                }
                Instruction::Host(_) => after += 1,
                Instruction::Pure => {}
            }
        }
        events = events.max(after);
        for edge in body.term.edges() {
            let dest = edge.block.0 as usize;
            before[dest] = before[dest].max(after);
            incoming[dest] -= 1;
            if incoming[dest] == 0 {
                order.push(dest);
            }
        }
        i += 1;
    }
    if order.len() != incoming.len() {
        return Err("SAT equivalence requires an acyclic CFG".into());
    }
    Ok(Plan { order, events })
}

enum Instruction {
    Pure,
    Fp,
    Havoc,
    ReadReg(RegId, Width),
    WriteReg(RegId, Width),
    Host(ObservationKind),
}

fn classify(op: &Op) -> Instruction {
    use ObservationKind as Kind;
    let kind = match *op {
        Op::ReadReg(id, width) => return Instruction::ReadReg(id, width),
        Op::WriteReg(id, width) => return Instruction::WriteReg(id, width),
        Op::ReadMem(access) => Kind::ReadMem(access),
        Op::WriteMem(access) => Kind::WriteMem(access),
        Op::ReadInput(id, width) => Kind::ReadInput(id, width),
        Op::DeviceRead(id, width) => Kind::DeviceRead(id, width),
        Op::DeviceWrite(id, width) => Kind::DeviceWrite(id, width),
        Op::Trap(reason) => Kind::Trap(reason),
        Op::Barrier(reason) => Kind::Barrier(reason),
        Op::Fp(_) => return Instruction::Fp,
        Op::Havoc(_) => return Instruction::Havoc,
        Op::Const(_)
        | Op::Unary(_)
        | Op::Binary(_)
        | Op::Adc
        | Op::Sbb
        | Op::Select
        | Op::Extract { .. }
        | Op::Concat
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_)
        | Op::LaneMap { .. }
        | Op::ByteSelect => return Instruction::Pure,
    };
    Instruction::Host(kind)
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct WordId(usize);

#[derive(Clone, Copy, Default)]
struct Ordinal {
    // No circuit word is needed when the dynamic ordinal is statically known.
    word: Option<WordId>,
    min: usize,
    max: usize,
}

#[derive(Clone)]
struct State {
    ordinal: Ordinal,
    registers: Vec<WordId>,
}

struct Incoming<'f> {
    guard: Lit,
    state: State,
    edge: &'f Edge,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Response {
    Read(Width),
    Register(RegId, Width),
}

#[derive(Eq, Hash, PartialEq)]
struct Tag<'f> {
    kind: ObservationKind,
    returns: &'f [Width],
}

struct Site {
    guard: Lit,
    ordinal: Ordinal,
    kind: ObservationKind,
    tag: usize,
    args: Vec<WordId>,
    registers: Vec<WordId>,
}

struct Encoding<'f> {
    aig: Aig,
    words: Vec<Word>,
    immediates: HashMap<&'f Bits, WordId>,
    responses: BTreeMap<(usize, Response), WordId>,
    tags: HashMap<Tag<'f>, usize>,
    ordinal_bits: usize,
}

impl<'f> Encoding<'f> {
    fn new(ordinal_bits: usize) -> Self {
        Self {
            aig: Aig::default(),
            words: Vec::new(),
            immediates: HashMap::new(),
            responses: BTreeMap::new(),
            tags: HashMap::new(),
            ordinal_bits,
        }
    }

    fn word(&mut self, bits: Word) -> WordId {
        let id = WordId(self.words.len());
        self.words.push(bits);
        id
    }

    fn fresh(&mut self, width: Width) -> WordId {
        let bits = self.aig.fresh(width);
        self.word(bits)
    }

    fn operand(&mut self, values: &HashMap<ValueId, WordId>, arg: &'f Operand) -> WordId {
        match arg {
            Operand::Value(id) => values[id],
            Operand::Imm(bits) => *self.immediates.entry(bits).or_insert_with(|| {
                let id = WordId(self.words.len());
                self.words.push(Aig::constant(bits));
                id
            }),
        }
    }

    fn address(&mut self, id: WordId) -> WordId {
        let bits = &self.words[id.0];
        if bits.len() == 64 {
            return id;
        }
        let mut address = Vec::with_capacity(64);
        address.extend_from_slice(bits);
        address.resize(64, Lit::FALSE);
        self.word(address)
    }

    fn mux_word(&mut self, guard: Lit, yes: WordId, no: WordId) -> WordId {
        if yes == no || guard == Lit::TRUE {
            return yes;
        }
        if guard == Lit::FALSE {
            return no;
        }
        let yes_bits = &self.words[yes.0];
        let no_bits = &self.words[no.0];
        if yes_bits == no_bits {
            return yes;
        }
        let bits = yes_bits
            .iter()
            .zip(no_bits)
            .map(|(&y, &n)| self.aig.mux(guard, y, n))
            .collect();
        self.word(bits)
    }

    fn ordinal_bit(words: &[Word], ordinal: Ordinal, bit: usize) -> Lit {
        ordinal.word.map_or_else(
            || Lit::constant(ordinal.min >> bit & 1 != 0),
            |id| words[id.0][bit],
        )
    }

    fn mux_ordinal(&mut self, guard: Lit, yes: Ordinal, no: Ordinal) -> Ordinal {
        if guard == Lit::TRUE {
            return yes;
        }
        if guard == Lit::FALSE {
            return no;
        }
        let min = yes.min.min(no.min);
        let max = yes.max.max(no.max);
        let word = if min == max {
            None
        } else if yes.word.is_some() && yes.word == no.word {
            yes.word
        } else {
            let bits = (0..self.ordinal_bits)
                .map(|i| {
                    let y = Self::ordinal_bit(&self.words, yes, i);
                    let n = Self::ordinal_bit(&self.words, no, i);
                    self.aig.mux(guard, y, n)
                })
                .collect();
            Some(self.word(bits))
        };
        Ordinal { word, min, max }
    }

    fn next(&mut self, ordinal: Ordinal) -> Ordinal {
        let word = ordinal.word.map(|id| {
            let mut carry = Lit::TRUE;
            let bits = self.words[id.0]
                .iter()
                .enumerate()
                .map(|(i, &bit)| {
                    let result = self.aig.xor(bit, carry);
                    if i + 1 < self.ordinal_bits {
                        carry = self.aig.and(bit, carry);
                    }
                    result
                })
                .collect();
            self.word(bits)
        });
        Ordinal {
            word,
            min: ordinal.min + 1,
            max: ordinal.max + 1,
        }
    }

    fn response(&mut self, ordinal: Ordinal, response: Response) -> WordId {
        if ordinal.min == ordinal.max {
            let width = match response {
                Response::Read(width) | Response::Register(_, width) => width,
            };
            return match self.responses.entry((ordinal.min, response)) {
                Entry::Occupied(entry) => *entry.get(),
                Entry::Vacant(entry) => {
                    let id = WordId(self.words.len());
                    self.words.push(self.aig.fresh(width));
                    *entry.insert(id)
                }
            };
        }
        // Split at the highest differing bit, not the midpoint. This selects from
        // the bounded table using the actual ordinal bits and no extra comparisons.
        let bit = bit_length(ordinal.min ^ ordinal.max) - 1;
        let split = ordinal.max & (usize::MAX << bit);
        let no = self.response(
            Ordinal {
                max: split - 1,
                ..ordinal
            },
            response,
        );
        let yes = self.response(
            Ordinal {
                min: split,
                ..ordinal
            },
            response,
        );
        self.mux_word(Self::ordinal_bit(&self.words, ordinal, bit), yes, no)
    }

    fn clobber(&mut self, state: &mut State, registers: &[(RegId, Width)]) -> Vec<WordId> {
        let replacements = registers
            .iter()
            .map(|&(id, width)| self.response(state.ordinal, Response::Register(id, width)))
            .collect();
        std::mem::replace(&mut state.registers, replacements)
    }

    fn observe(
        &mut self,
        site: &mut Vec<Site>,
        guard: Lit,
        ordinal: Ordinal,
        tag: Tag<'f>,
        args: Vec<WordId>,
        registers: Vec<WordId>,
    ) {
        let kind = tag.kind;
        let next = self.tags.len() + 1; // Zero represents an absent observation.
        let tag = *self.tags.entry(tag).or_insert(next);
        site.push(Site {
            guard,
            ordinal,
            kind,
            tag,
            args,
            registers,
        });
    }

    fn lower(
        &mut self,
        function: &'f Function,
        plan: Plan,
        registers: &[(RegId, Width)],
        inputs: &[WordId],
        initial: &[WordId],
        contract: MemoryContract,
    ) -> Result<Vec<Site>, String> {
        let mut values: HashMap<_, _> = function
            .params
            .iter()
            .zip(inputs)
            .map(|(p, &id)| (p.id, id))
            .collect();
        let mut incoming: Vec<Vec<Incoming<'f>>> =
            (0..plan.order.len()).map(|_| Vec::new()).collect();
        let mut trace = Vec::new();
        let reg_index = |id| {
            registers
                .binary_search_by_key(&id, |(reg, _)| *reg)
                .expect("planned register")
        };
        for index in plan.order {
            let block = &function.blocks[index];
            let (active, mut state) = if index == 0 {
                (
                    Lit::TRUE,
                    State {
                        ordinal: Ordinal::default(),
                        registers: initial.to_vec(),
                    },
                )
            } else {
                let mut pred = std::mem::take(&mut incoming[index]);
                let Some(default) = pred.pop() else { continue };
                let mut active = default.guard;
                let mut state = default.state;
                // Incoming edges are mutually exclusive. If none fires, these values
                // are unobservable. Use the last edge as the don't-care default.
                for (i, param) in block.params.iter().enumerate() {
                    let mut merged = self.operand(&values, &default.edge.args[i]);
                    for p in &pred {
                        let arg = self.operand(&values, &p.edge.args[i]);
                        merged = self.mux_word(p.guard, arg, merged);
                    }
                    values.insert(param.id, merged);
                }
                for p in pred {
                    active = self.aig.or(active, p.guard);
                    state.ordinal = self.mux_ordinal(p.guard, p.state.ordinal, state.ordinal);
                    for (dst, src) in state.registers.iter_mut().zip(p.state.registers) {
                        *dst = self.mux_word(p.guard, src, *dst);
                    }
                }
                (active, state)
            };
            for inst in &block.insts {
                let mut arg = |operand| self.operand(&values, operand);
                match classify(&inst.op) {
                    Instruction::Fp | Instruction::Havoc => unreachable!("floating point and havoc rejected during planning"),
                    Instruction::ReadReg(id, _) => {
                        values.insert(inst.results[0].id, state.registers[reg_index(id)]);
                    }
                    Instruction::WriteReg(id, _) => {
                        state.registers[reg_index(id)] = arg(&inst.args[0])
                    }
                    Instruction::Pure => {
                        let ids: &[WordId] = match inst.args.as_slice() {
                            [] => &[],
                            [a] => &[arg(a)],
                            [a, b] => &[arg(a), arg(b)],
                            [a, b, c] => &[arg(a), arg(b), arg(c)],
                            _ => unreachable!("verified bitvector operation arity"),
                        };
                        let mut args: [&[Lit]; 3] = [&[]; 3];
                        for (dst, id) in args.iter_mut().zip(ids) {
                            *dst = &self.words[id.0];
                        }
                        let results = blast(&mut self.aig, &inst.op, &args[..ids.len()])?;
                        for (binding, bits) in inst.results.iter().zip(results) {
                            values.insert(binding.id, self.word(bits));
                        }
                    }
                    Instruction::Host(kind) => {
                        let mut args: Vec<_> = inst.args.iter().map(arg).collect();
                        if matches!(
                            kind,
                            ObservationKind::ReadMem(_) | ObservationKind::WriteMem(_)
                        ) {
                            args[0] = self.address(args[0]);
                        }
                        let effect = contract.register_effect(&inst.op);
                        let snapshot = match effect {
                            RegisterEffect::Preserve => Vec::new(),
                            RegisterEffect::Observe => state.registers.clone(),
                            RegisterEffect::Clobber => self.clobber(&mut state, registers),
                        };
                        self.observe(
                            &mut trace,
                            active,
                            state.ordinal,
                            Tag { kind, returns: &[] },
                            args,
                            snapshot,
                        );
                        if let [result] = inst.results.as_slice() {
                            let response =
                                self.response(state.ordinal, Response::Read(result.width));
                            values.insert(result.id, response);
                        }
                        state.ordinal = self.next(state.ordinal);
                    }
                }
            }
            let mut send = |edge: &'f Edge, guard, state| {
                if guard != Lit::FALSE {
                    incoming[edge.block.0 as usize].push(Incoming { guard, state, edge });
                }
            };
            let mut arg = |operand| self.operand(&values, operand);
            use ObservationKind as Kind;
            let (kind, args, returns) = match &block.term {
                Term::Jump(edge) => {
                    send(edge, active, state);
                    continue;
                }
                Term::BranchIf { cond, yes, no } => {
                    let condition = arg(cond);
                    let condition = self.words[condition.0][0];
                    let take_yes = self.aig.and(active, condition);
                    let take_no = self.aig.and(active, !condition);
                    if take_yes == Lit::FALSE {
                        send(no, take_no, state);
                    } else if take_no == Lit::FALSE {
                        send(yes, take_yes, state);
                    } else {
                        send(yes, take_yes, state.clone());
                        send(no, take_no, state);
                    }
                    continue;
                }
                Term::Call {
                    context,
                    target,
                    continuation,
                } => {
                    let context = arg(context);
                    let target = arg(target);
                    let args = vec![context, self.address(target)];
                    let snapshot = self.clobber(&mut state, registers);
                    self.observe(
                        &mut trace,
                        active,
                        state.ordinal,
                        Tag {
                            kind: Kind::Call,
                            returns: &[],
                        },
                        args,
                        snapshot,
                    );
                    state.ordinal = self.next(state.ordinal);
                    send(continuation, active, state);
                    continue;
                }
                Term::IndirectJump { context, target } => {
                    let context = arg(context);
                    let target = arg(target);
                    (
                        Kind::IndirectJump,
                        vec![context, self.address(target)],
                        &[][..],
                    )
                }
                Term::Return(args) => (
                    Kind::Return,
                    args.iter().map(arg).collect(),
                    function.returns.as_slice(),
                ),
                Term::TrapExit(reason) => (Kind::TrapExit(*reason), Vec::new(), &[][..]),
            };
            self.observe(
                &mut trace,
                active,
                state.ordinal,
                Tag { kind, returns },
                args,
                state.registers,
            );
        }
        Ok(trace)
    }

    fn difference(&mut self, traces: [&[Site]; 2], registers: &[(RegId, Width)]) -> Lit {
        let probe: Word = (0..self.ordinal_bits).map(|_| self.aig.input()).collect();
        let mut arg_widths = Vec::new();
        for site in traces.into_iter().flatten() {
            if site.args.len() > arg_widths.len() {
                arg_widths.resize(site.args.len(), 0);
            }
            for (&id, width) in site.args.iter().zip(&mut arg_widths) {
                *width = (*width).max(self.words[id.0].len());
            }
        }
        let mut columns = bit_length(self.tags.len());
        let offsets: Vec<_> = arg_widths
            .into_iter()
            .chain(registers.iter().map(|(_, width)| usize::from(width.bits())))
            .map(|width| {
                let offset = columns;
                columns += width;
                offset
            })
            .collect();
        let (arg_offsets, register_offsets) = offsets.split_at(offsets.len() - registers.len());
        let [left, right] = traces.map(|trace| {
            let mut observed = vec![Lit::FALSE; columns];
            for site in trace {
                let mut selected = site.guard;
                for (i, &bit) in probe.iter().enumerate() {
                    let ordinal_bit = Self::ordinal_bit(&self.words, site.ordinal, i);
                    let different = self.aig.xor(ordinal_bit, bit);
                    selected = self.aig.and(selected, !different);
                }
                // At a given ordinal no two sites on one side can fire. Thus gated
                // bits can be ORed, padding absent fields with zero. Tags distinguish
                // absence, event types/metadata, and typed return signatures.
                let mut tag = site.tag;
                while tag != 0 {
                    let dst = &mut observed[tag.trailing_zeros() as usize];
                    *dst = self.aig.or(*dst, selected);
                    tag &= tag - 1;
                }
                for (&id, &offset) in site
                    .args
                    .iter()
                    .zip(arg_offsets)
                    .chain(site.registers.iter().zip(register_offsets))
                {
                    for (dst, &src) in observed[offset..].iter_mut().zip(&self.words[id.0]) {
                        let bit = self.aig.and(selected, src);
                        *dst = self.aig.or(*dst, bit);
                    }
                }
            }
            observed
        });
        left.into_iter().zip(right).fold(Lit::FALSE, |any, (l, r)| {
            let diff = self.aig.xor(l, r);
            self.aig.or(any, diff)
        })
    }

    fn witness(
        &self,
        model: &Model,
        traces: [&[Site]; 2],
        registers: &[(RegId, Width)],
        inputs: &[WordId],
        initial: &[WordId],
    ) -> Result<Counterexample, String> {
        let read = |id: WordId| model.bits(&self.words[id.0]);
        let bank = |ids: &[WordId]| {
            registers
                .iter()
                .zip(ids)
                .map(|(&(reg, _), &id)| (reg, read(id)))
                .collect()
        };
        let observe = |site: &Site| Observation {
            kind: site.kind,
            args: site.args.iter().copied().map(read).collect(),
            registers: bank(&site.registers),
        };
        // Topological order is execution order after inactive sites are removed.
        // Find the *first* difference so the preceding host responses describe a
        // common prefix, even when SAT chose a later mismatch as its probe.
        let [left, right] = traces.map(|trace| trace.iter().filter(|site| model.get(site.guard)));
        for (ordinal, (left, right)) in left.zip(right).enumerate() {
            let equal_word = |(&l, &r): (&WordId, &WordId)| {
                l == r
                    || self.words[l.0]
                        .iter()
                        .zip(&self.words[r.0])
                        .all(|(&l, &r)| model.get(l) == model.get(r))
            };
            if left.tag == right.tag
                && left.args.iter().zip(&right.args).all(equal_word)
                && left.registers.iter().zip(&right.registers).all(equal_word)
            {
                continue;
            }
            let mut host_reads = BTreeMap::new();
            let mut host_registers = BTreeMap::new();
            for (&(event, response), &id) in &self.responses {
                match response {
                    Response::Read(width) => {
                        host_reads.insert((event, width), read(id));
                    }
                    Response::Register(reg, _) => {
                        host_registers.insert((event, reg), read(id));
                    }
                }
            }
            return Ok(Counterexample {
                inputs: inputs.iter().copied().map(read).collect(),
                initial_registers: bank(initial),
                host_reads,
                host_registers,
                ordinal,
                left: observe(left),
                right: observe(right),
            });
        }
        // Both traces finish with a distinct terminal kind, so an unmatched suffix
        // must already have differed at the shorter trace's terminal ordinal.
        Err("SAT model has no differing observations".into())
    }
}
