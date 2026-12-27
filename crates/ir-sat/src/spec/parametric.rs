//! A diagnostic for a GBA verification domain with fixed entry SP and LR.
//! This checks whether the guest's behavior is parametric in both:
//!
//! - entry SP plus a constant (the same on every path) only addresses the receipt's
//!   private window `[SP - below_sp, SP)`, naturally aligned, or flows back into SP;
//!   SP never reaches a branch, a non-stack address, an output or a preserved register;
//! - every other access uses a constant address outside the proof's fixed window, or an
//!   input-dependent one that an exact query over the proof's domain shows never touches
//!   that window, so no input aliases it at the proof's SP; at another SP the receipt's
//!   ABI-private window is non-aliased by definition;
//! - the entry link reaches only stack slots, registers that are neither outputs nor
//!   preserved, the exit transfer in a return form (`bx` interworking, or a same-mode
//!   `pop {pc}`/`mov pc` mask), the mode bit `bx` sets, and the lifter's continuation
//!   guards for calls inside the callee, which are false for every return address
//!   outside its body.
//!
//! Values independent of both carry constants, so the lifter's guards on fixed links
//! of calls inside the closure are pruned as the fixed-state proof saw them. The
//! result never widens the checked domain or authorizes a substitution.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Range;

use crate::spec::{BinaryExit, Contract, ExactLimits, Output, Reach, WordInit, reachable_access};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{LR, SP};
use ir_core::ast::{
    Access, Binary, Bits, BlockId, Edge, Endian, Function, Inst, Op, Operand, RegId, Term, ValueId,
    Width,
};
use ir_core::provenance::Address;
use ir_eval::pure::eval_pure;

/// Analyze the original guest, not a projected body or a receipt model. Even a
/// successful result is diagnostic only: the fixed SP and link still apply.
pub fn check_frame(
    program: &crate::receipt::Program,
    contract: &Contract,
    limits: ExactLimits,
) -> Result<String, String> {
    use crate::receipt::{MachineKind, Origin};
    if program.machine() != MachineKind::GbaAapcs || contract.calls.is_some() {
        return Err("frame analysis requires a GBA original without call substitutions".into());
    }
    let entry = program.entry();
    let mut end = entry.pc;
    if let Origin::Machine(machine) = program.origin() {
        for e in &machine.extents {
            if e.start.pc < entry.pc {
                return Err("extent precedes entry".into());
            }
            end = end.max(
                e.start
                    .pc
                    .checked_add(e.bytes.get())
                    .ok_or("callee extent overflow")?,
            );
        }
    }
    let below = match contract.registers.get(&SP).and_then(WordInit::fixed_bits) {
        Some(x) => contract
            .regions
            .iter()
            .find(|r| {
                r.absolute_base()
                    .ok()
                    .and_then(|b| b.checked_add(r.bytes.len() as u64))
                    == Some(x.low_u64())
            })
            .map_or(0, |r| r.bytes.len() as u64),
        None => 0,
    };
    check(
        program.original().function(),
        contract,
        entry,
        end - entry.pc,
        below,
        limits,
    )
}

/// Block visits before the check gives up (the lattice is finite; this bounds work).
const MAX_VISITS: usize = 1 << 20;
const THUMB_MASK: u64 = 0xffff_fffe;
const ARM_MASK: u64 = 0xffff_fffc;

#[derive(Clone, Debug, Eq, PartialEq)]
enum Abs {
    /// Independent of the entry SP and link; the constant when known.
    Clean(Option<Bits>),
    /// Entry SP plus this byte offset.
    Stack(i64),
    /// Exactly the entry link.
    Link,
    /// Bit 0 of the entry link (the mode a `bx` return selects).
    LinkBit,
    /// Depends on the entry link, never on SP.
    Tainted,
    /// Depends on SP other than as an offset, or mixes kinds across paths.
    Mixed,
}

const CLEAN: Abs = Abs::Clean(None);

impl Abs {
    fn join(&self, other: &Self) -> Self {
        match (self, other) {
            (a, b) if a == b => a.clone(),
            (Self::Clean(_), Self::Clean(_)) => CLEAN,
            (
                Self::Clean(_) | Self::Link | Self::LinkBit | Self::Tainted,
                Self::Clean(_) | Self::Link | Self::LinkBit | Self::Tainted,
            ) => Self::Tainted,
            _ => Self::Mixed,
        }
    }

    fn is_clean(&self) -> bool {
        matches!(self, Self::Clean(_))
    }

    fn constant(&self) -> Option<&Bits> {
        match self {
            Self::Clean(value) => value.as_ref(),
            Self::Stack(_) | Self::Link | Self::LinkBit | Self::Tainted | Self::Mixed => None,
        }
    }

    fn equals(&self, value: u64) -> bool {
        self.constant().is_some_and(|bits| bits.low_u64() == value)
    }
}

/// Known constants and contents that may depend on the entry SP or link, as
/// non-overlapping `(offset, bytes, value)` slots keyed by entry-SP offset.
/// Absent bytes are independent of SP and LR but have unknown contents.
type Slots = BTreeMap<i64, (i64, Abs)>;

#[derive(Clone, Eq, PartialEq)]
struct State {
    registers: BTreeMap<RegId, Abs>,
    slots: Slots,
    params: Vec<Abs>,
}

impl State {
    fn register(&self, register: RegId) -> Abs {
        self.registers.get(&register).cloned().unwrap_or(CLEAN)
    }

    fn join(&self, other: &Self) -> Self {
        let mut registers = BTreeMap::new();
        for register in self.registers.keys().chain(other.registers.keys()) {
            registers.insert(
                *register,
                self.register(*register).join(&other.register(*register)),
            );
        }
        let mut slots = Slots::new();
        for (offset, (bytes, value)) in self.slots.iter().chain(&other.slots) {
            let joined = match (self.slots.get(offset), other.slots.get(offset)) {
                (Some((a, x)), Some((b, y))) if a == b => x.join(y),
                (Some((_, x)), Some((_, y))) if x.is_clean() && y.is_clean() => CLEAN,
                (Some(_), Some(_)) => Abs::Mixed,
                (Some(_), None) | (None, Some(_)) | (None, None) => value.join(&CLEAN),
            };
            store(&mut slots, *offset, *bytes, joined);
        }
        let params = self
            .params
            .iter()
            .zip(&other.params)
            .map(|(a, b)| a.join(b))
            .collect();
        Self {
            registers,
            slots,
            params,
        }
    }
}

/// Stores `value` at `[offset, offset + bytes)`, keeping slots disjoint: a partly
/// overwritten dependent slot merges with the new bytes into one mixed slot.
fn store(slots: &mut Slots, offset: i64, bytes: i64, value: Abs) {
    let (mut start, mut end, mut value) = (offset, offset + bytes, value);
    let overlapping: Vec<i64> = slots
        .range(..end)
        .filter(|(at, (len, _))| *at + *len > start)
        .map(|(at, _)| *at)
        .collect();
    for at in overlapping {
        let (len, old) = slots.remove(&at).expect("overlapping slot");
        if !old.is_clean() && (at < offset || at + len > offset + bytes) {
            (start, end, value) = (start.min(at), end.max(at + len), Abs::Mixed);
        }
    }
    if value != CLEAN {
        slots.insert(start, (end - start, value));
    }
}

fn load(slots: &Slots, offset: i64, bytes: i64) -> Abs {
    match slots.get(&offset) {
        Some((len, value)) if *len == bytes => value.clone(),
        Some(_) | None
            if slots
                .range(..offset + bytes)
                .any(|(at, (len, value))| at + len > offset && !value.is_clean()) =>
        {
            Abs::Mixed
        }
        Some(_) | None => CLEAN,
    }
}

struct Checker<'a> {
    f: &'a Function,
    defs: HashMap<ValueId, &'a Inst>,
    values: HashMap<ValueId, Abs>,
    /// The proof's fixed entry SP and private window size.
    sp: u64,
    window: i64,
    /// Bit 0 of the proof's fixed link (its return mode).
    mode: u64,
    body: Range<u64>,
    observed: Vec<RegId>,
    /// Accesses (block, instruction index) at input-dependent addresses.
    dependent: BTreeSet<(BlockId, usize)>,
}

/// Checks that `f`, proved under `contract` (fixed entry SP and link), is parametric
/// in both, for a callee at `entry` with `body_len` bytes and a `below_sp`-byte
/// private window; `limits` bound the exact query on input-dependent accesses.
/// Returns the receipt's description of the fixed entry state.
fn check(
    f: &Function,
    contract: &Contract,
    entry: Address,
    body_len: u64,
    below_sp: u64,
    limits: ExactLimits,
) -> Result<String, String> {
    let fixed = |register: RegId| {
        let bits = contract
            .registers
            .get(&register)
            .and_then(WordInit::fixed_bits)
            .ok_or_else(|| format!("the proof does not fix r{}", register.0))?;
        if bits.width() != Width::B32 {
            return Err(format!("the proof must fix r{} at 32 bits", register.0));
        }
        Ok(bits.low_u64())
    };
    let (sp, link) = (fixed(SP)?, fixed(LR)?);
    if link & 1 != u64::from(entry.context.0) {
        return Err(format!(
            "the proof's link {link:#010x} does not return to the callee's mode"
        ));
    }
    // The checks below assume an ABI-aligned SP (a misaligned one makes the bus round
    // accesses the receipt's callers never see) and a return address outside the body
    // (its continuation guards are pruned as false), reached by the proof's exit.
    if !sp.is_multiple_of(u64::from(AAPCS.stack_alignment)) {
        return Err(format!(
            "the proof's SP {sp:#010x} is not {}-byte aligned as the ABI requires",
            AAPCS.stack_alignment
        ));
    }
    let target = link & !1;
    let end = entry
        .pc
        .checked_add(body_len)
        .ok_or("callee extent overflow")?;
    if (entry.pc..end).contains(&target) {
        return Err(format!(
            "the proof's link {link:#010x} returns inside the callee body"
        ));
    }
    if !matches!(contract.binary_exit, BinaryExit::Indirect(exit) if exit.pc == target && exit.context == entry.context)
    {
        return Err(format!(
            "the proof's binary exit must be its link's return address {target:#010x}"
        ));
    }
    let start = sp.checked_sub(below_sp).ok_or("private window underflow")?;
    let window = i64::try_from(below_sp).map_err(|_| "private window too large".to_owned())?;
    let mut defs = HashMap::new();
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        for binding in &inst.results {
            defs.insert(binding.id, inst);
        }
    }
    let mut observed: Vec<RegId> = contract.preserved.clone();
    observed.extend(
        contract
            .outputs
            .iter()
            .filter_map(|(binary, _)| match binary {
                Output::Register(register) => Some(*register),
                Output::Return(_) | Output::Memory(_) => None,
            }),
    );
    let mut checker = Checker {
        f,
        defs,
        values: HashMap::new(),
        sp,
        window,
        mode: link & 1,
        body: entry.pc..end,
        observed,
        dependent: BTreeSet::new(),
    };
    checker.run(contract)?;
    let dependent = if checker.dependent.is_empty() {
        String::new()
    } else {
        let window = start..sp;
        let sites: Vec<(BlockId, usize)> = checker.dependent.iter().copied().collect();
        // An export records a sat-smt certificate: this query needs no DRAT refutation.
        let limits = ExactLimits {
            drat: false,
            ..limits
        };
        match reachable_access(
            f,
            contract,
            limits,
            Some(&sites),
            std::slice::from_ref(&window),
        ) {
            Ok(Reach::Unreachable { .. }) => {}
            Ok(Reach::Reached(())) => {
                return Err(
                    "an input-dependent access may touch the private window at the proof's SP"
                        .into(),
                );
            }
            Err(reason) => {
                return Err(format!(
                    "input-dependent accesses not shown outside the private window: {reason}"
                ));
            }
        }
        format!(
            "; its {} input-dependent memory accesses are proved (exact, over the proof's domain) to stay outside that window at the proof's SP",
            sites.len()
        )
    };
    Ok(format!(
        "the proof fixed entry SP={sp:#010x} and LR={link:#010x}; the guest is checked parametric in both (SP only addresses \
         the {below_sp}-byte private window, the entry LR reaches only the return transfer, its mode bit and stack slots){dependent}, \
         subject to same-mode BL links from outside the callee body; fixed entry requirements retained"
    ))
}

impl Checker<'_> {
    fn run(&mut self, contract: &Contract) -> Result<(), String> {
        let mut registers = BTreeMap::new();
        for (register, init) in &contract.registers {
            if let Some(bits) = init.fixed_bits() {
                registers.insert(*register, Abs::Clean(Some(bits.clone())));
            }
        }
        registers.insert(SP, Abs::Stack(0));
        registers.insert(LR, Abs::Link);
        let params = vec![CLEAN; self.f.params.len()];
        let mut states: Vec<Option<State>> = vec![None; self.f.blocks.len()];
        states[0] = Some(State {
            registers,
            slots: Slots::new(),
            params,
        });
        // Sweep every reached block until neither an entry state nor an SSA value
        // changes: a block reads values of its dominators directly, so it must see their
        // final facts even when its own entry state is unchanged. The last sweep checks
        // every block against the fixed point.
        let mut visits = 0;
        loop {
            let before = self.values.clone();
            let mut grew = false;
            for n in 0..self.f.blocks.len() {
                let Some(state) = states[n].clone() else {
                    continue;
                };
                visits += 1;
                if visits > MAX_VISITS {
                    return Err("the parametricity check exceeded its work bound".into());
                }
                for (edge, next) in self.block(BlockId(n as u32), state)? {
                    let target = &mut states[edge.0 as usize];
                    let joined = target
                        .as_ref()
                        .map_or_else(|| next.clone(), |old| old.join(&next));
                    if target.as_ref() != Some(&joined) {
                        *target = Some(joined);
                        grew = true;
                    }
                }
            }
            if !grew && self.values == before {
                return Ok(());
            }
        }
    }

    fn operand(&self, operand: &Operand) -> Abs {
        match operand {
            Operand::Imm(bits) => Abs::Clean(Some(bits.clone())),
            Operand::Value(id) => self.values.get(id).cloned().unwrap_or(Abs::Mixed),
        }
    }

    /// Successor states of `block` entered with `state`.
    fn block(&mut self, block: BlockId, mut state: State) -> Result<Vec<(BlockId, State)>, String> {
        let f = self.f;
        let body = &f.blocks[block.0 as usize];
        for (binding, value) in body.params.iter().zip(&state.params) {
            self.values.insert(binding.id, value.clone());
        }
        for (index, inst) in body.insts.iter().enumerate() {
            self.inst(block, index, inst, &mut state)?;
        }
        let edge = |checker: &Self, edge: &Edge, state: &State| {
            let params = edge.args.iter().map(|arg| checker.operand(arg)).collect();
            (
                edge.block,
                State {
                    params,
                    ..state.clone()
                },
            )
        };
        match &body.term {
            Term::Jump(next) => Ok(vec![edge(self, next, &state)]),
            Term::BranchIf { cond, yes, no } => match self.operand(cond) {
                Abs::Clean(Some(bits)) => Ok(vec![edge(
                    self,
                    if bits.low_u64() != 0 { yes } else { no },
                    &state,
                )]),
                Abs::Clean(None) => Ok(vec![edge(self, yes, &state), edge(self, no, &state)]),
                Abs::Tainted if self.continuation_guard(cond) => Ok(vec![edge(self, no, &state)]),
                Abs::Stack(_) | Abs::Link | Abs::LinkBit | Abs::Tainted | Abs::Mixed => {
                    Err(format!(
                        "bb{} branches on a value derived from the entry SP or LR",
                        block.0
                    ))
                }
            },
            Term::IndirectJump { context, target } => {
                if !self.returns(context, target) {
                    return Err(format!(
                        "bb{} exits without returning through the entry LR",
                        block.0
                    ));
                }
                self.exit(block, &state)?;
                Ok(Vec::new())
            }
            Term::Return(values) => {
                if !values.iter().all(|value| self.operand(value).is_clean()) {
                    return Err(format!(
                        "bb{} returns a value derived from the entry SP or LR",
                        block.0
                    ));
                }
                self.exit(block, &state)?;
                Ok(Vec::new())
            }
            Term::Call { .. } => Err(format!(
                "bb{} makes a call; no local SP/link generalization",
                block.0
            )),
            Term::TrapExit(_) => Ok(Vec::new()),
        }
    }

    fn exit(&self, block: BlockId, state: &State) -> Result<(), String> {
        if !matches!(state.register(SP), Abs::Stack(_)) {
            return Err(format!(
                "bb{} exits with SP not an offset of the entry SP",
                block.0
            ));
        }
        for register in &self.observed {
            let value = state.register(*register);
            // SP and LR are the parametric entry values themselves: an observed LR must
            // still be the entry link (a clean value equals it only at the proof's link).
            let allowed = match value {
                Abs::Link => *register == LR,
                Abs::Clean(_) | Abs::LinkBit => *register != LR,
                Abs::Stack(_) => *register == SP,
                Abs::Tainted | Abs::Mixed => false,
            };
            if !allowed {
                return Err(format!(
                    "bb{} exits with observed r{} not parametric in the entry SP and LR",
                    block.0, register.0
                ));
            }
        }
        Ok(())
    }

    fn inst(
        &mut self,
        block: BlockId,
        index: usize,
        inst: &Inst,
        state: &mut State,
    ) -> Result<(), String> {
        let args: Vec<Abs> = inst.args.iter().map(|arg| self.operand(arg)).collect();
        let results: Vec<Abs> = match &inst.op {
            Op::ReadReg(register, _) => vec![state.register(*register)],
            Op::WriteReg(register, _) => {
                state.registers.insert(*register, args[0].clone());
                Vec::new()
            }
            Op::ReadMem(access) => {
                let bytes = i64::from(access.width.bits() / 8);
                vec![match &args[0] {
                    Abs::Stack(offset) => {
                        load(&state.slots, *offset, self.slot(block, *offset, *access)?)
                    }
                    Abs::Clean(address) => {
                        self.outside_window(block, index, address.as_ref(), bytes)?;
                        CLEAN
                    }
                    Abs::Link | Abs::LinkBit | Abs::Tainted | Abs::Mixed => {
                        return Err(format!(
                            "bb{} loads from an address derived from the entry SP or LR",
                            block.0
                        ));
                    }
                }]
            }
            Op::WriteMem(access) => {
                let bytes = i64::from(access.width.bits() / 8);
                match &args[0] {
                    Abs::Stack(offset) => store(
                        &mut state.slots,
                        *offset,
                        self.slot(block, *offset, *access)?,
                        args[1].clone(),
                    ),
                    Abs::Clean(address) if args[1].is_clean() => {
                        self.outside_window(block, index, address.as_ref(), bytes)?
                    }
                    Abs::Clean(_) | Abs::Link | Abs::LinkBit | Abs::Tainted | Abs::Mixed => {
                        return Err(format!(
                            "bb{} stores an SP- or LR-derived value or address outside the private window",
                            block.0
                        ));
                    }
                }
                Vec::new()
            }
            Op::Observe(_) => {
                return Err("parametric verification does not support replay observers".into());
            }
            Op::ReadInput(..) | Op::DeviceRead(..) | Op::Havoc(_) => {
                vec![CLEAN; inst.results.len()]
            }
            Op::DeviceWrite(..) | Op::Trap(_) | Op::Barrier(_) => {
                if !args.iter().all(Abs::is_clean) {
                    return Err(format!(
                        "bb{} passes an SP- or LR-derived value to an effect",
                        block.0
                    ));
                }
                vec![CLEAN; inst.results.len()]
            }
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
            | Op::ByteSelect
            | Op::Fp(_) => pure(inst, &args, self.window > 0),
        };
        for (binding, value) in inst.results.iter().zip(results) {
            self.values.insert(binding.id, value);
        }
        Ok(())
    }

    /// Validates one little-endian stack access. Exact-width reloads can reuse
    /// stored values because every tracked access has the same byte order.
    fn slot(&self, block: BlockId, offset: i64, access: Access) -> Result<i64, String> {
        let bits = access.width.bits();
        if !matches!(bits, 8 | 16 | 32) || access.endian != Endian::Little {
            return Err(format!(
                "bb{} uses an unsupported private stack access",
                block.0
            ));
        }
        let bytes = i64::from(bits / 8);
        if offset < -self.window || offset > -bytes {
            return Err(format!(
                "bb{} accesses SP{offset:+} outside the receipt's {}-byte private window",
                block.0, self.window
            ));
        }
        // The bus may round down an unaligned access. Caller SP is word aligned,
        // so neither the natural alignment nor the IR requirement can exceed it.
        if offset.rem_euclid(bytes) != 0
            || !4u16.is_multiple_of(access.align)
            || offset.rem_euclid(i64::from(access.align)) != 0
        {
            return Err(format!(
                "bb{} makes a {bytes}-byte stack access at SP{offset:+} that is not naturally aligned",
                block.0
            ));
        }
        Ok(bytes)
    }

    /// A constant non-stack address must lie outside the proof's fixed window: an alias
    /// would hold at the proof's SP only, where the proof would cover the aliasing
    /// behavior instead of the relocated one. An input-dependent one is recorded for the
    /// exact window query.
    fn outside_window(
        &mut self,
        block: BlockId,
        index: usize,
        address: Option<&Bits>,
        bytes: i64,
    ) -> Result<(), String> {
        if self.window == 0 {
            return Ok(());
        }
        let Some(address) = address else {
            self.dependent.insert((block, index));
            return Ok(());
        };
        let (start, end) = (self.sp - self.window as u64, self.sp);
        let at = address.low_u64();
        let stop = at.saturating_add(bytes as u64);
        if address.width() != Width::B32 || stop > 1 << 32 {
            return Err(format!(
                "bb{} constant access at {at:#x} exceeds the 32-bit address space",
                block.0
            ));
        }
        if at < end && stop > start {
            return Err(format!(
                "bb{} accesses constant address {at:#010x} inside the proof's fixed stack window",
                block.0
            ));
        }
        Ok(())
    }

    fn def(&self, operand: &Operand) -> Option<&Inst> {
        match operand {
            Operand::Value(id) => self.defs.get(id).copied(),
            Operand::Imm(_) => None,
        }
    }

    fn is_link(&self, operand: &Operand) -> bool {
        self.operand(operand) == Abs::Link
    }

    /// `extract[0, bv1] link`
    fn link_bit(&self, operand: &Operand) -> bool {
        self.def(operand).is_some_and(|inst| {
            matches!(
                inst.op,
                Op::Extract {
                    lo: 0,
                    width: Width::B1
                }
            ) && self.is_link(&inst.args[0])
        })
    }

    /// The return target `link & mask`: the Thumb mask, or `bx`'s mode-selected mask.
    fn return_target(&self, operand: &Operand, interworking: bool) -> bool {
        let Some(inst) = self.def(operand) else {
            return false;
        };
        let [a, b] = inst.args.as_slice() else {
            return false;
        };
        if inst.op != Op::Binary(Binary::And) {
            return false;
        }
        let mask = |m: &Operand| {
            if interworking {
                self.def(m).is_some_and(|select| {
                    select.op == Op::Select
                        && self.link_bit(&select.args[0])
                        && self.operand(&select.args[1]).equals(THUMB_MASK)
                        && self.operand(&select.args[2]).equals(ARM_MASK)
                })
            } else {
                self.operand(m).equals(THUMB_MASK)
            }
        };
        (self.is_link(a) && mask(b)) || (self.is_link(b) && mask(a))
    }

    /// The exit transfers to the entry link: `bx` interworking, or a same-mode Thumb mask.
    fn returns(&self, context: &Operand, target: &Operand) -> bool {
        let bx = self.link_mode(context) && self.return_target(target, true);
        let thumb =
            self.mode == 1 && self.operand(context).equals(1) && self.return_target(target, false);
        bx || thumb
    }

    /// The lifter's guard routing an indirect transfer to a continuation of a call
    /// inside the callee: a conjunction of true constants, mode tests `zext(bit 0 of
    /// link) == c`, and at least one `target == k` with `k` a return address inside the
    /// body after its first call. A link from outside the body never matches it.
    fn continuation_guard(&self, cond: &Operand) -> bool {
        let Some(and) = self.def(cond) else {
            return false;
        };
        if and.op != Op::Binary(Binary::And) {
            return false;
        }
        let mut matched = false;
        for conjunct in &and.args {
            if self.operand(conjunct).equals(1) {
                continue;
            }
            let Some(eq) = self
                .def(conjunct)
                .filter(|eq| eq.op == Op::Binary(Binary::Eq))
            else {
                return false;
            };
            let [a, b] = eq.args.as_slice() else {
                return false;
            };
            let constant = |k: &Operand| self.operand(k).constant().map(Bits::low_u64);
            let mode = |m: &Operand, k: &Operand| self.link_mode(m) && constant(k).is_some();
            if mode(a, b) || mode(b, a) {
                continue;
            }
            let inside = |target: &Operand, k: &Operand| {
                (self.return_target(target, false) || self.return_target(target, true))
                    && constant(k).is_some_and(|k| {
                        k >= self.body.start.saturating_add(4) && k < self.body.end
                    })
            };
            if !(inside(a, b) || inside(b, a)) {
                return false;
            }
            matched = true;
        }
        matched
    }

    /// `zext(extract[0, bv1] link)`: the mode a `bx` to the link selects.
    fn link_mode(&self, operand: &Operand) -> bool {
        self.def(operand)
            .is_some_and(|zext| matches!(zext.op, Op::ZExt(_)) && self.link_bit(&zext.args[0]))
    }
}

fn pure(inst: &Inst, args: &[Abs], private_stack: bool) -> Vec<Abs> {
    let n = inst.results.len();
    let width = inst.results.first().map_or(Width::B32, |r| r.width);
    let offset = |bits: &Bits| {
        let shift = 64 - width.bits().min(64);
        ((bits.low_u64() << shift) as i64) >> shift
    };
    let stack = |result: Option<i64>| vec![result.map_or(Abs::Mixed, Abs::Stack); n];
    match (&inst.op, args) {
        (_, args) if args.contains(&Abs::Mixed) => vec![Abs::Mixed; n],
        (
            Op::Binary(Binary::Add),
            [Abs::Stack(s), Abs::Clean(Some(k))] | [Abs::Clean(Some(k)), Abs::Stack(s)],
        ) => stack(s.checked_add(offset(k))),
        (Op::Binary(Binary::Sub), [Abs::Stack(s), Abs::Clean(Some(k))]) => {
            stack(s.checked_sub(offset(k)))
        }
        (Op::Binary(Binary::Sub), [Abs::Stack(a), Abs::Stack(b)]) => {
            vec![Abs::Clean(Some(Bits::from_u64(width, a.wrapping_sub(*b) as u64))); n]
        }
        // A projected call's private window requires word-aligned call SP.
        // Lossless ARM7 loads use these invariant low bits to select rotation.
        (
            Op::Binary(Binary::And),
            [Abs::Stack(s), Abs::Clean(Some(k))] | [Abs::Clean(Some(k)), Abs::Stack(s)],
        ) if private_stack && width == Width::B32 && k.low_u64() <= 3 => {
            vec![Abs::Clean(Some(Bits::from_u64(width, *s as u64 & k.low_u64()))); n]
        }
        (Op::Binary(Binary::Ror), [value, amount]) if amount.equals(0) => vec![value.clone(); n],
        (_, args) if args.iter().any(|a| matches!(a, Abs::Stack(_))) => vec![Abs::Mixed; n],
        (
            Op::Extract {
                lo: 0,
                width: Width::B1,
            },
            [Abs::Link],
        ) => vec![Abs::LinkBit],
        (_, args) if !args.iter().all(Abs::is_clean) => vec![Abs::Tainted; n],
        (op, args) => {
            let constants: Option<Vec<&Bits>> = args.iter().map(Abs::constant).collect();
            let mut out = Vec::with_capacity(n);
            match constants.map(|c| eval_pure(op, &c, &mut out)) {
                Some(Ok(())) if out.len() == n => {
                    out.into_iter().map(|bits| Abs::Clean(Some(bits))).collect()
                }
                Some(Ok(()) | Err(_)) | None => vec![CLEAN; n],
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::registers::gba::THUMB;
    use ir_core::text::parse;
    const ENTRY: Address = Address {
        context: THUMB,
        pc: 0x0800_1000,
    };

    fn contract() -> Contract {
        let mut contract = Contract {
            binary_exit: BinaryExit::Indirect(Address {
                context: THUMB,
                pc: 0x0800_ff00,
            }),
            ..Contract::default()
        };
        contract
            .registers
            .insert(SP, WordInit::Fixed(Bits::from_u64(Width::B32, 0x0300_7f00)));
        contract
            .registers
            .insert(LR, WordInit::Fixed(Bits::from_u64(Width::B32, 0x0800_ff01)));
        contract
            .registers
            .insert(RegId(4), WordInit::Full(Width::B32));
        contract.preserved = vec![SP, LR, RegId(4)];
        contract
            .outputs
            .push((Output::Register(RegId(0)), Output::Return(0)));
        contract
    }

    /// `push {lr}; r0 = r0 + 1; pop {r1}; bx r1`, with the epilogue in `tail`.
    fn guest(middle: &str, tail: &str) -> Result<Function, String> {
        parse(&format!(
            "fn @g() -> () {{ entry:
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = add %sp, 0xfffffffc:bv32
                %lr: bv32 = read_reg[14, bv32]
                write_mem[bv32, le, align=1] %slot, %lr
                write_reg[13, bv32] %slot
                %x: bv32 = read_reg[0, bv32]
                %y: bv32 = add %x, 1:bv32
                write_reg[0, bv32] %y
                {middle}
            tail:
                %sp2: bv32 = read_reg[13, bv32]
                %up: bv32 = add %sp2, 4:bv32
                %link: bv32 = read_mem[bv32, le, align=1] %sp2
                write_reg[13, bv32] %up
                write_reg[1, bv32] %link
                %bit: bv1 = extract[0, bv1] %link
                write_reg[20, bv1] %bit
                %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                %to: bv32 = and %link, %mask
                %mode: bv32 = zext[bv32] %bit
                {tail}
            }}"
        ))
    }

    fn verdict(f: &Function) -> Result<String, String> {
        check(f, &contract(), ENTRY, 0x40, 4, ExactLimits::default())
    }

    #[test]
    fn a_push_pop_bx_return_is_parametric() -> Result<(), String> {
        verdict(&guest("jump tail", "indirect_jump %mode, %to")?)?;
        Ok(())
    }

    #[test]
    fn constant_nested_return_link_prunes_the_wrong_continuation_after_reload() -> Result<(), String>
    {
        let f = guest(
            "%inner: bv32 = sub %slot, 4:bv32
             write_mem[bv32, le, align=1] %inner, 0x08001021:bv32
             %nested: bv32 = read_mem[bv32, le, align=1] %inner
             %target: bv32 = and %nested, 0xfffffffe:bv32
             %resume: bv1 = eq %target, 0x08001020:bv32
             br_if %resume, tail, wrong
             wrong:
                indirect_jump 1:bv32, %target",
            "indirect_jump %mode, %to",
        )?;
        check(&f, &contract(), ENTRY, 0x40, 8, ExactLimits::default())?;
        Ok(())
    }

    #[test]
    fn differing_or_overwritten_stack_constants_do_not_survive_as_constants() {
        let word = |n| Abs::Clean(Some(Bits::from_u64(Width::B32, n)));
        let state = |value| {
            let mut s = State {
                registers: BTreeMap::new(),
                slots: Slots::new(),
                params: vec![],
            };
            store(&mut s.slots, -4, 4, value);
            s
        };
        let fixed = state(word(0x0800_1021));
        assert_eq!(load(&fixed.join(&fixed).slots, -4, 4), word(0x0800_1021));
        for other in [state(word(0x0800_1023)), state(CLEAN)] {
            assert_eq!(load(&fixed.join(&other).slots, -4, 4), CLEAN);
        }
        let mut slots = fixed.slots;
        store(&mut slots, -3, 1, CLEAN);
        assert_eq!(load(&slots, -4, 4), CLEAN);

        let mut slots = state(Abs::Link).slots;
        store(&mut slots, -3, 1, CLEAN);
        assert_eq!(load(&slots, -4, 4), Abs::Mixed);
    }

    #[test]
    fn lossless_private_word_load_rotation_keeps_the_return_link_parametric() -> Result<(), String>
    {
        let f = guest(
            "jump tail",
            "%low: bv32 = and %sp2, 3:bv32\n %shift: bv32 = shl %low, 3:bv32\n \
             %restored: bv32 = ror %link, %shift\n write_reg[14, bv32] %restored\n indirect_jump %mode, %to",
        )?;
        verdict(&f)?;
        // Call SP is not necessarily eight-aligned inside the caller. A
        // word-aligned private projection cannot rely on its third low bit.
        let f = guest(
            "%wide: bv32 = and %sp, 7:bv32\n write_reg[0, bv32] %wide\n jump tail",
            "indirect_jump %mode, %to",
        )?;
        assert!(verdict(&f).is_err_and(|e| e.contains("observed r0")));
        Ok(())
    }

    #[test]
    fn sp_or_link_dependence_refuses_export() -> Result<(), String> {
        let cases = [
            // Branches on the fixed SP value.
            (
                guest(
                    "%at: bv1 = eq %sp, 0x03007f00:bv32\n br_if %at, tail, tail",
                    "indirect_jump %mode, %to",
                )?,
                "branches",
            ),
            // Returns to the proof's sentinel instead of the link.
            (
                guest("jump tail", "indirect_jump 1:bv32, 0x0800ff00:bv32")?,
                "without returning",
            ),
            // Computes the result from SP.
            (
                guest(
                    "write_reg[0, bv32] %sp\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "observed r0",
            ),
            // Reads above the entry SP (outside the private window).
            (
                guest(
                    "%above: bv32 = read_mem[bv32, le, align=1] %sp\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "outside",
            ),
            // Saves the link, leaves the proof's link value in a preserved LR, returns.
            (
                guest(
                    "write_reg[14, bv32] 0x0800ff01:bv32\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "observed r14",
            ),
            // Loads through the fixed stack address.
            (
                guest(
                    "%fixed: bv32 = read_mem[bv32, le, align=1] 0x03007efc:bv32\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "constant address",
            ),
            (
                guest(
                    "%wrap: bv32 = read_mem[bv32, le, align=1] 0xfffffffe:bv32\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "exceeds the 32-bit address space",
            ),
            // A halfword at SP-3 touches SP-4..SP-2 on a bus that rounds it down.
            (
                guest(
                    "%odd: bv32 = add %sp, 0xfffffffd:bv32\n %half: bv16 = trunc[bv16] %lr\n write_mem[bv16, le, align=1] %odd, %half\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "not naturally aligned",
            ),
            // These accesses cannot share the same exact-width little-endian slot semantics.
            (
                guest(
                    "%swapped: bv32 = read_mem[bv32, be, align=1] %slot\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "unsupported private stack access",
            ),
            (
                guest(
                    "%strict: bv32 = read_mem[bv32, le, align=8] %slot\n jump tail",
                    "indirect_jump %mode, %to",
                )?,
                "not naturally aligned",
            ),
        ];
        for (f, reason) in cases {
            let error = verdict(&f).expect_err(reason);
            assert!(error.contains(reason), "{error}");
        }
        Ok(())
    }

    /// Review regressions: the checks assume the proof entered like an ABI call, so a
    /// misaligned SP, a link back into the callee body, or an exit that is not the
    /// link's return address refuse.
    #[test]
    fn the_proofs_entry_must_be_an_abi_call() -> Result<(), String> {
        let f = guest("jump tail", "indirect_jump %mode, %to")?;
        let fixed = |value: u64| WordInit::Fixed(Bits::from_u64(Width::B32, value));
        for (reg, value) in [(SP, 0x0300_7f00), (LR, 0x0800_ff01)] {
            let mut wide = contract();
            wide.registers
                .insert(reg, WordInit::Fixed(Bits::from_u64(Width::B64, value)));
            let error = check(&f, &wide, ENTRY, 0x40, 4, ExactLimits::default())
                .expect_err("wrong ABI width");
            assert!(error.contains("32 bits"), "{error}");
        }
        let mut misaligned = contract();
        misaligned.registers.insert(SP, fixed(0x0300_7f04));
        let mut inside = contract();
        inside.registers.insert(LR, fixed(ENTRY.pc + 0x11));
        inside.binary_exit = BinaryExit::Indirect(Address {
            context: THUMB,
            pc: ENTRY.pc + 0x10,
        });
        let mut elsewhere = contract();
        elsewhere.binary_exit = BinaryExit::Indirect(Address {
            context: THUMB,
            pc: 0x0800_fe00,
        });
        for (c, reason) in [
            (misaligned, "8-byte aligned"),
            (inside, "inside the callee body"),
            (elsewhere, "link's return address"),
        ] {
            let error = check(&f, &c, ENTRY, 0x40, 4, ExactLimits::default()).expect_err(reason);
            assert!(error.contains(reason), "{error}");
        }
        Ok(())
    }

    /// An input-dependent access is accepted once an exact query over the proof's
    /// domain shows it never touches the private window at the proof's SP, and refused
    /// when some input aliases the window there, also partly inside a larger RAM region.
    #[test]
    fn input_dependent_accesses_must_avoid_the_window_at_the_proofs_sp() -> Result<(), String> {
        use crate::spec::{Byte, Region, RegionKind};
        let f = guest(
            "%via: bv32 = read_mem[bv32, le, align=1] %x\n jump tail",
            "indirect_jump %mode, %to",
        )?;
        let with_r0 = |lo: u64, hi: u64| {
            let mut c = contract();
            c.registers.insert(
                RegId(0),
                WordInit::range(
                    Bits::from_u64(Width::B32, lo),
                    Bits::from_u64(Width::B32, hi),
                )
                .expect("valid range"),
            );
            c.regions.push(
                Region::absolute(0x0300_7ec0, vec![Byte::ANY; 64], RegionKind::Ram)
                    .expect("valid region"),
            );
            c.regions.push(
                Region::absolute(0x0200_0000, vec![Byte::ANY; 64], RegionKind::ReadOnly)
                    .expect("valid region"),
            );
            check(&f, &c, ENTRY, 0x40, 4, ExactLimits::default())
        };
        let note = with_r0(0x0200_0000, 0x0200_003c)?;
        assert!(
            note.contains("its 1 input-dependent memory accesses are proved"),
            "{note}"
        );
        // Below the window in the same RAM region: [r0, r0 + 4) ends at or before SP-4.
        with_r0(0x0300_7ec0, 0x0300_7ef8)?;
        for hi in [0x0300_7ef9, 0x0300_7efc] {
            let error = with_r0(0x0300_7ec0, hi).expect_err("a word read reaches SP-4");
            assert!(error.contains("may touch the private window"), "{error}");
        }
        Ok(())
    }

    #[test]
    fn continuation_guards_inside_the_body_are_false_for_outside_links() -> Result<(), String> {
        // The lifter tests the mode as a constant (Thumb mask) or as `bx`'s mode bit.
        for same in ["eq 1:bv32, 1:bv32", "eq %mode, 1:bv32"] {
            let guarded = |k: u64| {
                guest(
                    "jump tail",
                    &format!(
                        "%hit: bv1 = eq %to, {k:#x}:bv32
                 %same: bv1 = {same}
                 %both: bv1 = and %same, %hit
                 br_if %both, inside, out
                inside:
                 write_reg[0, bv32] 7:bv32
                 indirect_jump %mode, %to
                out:
                 indirect_jump %mode, %to"
                    ),
                )
            };
            // A resume after a call inside the body: the guard is never taken.
            verdict(&guarded(0x0800_1010)?)?;
            // The half-open end can be a caller's return address too.
            assert!(
                verdict(&guarded(ENTRY.pc + 0x40)?)
                    .expect_err("end resume")
                    .contains("branches")
            );
            assert!(
                verdict(&guarded(0x0800_2000)?)
                    .expect_err("outside resume")
                    .contains("branches")
            );
        }
        Ok(())
    }
}
