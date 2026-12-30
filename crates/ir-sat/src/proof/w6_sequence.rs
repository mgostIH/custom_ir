//! Bounded SysV sequence checks on the linked, unspecialized L0 body. Each
//! invocation fixes the buffer placements, length, SP and `RETURN_PC` return
//! token, not input contents, other registers or undefined instruction results.
//! This is a live SMT check, not a receipt.
//! No path, including a fault or a clipped unrolling, can silently disappear.

use super::{
    AttemptBudget, BvVal, ContextArena, Error, ExprId, Judgment, Layout, LemmaStatement, Origin,
    Peaks, ProofNodeId, RawExprArena, RawOp, RawSort, ScopedFacts, Slice, Solver, State, Term,
    Terms, TypedParameter, Work, memory::Permission, native::stack_return,
};
use crate::{
    footprint::{Commit, Footprint},
    receipt::{MachineKind, Program},
    word,
};
use arch_common::{abi::SYSV, registers::x86};
use ir_core::{
    ast::{self, BlockId, Op, Operand, RegId, Width},
    provenance::Site,
};
use sat_smt::{SolveResult, UnsatCert};

// Deliberately not 16-byte aligned. The largest u8 count of dwords fits in
// each interval without touching another interval or the return slot.
pub const LEFT: u64 = 0x1004;
pub const RIGHT: u64 = 0x200c;
pub const SP: u64 = 0x218;
pub const RETURN_PC: u64 = 0x401000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reduction {
    Sum32,
    Xor32,
    Saturating8,
    /// Same specification, restricted to x[0]+x[2], x[1]+x[3] <= 255.
    /// The final sum need NOT fit. This is not a wrapping-sum specification.
    Saturating8PairsFit,
}

impl Reduction {
    fn width(self) -> u32 {
        match self {
            Self::Sum32 | Self::Xor32 => 32,
            Self::Saturating8 | Self::Saturating8PairsFit => 8,
        }
    }

    fn combine(self, s: &mut Terms, a: Term, b: Term) -> Term {
        match self {
            Self::Sum32 => s.bvadd(a, b),
            Self::Xor32 => s.bvxor(a, b),
            Self::Saturating8 | Self::Saturating8PairsFit => {
                let sum = s.bvadd(a, b);
                let carry = s.bvult(sum, a);
                let max = s.bv_u64(255, 8);
                s.ite(carry, max, sum)
            }
        }
    }

    /// A separate open, three-operand equation. Unsigned saturating addition
    /// itself IS associative. Here both sides use the same arithmetic mode.
    pub fn associativity(self, raw: &mut RawExprArena) -> Result<LemmaStatement, Error> {
        let sort = RawSort::bv(self.width() as u16)?;
        let parameters = ["a", "b", "c"].map(|name| TypedParameter {
            declaration: raw.declare(name, sort),
            sort,
        });
        let [a, b, c] = parameters.map(|p| p.declaration.expr());
        let mut combine = |x, y| match self {
            Self::Sum32 => raw.apply(RawOp::Add, &[x, y]),
            Self::Xor32 => raw.apply(RawOp::BvXor, &[x, y]),
            Self::Saturating8 | Self::Saturating8PairsFit => {
                let x = raw.apply(RawOp::Zext(1), &[x])?;
                let y = raw.apply(RawOp::Zext(1), &[y])?;
                let sum = raw.apply(RawOp::Add, &[x, y])?;
                let max = raw.bv(BvVal::from_u64(255, 9));
                let overflow = raw.apply(RawOp::Ult, &[max, sum])?;
                let clamped = raw.apply(RawOp::Ite, &[overflow, max, sum])?;
                raw.apply(RawOp::Extract { hi: 7, lo: 0 }, &[clamped])
            }
        };
        let ab = combine(a, b)?;
        let bc = combine(b, c)?;
        Ok(LemmaStatement {
            parameters: Box::new(parameters),
            premises: Box::new([]),
            lhs: combine(ab, c)?,
            rhs: combine(a, bc)?,
        })
    }
}

/// PCs name original instruction entries, never a later micro-block sharing
/// the same PC. A missing or bypassed observation fails coverage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComparePoints {
    pub difference_mask: u64,
    pub chosen_lane: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sequence {
    /// (LEFT, RIGHT, n) -> exact zero-extended-byte difference in EAX.
    /// With points, observe the first XMM block's mask and index in EAX.
    Compare {
        n: u8,
        points: Option<ComparePoints>,
    },
    /// (LEFT) -> EAX. Eight dwords or four bytes. At `pairs`, the low half
    /// of the input count in XMM0 holds x[i] op x[i + count/2].
    Reduce { op: Reduction, pairs: Option<u64> },
    /// (LEFT, RIGHT, n) -> EAX. Ordered dword loads and inclusive stores;
    /// the running accumulator is live in EAX at each store.
    Prefix { n: u8 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutputRegionId {
    pub base: u64,
    pub bytes: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Emit {
    pub index: usize,
    pub value: ExprId,
    pub destination: OutputRegionId,
    /// Identifies the raw emission goal bound in this invocation's checked
    /// miter, not a standalone derivation reusable across arenas.
    pub derivation: ProofNodeId,
}

/// `value` denotes the actual post-store word, not the running accumulator.
/// The raw equality at `derivation` binds it to the prefix of entry inputs.
#[derive(Debug)]
pub struct ScanCheckResult {
    raw: RawExprArena,
    emissions: Vec<Emit>,
    equalities: Vec<Judgment>,
}

impl ScanCheckResult {
    pub fn emissions(&self) -> &[Emit] {
        &self.emissions
    }
    pub fn expressions(&self) -> &RawExprArena {
        &self.raw
    }
    pub fn derivation(&self, id: ProofNodeId) -> Option<Judgment> {
        let node = self.emissions.iter().find(|e| e.derivation == id)?;
        Some(self.equalities[node.index])
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Violation {
    Access,
    OutputBounds,
    Mask,
    FirstDifference,
    Partition,
    Range,
    Consume,
    Accumulator,
    Destination,
    Emission(usize),
    Preservation(usize),
    ReturnValue,
    ReturnControl,
    Coverage,
    Trap,
}

/// An entry model, not yet an interpreter replay. Bytes are in address order.
#[derive(Debug)]
pub struct Counterexample {
    pub left: Vec<u8>,
    pub right: Vec<u8>,
    pub violations: Vec<Violation>,
}

#[derive(Debug)]
pub struct CheckedSequence {
    obligations: usize,
    scan: Option<ScanCheckResult>,
    proof: UnsatCert,
}

impl CheckedSequence {
    pub fn obligations(&self) -> usize {
        self.obligations
    }
    pub fn scan(&self) -> Option<&ScanCheckResult> {
        self.scan.as_ref()
    }
    pub fn proof(&self) -> &UnsatCert {
        &self.proof
    }
}

#[derive(Debug)]
pub enum Outcome {
    Proved(CheckedSequence),
    Refuted(Counterexample),
}

struct Probe {
    pc: u64,
    register: RegId,
    expected: Term,
    required: Term,
    seen: Term,
    kind: Violation,
}

#[derive(Clone)]
struct Frame {
    state: State,
    path: Term,
    consumed: usize,
    accumulator: Term,
    emitted: Vec<Term>,
}

impl Frame {
    fn operand(&self, s: &mut Terms, operand: &Operand) -> Result<Term, Error> {
        match operand {
            Operand::Imm(bits) => Ok(word::constant(s, bits)),
            Operand::Value(id) => self.state.value(*id),
        }
    }

    fn eax(&self, s: &mut Terms) -> Result<Term, Error> {
        Ok(s.extract(self.state.reg(SYSV.results[0])?, 31, 0))
    }
}

struct Check<'a> {
    program: &'a Program,
    entry: State,
    layout: Layout,
    left: Vec<Term>,
    right: Vec<Term>,
    domain: Term,
    result: Term,
    probes: Vec<Probe>,
    // Each slot merges actual post-store values on disjoint execution paths.
    output: Option<Vec<Term>>,
    goals: Vec<(Violation, Term)>,
    covered: Term,
}

fn install(s: &mut Terms, state: &mut State, base: u64, value: Term) {
    for i in 0..s.width(value) / 8 {
        let address = s.bv_u64(base + u64::from(i), 64);
        let byte = s.extract(value, 8 * i + 7, 8 * i);
        state.ram = s.store(state.ram, address, byte);
    }
}

fn return_slot_read(s: &mut Terms, address: Term, width: Width) -> Term {
    if width != Width::B64 {
        return s.ff();
    }
    let sp = s.bv_u64(SP, 64);
    s.eq(address, sp)
}

fn prior_output_read(at: Option<u64>, width: Width, emitted: usize) -> bool {
    at.is_some_and(|a| {
        a >= RIGHT
            && a.is_multiple_of(4)
            && a.checked_add(u64::from(width.bits() / 8))
                .is_some_and(|end| end <= RIGHT + emitted as u64 * 4)
    })
}

#[test]
fn prefix_read_exemptions_require_complete_aligned_spans() {
    assert!(prior_output_read(Some(RIGHT + 4), Width::B32, 2));
    assert!(prior_output_read(Some(RIGHT), Width::B64, 2));
    assert!(!prior_output_read(Some(RIGHT + 4), Width::B64, 2));
    assert!(!prior_output_read(Some(RIGHT + 1), Width::B32, 2));
    assert!(!prior_output_read(Some(u64::MAX - 3), Width::B64, 2));
    let mut s = Terms::new();
    let sp = s.bv_u64(SP, 64);
    assert_eq!(return_slot_read(&mut s, sp, Width::B64), s.tt());
    for width in [Width::B8, Width::B16, Width::B32] {
        assert_eq!(return_slot_read(&mut s, sp, width), s.ff());
    }
}

fn output_word(s: &mut Terms, ram: Term, index: usize) -> Term {
    let base = RIGHT + 4 * index as u64;
    let at = s.bv_u64(base, 64);
    let mut value = s.select(ram, at);
    for offset in 1..4 {
        let at = s.bv_u64(base + offset, 64);
        let byte = s.select(ram, at);
        value = s.concat(byte, value);
    }
    value
}

/// Export the final memory and register postcondition of a sequence check as a
/// symbolic theorem reconstructed from the original SSA (not `Frame`, the live
/// miter, or any satisfying assignment). This does not install a stream monitor:
/// ordered `Prefix` consumption/writes, live `EAX` at each store, and exact
/// `B64` return-slot checks remain enforced during live execution (`check` /
/// `Check`) rather than by the exported theorem, which uses an ordinary 8-byte
/// return-slot read.
pub fn export(
    program: &Program,
    file: &[u8],
    spec: Sequence,
) -> Result<super::export_v2::symbolic::Packet, Error> {
    use super::export_v2::symbolic::{FixedImage, LratProfile, fixed};
    let mut s = Solver::new();
    let run = Check::new(&mut s, program, spec)?;
    let mut request = FixedImage {
        domain: Some(run.domain),
        ..FixedImage::default()
    };
    request.registers.insert(x86::RSP, SP);
    request.registers.insert(SYSV.args[0], LEFT);
    if !matches!(spec, Sequence::Reduce { .. }) {
        request.registers.insert(SYSV.args[1], RIGHT);
        request
            .registers
            .insert(SYSV.args[2], run.left.len() as u64);
    }
    for (base, words) in [(LEFT, &run.left), (RIGHT, &run.right)] {
        let mut addr = base;
        for &t in words {
            request.inputs.push((addr, t));
            addr += u64::from(s.width(t) / 8);
        }
        if addr != base {
            request.reads.push((base, addr - base));
        }
    }
    request.reads.push((SP, 8));
    request.data.extend(
        RETURN_PC
            .to_le_bytes()
            .into_iter()
            .enumerate()
            .map(|(i, b)| (SP + i as u64, b)),
    );
    request.results.push((SYSV.results[0], run.result));
    if let Sequence::Prefix { n } = spec {
        request.reads.push((RIGHT, 4 * u64::from(n)));
        request.writes.push((RIGHT, 4 * u64::from(n)));
        let mut acc = s.bv_zero(32);
        for (i, &word) in run.left.iter().enumerate() {
            acc = s.bvadd(acc, word);
            request.outputs.push((RIGHT + 4 * i as u64, acc));
        }
    }
    let body = program.machine_body().ok_or(Error::InvalidTransition)?;
    for probe in run.probes {
        let index = program
            .original()
            .function()
            .blocks
            .iter()
            .enumerate()
            .position(|(i, _)| {
                let origin = body.provenance.origin(Site::Term(BlockId(i as u32)));
                origin.machine().is_some_and(|site| {
                    site.original_local_site == Site::Term(BlockId(0))
                        && site.window_address.pc == probe.pc
                })
            })
            .ok_or(Error::InvalidTransition)?;
        request
            .probes
            .push((index as u32, probe.register, probe.expected, probe.required));
    }
    fixed(&s, program, file, &request, LratProfile::RupOnly)
}

impl<'a> Check<'a> {
    fn new(s: &mut Solver, program: &'a Program, spec: Sequence) -> Result<Self, Error> {
        if program.machine() != MachineKind::X86SysVElf64
            || program.specialized()
            || program.machine_body().is_none()
            || program.stack_abi().is_none()
        {
            return Err(Error::AbiMismatch);
        }
        let (n, width) = match spec {
            Sequence::Compare { n, .. } => (usize::from(n), 8),
            Sequence::Reduce { op, .. } => (if op.width() == 8 { 4 } else { 8 }, op.width()),
            Sequence::Prefix { n } => (usize::from(n), 32),
        };
        let mut entry = State::entry(s, program);
        entry.registers.insert(x86::RSP, s.bv_u64(SP, 64));
        entry.registers.insert(SYSV.args[0], s.bv_u64(LEFT, 64));
        if !matches!(spec, Sequence::Reduce { .. }) {
            entry.registers.insert(SYSV.args[1], s.bv_u64(RIGHT, 64));
            entry.registers.insert(SYSV.args[2], s.bv_u64(n as u64, 64));
        }
        let pc = s.bv_u64(RETURN_PC, 64);
        install(s, &mut entry, SP, pc);
        let stride = u64::from(width / 8);
        let mut input = |base, name: &str| {
            (0..n)
                .map(|i| {
                    let value = s.declare_bv(name, width);
                    install(s, &mut entry, base + i as u64 * stride, value);
                    value
                })
                .collect::<Vec<_>>()
        };
        let left = input(LEFT, "left");
        let right = if matches!(spec, Sequence::Compare { .. }) {
            input(RIGHT, "right")
        } else {
            Vec::new()
        };
        let target = program.machine().target();
        let mut slice = |base, len| {
            let base = s.bv_u64(base, 64);
            let len = s.bv_u64(len, 64);
            Slice::new(s, target, entry.ram, base, len)
        };
        let len = n as u64 * stride;
        let mut layout = Layout::default();
        // The return token permits one exact transfer shape, not subspans.
        layout.reads.push(slice(LEFT, len)?);
        if !matches!(spec, Sequence::Reduce { .. }) {
            let second = slice(RIGHT, len)?;
            layout.reads.push(second);
            if matches!(spec, Sequence::Prefix { .. }) {
                layout.modifies.push(second);
            }
        }
        let valid = layout.requirements(s, target, entry.ram)?;
        let mut check = Self {
            program,
            entry,
            layout,
            left,
            right,
            domain: s.tt(),
            result: s.bv_zero(32),
            probes: Vec::new(),
            output: None,
            goals: vec![(Violation::Access, valid)],
            covered: s.ff(),
        };
        match spec {
            Sequence::Compare { points, .. } => check.comparison(s, points),
            Sequence::Reduce { op, pairs } => check.reduction(s, op, pairs),
            Sequence::Prefix { .. } => {
                check.output = Some(vec![s.bv_zero(32); n]);
                for &x in &check.left {
                    check.result = s.bvadd(check.result, x);
                }
            }
        }
        Ok(check)
    }

    fn comparison(&mut self, s: &mut Terms, points: Option<ComparePoints>) {
        let mut first = s.bv_u64(self.left.len() as u64, 32);
        let mut mask = s.bv_zero(32);
        // Descending construction: a smaller difference always supersedes a
        // larger one. Equality leaves the entire suffix summary unchanged.
        for (i, (&a, &b)) in self.left.iter().zip(&self.right).enumerate().rev() {
            let equal = s.eq(a, b);
            let a = s.zext(a, 24);
            let b = s.zext(b, 24);
            let difference = s.bvsub(a, b);
            self.result = s.ite(equal, self.result, difference);
            if points.is_some() && i < 16 {
                let lane = s.bv_u64(i as u64, 32);
                first = s.ite(equal, first, lane);
                let bit = s.bv_u64(1 << i, 32);
                let set = s.bvor(mask, bit);
                mask = s.ite(equal, mask, set);
            }
        }
        if let Some(points) = points {
            let full = s.bool_val(self.left.len() >= 16);
            let end = s.bv_u64(16, 32);
            let different = s.bvult(first, end);
            let choose = s.and2(full, different);
            for (pc, expected, required, kind) in [
                (points.difference_mask, mask, full, Violation::Mask),
                (
                    points.chosen_lane,
                    first,
                    choose,
                    Violation::FirstDifference,
                ),
            ] {
                self.probes.push(Probe {
                    pc,
                    register: SYSV.results[0],
                    expected,
                    required,
                    seen: s.ff(),
                    kind,
                });
            }
        }
    }

    fn reduction(&mut self, s: &mut Terms, op: Reduction, pairs: Option<u64>) {
        let mut total = s.bv_zero(op.width());
        for &x in &self.left {
            total = op.combine(s, total, x);
        }
        self.result = s.zext(total, 32 - op.width());
        let half = self.left.len() / 2;
        if op == Reduction::Saturating8PairsFit {
            let mut fits = s.tt();
            for i in 0..half {
                let (a, b) = (self.left[i], self.left[i + half]);
                let room = s.bvnot(b); // 255 - b, exactly in eight bits.
                let guard = s.bvule(a, room);
                self.domain = s.and2(self.domain, guard);
                let (a, b) = (s.zext(a, 1), s.zext(b, 1));
                let sum = s.bvadd(a, b);
                let max = s.bv_u64(255, 9);
                let in_range = s.bvule(sum, max);
                fits = s.and2(fits, in_range);
            }
            // Prove both directions over ALL inputs, outside the guard.
            self.goals.push((Violation::Range, s.eq(self.domain, fits)));
        }
        if let Some(pc) = pairs {
            let mut expected = op.combine(s, self.left[0], self.left[half]);
            for i in 1..half {
                let next = op.combine(s, self.left[i], self.left[i + half]);
                expected = s.concat(next, expected);
            }
            self.probes.push(Probe {
                pc,
                register: RegId(32), // XMM0
                expected,
                required: self.domain,
                seen: s.ff(),
                kind: Violation::Partition,
            });
        }
    }

    fn require(&mut self, s: &mut Terms, path: Term, kind: Violation, condition: Term) {
        self.goals.push((kind, s.implies(path, condition)));
    }

    fn observe(&mut self, s: &mut Terms, frame: &Frame, id: BlockId) -> Result<(), Error> {
        if self.probes.is_empty() {
            return Ok(());
        }
        let machine = self.program.machine_body().ok_or(Error::AbiMismatch)?;
        let origin = machine.provenance.origin(Site::Term(id));
        if let Some(site) = origin.machine()
            && site.original_local_site == Site::Term(BlockId(0))
        {
            for probe in &mut self.probes {
                if probe.pc == site.window_address.pc {
                    let reg = frame.state.reg(probe.register)?;
                    let actual = s.extract(reg, s.width(probe.expected) - 1, 0);
                    let equal = s.eq(actual, probe.expected);
                    self.goals.push((probe.kind, s.implies(frame.path, equal)));
                    probe.seen = s.or2(probe.seen, frame.path);
                }
            }
        }
        Ok(())
    }

    fn consume(&mut self, s: &mut Terms, frame: &mut Frame, address: Term, width: Width) {
        let i = frame.consumed;
        let expected = s.bv_u64(LEFT + i as u64 * 4, 64);
        let correct = if i < self.left.len() && i == frame.emitted.len() && width == Width::B32 {
            s.eq(address, expected)
        } else {
            s.ff()
        };
        self.require(s, frame.path, Violation::Consume, correct);
        frame.consumed += 1;
    }

    fn emit(
        &mut self,
        s: &mut Terms,
        frame: &mut Frame,
        address: Term,
        width: Width,
    ) -> Result<(), Error> {
        let j = frame.emitted.len();
        // A later store must preserve every earlier externally visible word,
        // even if another store would restore it before the return.
        for (i, &prior) in frame.emitted.iter().enumerate() {
            let current = output_word(s, frame.state.ram, i);
            let same = s.eq(current, prior);
            self.require(s, frame.path, Violation::Preservation(i), same);
        }
        let expected = s.bv_u64(RIGHT + j as u64 * 4, 64);
        let destination = if width == Width::B32 && j < self.left.len() {
            s.eq(address, expected)
        } else {
            s.ff()
        };
        self.require(s, frame.path, Violation::Destination, destination);
        let Some(&next) = self.left.get(j) else {
            return Ok(());
        };
        let consumed = s.bool_val(frame.consumed == j + 1);
        self.require(s, frame.path, Violation::Consume, consumed);
        let update = s.bvadd(frame.accumulator, next);
        frame.accumulator = frame.eax(s)?;
        let correct = s.eq(frame.accumulator, update);
        self.require(s, frame.path, Violation::Accumulator, correct);
        let value = output_word(s, frame.state.ram, j);
        frame.emitted.push(value);
        let slot = &mut self.output.as_mut().ok_or(Error::InvalidTransition)?[j];
        *slot = s.ite(frame.path, value, *slot);
        Ok(())
    }

    fn transfer(
        &mut self,
        s: &mut Terms,
        frame: &mut Frame,
        access: ast::Access,
        address: Term,
        store: Option<Term>,
    ) -> Result<Option<Term>, Error> {
        if access.endian != ast::Endian::Little || s.width(address) != 64 {
            return Err(Error::AbiMismatch);
        }
        let permission = Permission {
            address,
            bytes: access.width.bits() / 8,
            write: store.is_some(),
        };
        let return_slot = if store.is_none() {
            return_slot_read(s, address, access.width)
        } else {
            s.ff()
        };
        let legal = if return_slot == s.tt() {
            return_slot
        } else {
            let buffer = permission.allowed(s, &self.layout)?;
            s.or2(return_slot, buffer)
        };
        let aligned = s.aligned(address, u64::from(access.align));
        let valid = s.and2(legal, aligned);
        let kind = if store.is_some() {
            Violation::OutputBounds
        } else {
            Violation::Access
        };
        self.require(s, frame.path, kind, valid);
        let footprint =
            Footprint::new(access, Commit::Uniform(s.tt())).map_err(Error::Footprint)?;
        let mut loaded = None;
        for lane in footprint.lanes() {
            let offset = s.bv_u64(lane.offset, 64);
            let at = s.bvadd(address, offset);
            if let Some(value) = store {
                let byte = s.extract(value, lane.shift + 7, lane.shift);
                frame.state.ram = s.store(frame.state.ram, at, byte);
            } else {
                let byte = s.select(frame.state.ram, at);
                loaded = Some(loaded.map_or(byte, |low| s.concat(byte, low)));
            }
        }
        if self.output.is_some() {
            if store.is_some() {
                self.emit(s, frame, address, access.width)?;
            } else if return_slot != s.tt() {
                let at = s.bv_value(address).and_then(BvVal::to_u64);
                if !prior_output_read(at, access.width, frame.emitted.len()) {
                    if access.width == Width::B64 {
                        // A qword cannot consume a dword. Prove the slot
                        // exemption on this path without advancing the cursor.
                        self.require(s, frame.path, Violation::Consume, return_slot);
                    } else {
                        self.consume(s, frame, address, access.width);
                    }
                }
            }
        }
        Ok(loaded)
    }

    fn instruction(
        &mut self,
        s: &mut Terms,
        frame: &mut Frame,
        inst: &ast::Inst,
    ) -> Result<(), Error> {
        let mut args = [s.ff(); 3];
        let args = args
            .get_mut(..inst.args.len())
            .ok_or(Error::InvalidTransition)?;
        for (slot, operand) in args.iter_mut().zip(&inst.args) {
            *slot = frame.operand(s, operand)?;
        }
        let value = match &inst.op {
            Op::ReadReg(id, _) => frame.state.reg(*id)?,
            Op::WriteReg(id, _) => {
                frame.state.registers.insert(*id, args[0]);
                return Ok(());
            }
            // Every dynamic read, including undefined BSF/BSR results on
            // zero, gets its own variable. None is predicted by the checker.
            Op::ReadInput(_, width) => s.declare_bv("input", width.bits().into()),
            Op::ReadMem(access) | Op::WriteMem(access) => {
                let Some(v) = self.transfer(s, frame, *access, args[0], args.get(1).copied())?
                else {
                    return Ok(());
                };
                v
            }
            Op::Trap(_) => {
                let impossible = s.ff();
                self.require(s, frame.path, Violation::Trap, impossible);
                return Ok(());
            }
            pure @ (Op::Const(_)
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
            | Op::ByteSelect) => {
                let results = word::lower(s, pure, args).map_err(Error::Unsupported)?;
                frame
                    .state
                    .values
                    .extend(inst.results.iter().map(|p| p.id).zip(results));
                return Ok(());
            }
            Op::Fp(_)
            | Op::Havoc(_)
            | Op::Observe(_)
            | Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => {
                return Err(Error::Unsupported(format!(
                    "sequence operation: {:?}",
                    inst.op
                )));
            }
        };
        frame.state.values.insert(inst.results[0].id, value);
        Ok(())
    }

    fn terminal(&mut self, s: &mut Terms, frame: &Frame, site: Site) -> Result<(), Error> {
        if !self
            .program
            .machine_body()
            .is_some_and(|m| m.ordinary_ret(site))
        {
            return Err(Error::AbiMismatch);
        }
        let (returned, _) = stack_return(s, self.program, &self.entry, &frame.state)?;
        self.require(s, frame.path, Violation::ReturnControl, returned);
        let result = frame.eax(s)?;
        let same = s.eq(result, self.result);
        self.require(s, frame.path, Violation::ReturnValue, same);
        if let Some(out) = &self.output {
            let complete =
                s.bool_val(frame.consumed == out.len() && frame.emitted.len() == out.len());
            self.require(s, frame.path, Violation::Consume, complete);
        }
        self.covered = s.or2(self.covered, frame.path);
        Ok(())
    }

    fn execute(&mut self, s: &mut Solver, budget: &mut AttemptBudget) -> Result<(), Error> {
        let function = self.program.original().function();
        let entry = Frame {
            state: self.entry.clone(),
            path: self.domain,
            consumed: 0,
            accumulator: s.bv_zero(32),
            emitted: Vec::new(),
        };
        let mut pending = vec![(BlockId(0), entry)];
        let mut blocks = 0;
        'paths: while let Some((id, mut frame)) = pending.pop() {
            blocks += 1;
            if blocks > 100_000 {
                return Err(Error::PathBudget {
                    phase: id.0 as usize,
                });
            }
            let block = &function.blocks[id.0 as usize];
            let before = s.len();
            budget.reserve(
                Work {
                    ir_steps: block.insts.len() as u64 + 1,
                    cfg_edges: block.term.edges().count() as u64,
                    ..Work::default()
                },
                Peaks::default(),
            )?;
            self.observe(s, &frame, id)?;
            for inst in &block.insts {
                self.instruction(s, &mut frame, inst)?;
                if matches!(inst.op, Op::Trap(_)) {
                    budget.reserve_nodes(s.len(), s.len() - before)?;
                    continue 'paths;
                }
            }
            let mut enqueue =
                |s: &mut Terms, edge: &ast::Edge, mut f: Frame| -> Result<(), Error> {
                    if f.path == s.ff() {
                        return Ok(());
                    }
                    if !edge.args.is_empty() {
                        let args = edge
                            .args
                            .iter()
                            .map(|a| f.operand(s, a))
                            .collect::<Result<Vec<_>, _>>()?;
                        let params = &function.blocks[edge.block.0 as usize].params;
                        f.state.values.extend(params.iter().map(|p| p.id).zip(args));
                    } else if self
                        .program
                        .machine_body()
                        .and_then(|m| m.provenance.origin(Site::Term(edge.block)).machine())
                        .is_some_and(|site| site.original_local_site == Site::Term(BlockId(0)))
                    {
                        // L0 windows have separate SSA namespaces.
                        f.state.values.clear();
                    }
                    pending.push((edge.block, f));
                    Ok(())
                };
            match &block.term {
                ast::Term::Jump(edge) => enqueue(s, edge, frame)?,
                ast::Term::BranchIf { cond, yes, no } => {
                    let flag = frame.operand(s, cond)?;
                    let taken = word::is_set(s, flag);
                    if let Some(value) = s.bool_value(taken) {
                        enqueue(s, if value { yes } else { no }, frame)?;
                    } else {
                        let mut other = frame.clone();
                        let not_taken = s.not(taken);
                        other.path = s.and2(frame.path, not_taken);
                        frame.path = s.and2(frame.path, taken);
                        enqueue(s, no, other)?;
                        enqueue(s, yes, frame)?;
                    }
                }
                ast::Term::IndirectJump { context, target } => {
                    frame.state.transfer =
                        Some((frame.operand(s, context)?, frame.operand(s, target)?));
                    self.terminal(s, &frame, Site::Term(id))?;
                }
                ast::Term::TrapExit(_) => {
                    let impossible = s.ff();
                    self.require(s, frame.path, Violation::Trap, impossible);
                }
                ast::Term::Call { .. } | ast::Term::Return(_) => return Err(Error::AbiMismatch),
            }
            budget.reserve_nodes(s.len(), s.len() - before)?;
        }
        let before = s.len();
        self.goals
            .push((Violation::Coverage, s.eq(self.domain, self.covered)));
        for p in &self.probes {
            self.goals.push((p.kind, s.eq(p.seen, p.required)));
        }
        budget.reserve_nodes(s.len(), s.len() - before)?;
        Ok(())
    }

    fn scan_goals(
        &mut self,
        s: &mut Terms,
        budget: &mut AttemptBudget,
    ) -> Result<Option<ScanCheckResult>, Error> {
        let Some(output) = self.output.as_ref() else {
            return Ok(None);
        };
        // One zero, then two declarations, an add and an equality per slot.
        // The arena's private append-only tables grow geometrically. Reserve
        // spare handles and allow two buckets per interned node before rounding
        // up, including a control byte per bucket and a trailing control group.
        let n = output.len();
        let nodes = 1 + 4 * n;
        let handles = nodes.max(4).next_power_of_two();
        let buckets = (2 * (1 + 2 * n)).max(4).next_power_of_two();
        let arena = size_of::<ScanCheckResult>()
            + nodes * (size_of::<super::RawNode>() + 2 * size_of::<usize>())
            + handles * size_of::<usize>()
            + buckets * (size_of::<(usize, ExprId)>() + 1)
            + 16;
        let retained = arena
            + size_of::<u64>()
            + n * (size_of::<Emit>() + size_of::<Judgment>() + "entry[255]after_store[255]".len());
        budget.reserve(
            Work {
                expression_nodes: nodes as u64,
                ..Work::default()
            },
            Peaks {
                retained_bytes: retained as u64,
                live_nodes: s.len() as u64,
            },
        )?;
        let mut raw = RawExprArena::new();
        // Construct from exactly one limb, not a Vec grown from empty.
        let zero = BvVal::from_u64(0, 32);
        let mut emissions = Vec::with_capacity(n);
        let mut equalities = Vec::with_capacity(n);
        let mut allocated = arena
            + std::mem::size_of_val(zero.limbs())
            + emissions.capacity() * size_of::<Emit>()
            + equalities.capacity() * size_of::<Judgment>();
        let mut prefix = raw.bv(zero);
        let mut bindings = Vec::with_capacity(n * 2);
        let mut roots = Vec::with_capacity(n);
        for (i, (&input, &actual)) in self.left.iter().zip(output).enumerate() {
            let x = format!("entry[{i}]");
            let y = format!("after_store[{i}]");
            allocated += x.capacity() + y.capacity();
            let x = raw.declare(x, RawSort::bv(32)?);
            let y = raw.declare(y, RawSort::bv(32)?);
            bindings.extend([(x, input), (y, actual)]);
            prefix = raw.apply(RawOp::Add, &[prefix, x.expr()])?;
            roots.push(raw.apply(RawOp::Eq, &[y.expr(), prefix])?);
            equalities.push(Judgment::TermEq(y.expr(), prefix));
        }
        if allocated > retained {
            budget.reserve(
                Work::default(),
                Peaks {
                    retained_bytes: allocated as u64,
                    ..Peaks::default()
                },
            )?;
        }
        // These are goals, NOT solver assumptions. The local table gives
        // each proposed judgment an arena-qualified identity. No Emit escapes
        // unless the entire miter, including these exact bindings, is UNSAT.
        let lowering = raw.lower_bound(s, raw.topological(&roots)?, &bindings)?;
        let contexts = ContextArena::new(&[None])?;
        let mut nodes = ScopedFacts::new(&contexts, &mut raw);
        let destination = OutputRegionId {
            base: RIGHT,
            bytes: output.len() as u64 * 4,
        };
        for (index, (&root, &eq)) in roots.iter().zip(&equalities).enumerate() {
            let Judgment::TermEq(value, _) = eq else {
                return Err(Error::InvalidContext);
            };
            self.goals
                .push((Violation::Emission(index), lowering.term(s, root)?));
            let derivation = nodes.assume(contexts.id(0)?, eq)?;
            emissions.push(Emit {
                index,
                value,
                destination,
                derivation,
            });
        }
        Ok(Some(ScanCheckResult {
            raw,
            emissions,
            equalities,
        }))
    }
}

/// Check a complete invocation, with no ambient assertions or caller-supplied
/// path facts. `Unknown`, unsupported L0 and exhaustion are errors, never SAT.
pub fn check(
    program: &Program,
    spec: Sequence,
    budget: &mut AttemptBudget,
) -> Result<Outcome, Error> {
    let _subject = super::telemetry::subject(|| super::SourceId::new(program, 0));
    let site = |count| super::QuerySite {
        kind: super::QueryKind::W6Sequence,
        from: Some(Origin::Entry),
        label: Some(format!("{spec:?}")),
        obligations: (0..count).map(|i| super::ObligationId(0, i)).collect(),
        ..super::QuerySite::default()
    };
    budget
        .preflight(Work {
            checker_work: 1,
            ..Work::default()
        })
        .map_err(Error::from)
        .inspect_err(|e| super::telemetry::refused(e, || site(0)))?;
    let mut s = Solver::new();
    let mut run = Check::new(&mut s, program, spec)?;
    let witness = run.domain != s.tt();
    budget
        .reserve_nodes(s.len(), s.len())
        .map_err(Error::from)
        .inspect_err(|e| {
            super::telemetry::refused(e, || {
                if witness {
                    super::QuerySite {
                        kind: super::QueryKind::Witness,
                        ..super::QuerySite::default()
                    }
                } else {
                    site(0)
                }
            })
        })?;
    if witness {
        super::telemetry::kind(super::QueryKind::Witness);
        match budget.query(&mut s, &[run.domain])? {
            SolveResult::Sat(_) => {}
            SolveResult::Unsat(_) => return Err(Error::EmptyDomain(Origin::Entry)),
            SolveResult::Unknown(reason) => return Err(reason.into()),
        }
    }
    run.execute(&mut s, budget)
        .inspect_err(|e| super::telemetry::refused(e, || site(run.goals.len())))?;
    let before = s.len();
    let scan = run
        .scan_goals(&mut s, budget)
        .inspect_err(|e| super::telemetry::refused(e, || site(run.goals.len())))?;
    let valid = run
        .goals
        .iter()
        .fold(s.tt(), |acc, &(_, goal)| s.and2(acc, goal));
    let bad = s.not(valid);
    let query = || site(run.goals.len());
    budget
        .reserve_nodes(s.len(), s.len() - before)
        .map_err(Error::from)
        .inspect_err(|e| super::telemetry::refused(e, query))?;
    super::telemetry::site(query);
    match budget.query(&mut s, &[bad])? {
        SolveResult::Unknown(reason) => Err(reason.into()),
        SolveResult::Unsat(proof) => Ok(Outcome::Proved(CheckedSequence {
            obligations: run.goals.len(),
            scan,
            proof,
        })),
        SolveResult::Sat(model) => {
            let mut eval = model.evaluator(&s);
            let violations: Vec<Violation> = run
                .goals
                .iter()
                .filter_map(|&(kind, goal)| (eval.eval_bool(goal) == Some(false)).then_some(kind))
                .collect();
            let mut bytes = |slots: &[Term]| -> Result<Vec<u8>, Error> {
                let mut out = Vec::new();
                for &slot in slots {
                    out.extend(eval.eval_bv(slot).ok_or(Error::InvalidTerm)?.to_le_bytes());
                }
                Ok(out)
            };
            let left = bytes(&run.left)?;
            let right = bytes(&run.right)?;
            let retained = size_of::<Counterexample>()
                + left.capacity()
                + right.capacity()
                + violations.capacity() * size_of::<Violation>();
            budget.reserve(
                Work::default(),
                Peaks {
                    retained_bytes: retained as u64,
                    ..Peaks::default()
                },
            )?;
            Ok(Outcome::Refuted(Counterexample {
                left,
                right,
                violations,
            }))
        }
    }
}
