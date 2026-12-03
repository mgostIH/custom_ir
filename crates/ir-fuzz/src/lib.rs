//! Deterministic, seeded generator of verified IR functions for differential
//! testing. One generator drives every semantic oracle (`ir-eval`, the Cranelift
//! JIT, the SAT bit-blaster, SMT-LIB2/Z3 and the Lean operational semantics) on
//! the same functions and concrete inputs; see `tests/oracles.rs`.
//!
//! A case is reproducible from `(seed, index)` alone. Generation is biased toward
//! semantic corners: `bv1`, narrow and odd widths, the 64-bit limb boundary,
//! shift and rotate counts at or above the width, division by zero and
//! `INT_MIN / -1`, carry/borrow overflow, width conversions, phi merges, bounded
//! loops, calls with resumed continuations, and little/big-endian memory over a
//! window the JIT maps directly and one it reaches only through host callbacks.
//! Every generated function passes [`ir_core::verify::verify`], every memory
//! access is in bounds and meets its declared alignment, and every loop is
//! bounded, so no oracle has to agree on a fault or an exhausted budget.

use std::collections::BTreeMap;

use ir_core::{
    ast::{
        Access, Binary, Binding, Bits, Block, BlockId, Edge, Endian, Function, Inst, Op, Operand,
        RegId, Term, Unary, ValueId, Width,
    },
    verify::{result_widths, verify},
};

/// A memory window the native backend may map directly.
pub const FAST_BASE: u64 = 0x1000;
/// A memory window reached only through host callbacks.
pub const SLOW_BASE: u64 = 0x2000;
pub const REGION_LEN: usize = 32;
/// Register cells and their fixed widths; every input initializes all of them.
pub const REGISTERS: [(RegId, Width); 4] = [
    (RegId(0), Width::B32),
    (RegId(1), Width::B8),
    (RegId(2), Width::B64),
    (RegId(3), width(17)),
];
const CALL_TARGET: u64 = 0x0800_1234;
// Repetition biases the draw toward bv1, bytes, words and the limb boundary.
const WIDTHS: [u16; 24] = [
    1, 1, 2, 3, 4, 5, 6, 7, 8, 8, 16, 16, 17, 32, 32, 33, 63, 64, 64, 65, 96, 127, 128, 128,
];
const MAX_CONCAT: u16 = 192;
const INPUTS: usize = 3;

const fn width(bits: u16) -> Width {
    match Width::new(bits) {
        Some(width) => width,
        None => panic!("invalid width"),
    }
}

/// SplitMix64: small, fast and fully determined by its seed.
#[derive(Clone, Debug)]
pub struct Rng(u64);

impl Rng {
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Uniform in `0..n`; `n` must be nonzero.
    pub fn below(&mut self, n: usize) -> usize {
        (self.next_u64() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: u64) -> bool {
        self.next_u64() % 100 < percent
    }

    pub fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())]
    }
}

/// Corner bit patterns: 0, 1, all ones, `INT_MIN`, `INT_MAX`, alternating bits, random.
pub fn corner(rng: &mut Rng, width: Width) -> Bits {
    let w = width.bits();
    let len = usize::from(w.div_ceil(8));
    let fill = |byte: u8| Bits::from_le_bytes(width, &vec![byte; len]);
    match rng.below(9) {
        0 => Bits::from_u64(width, 0),
        1 => Bits::from_u64(width, 1),
        2 => Bits::low_ones(width, w),
        3 => Bits::one_hot(width, w - 1).unwrap_or_else(|| Bits::from_u64(width, 0)),
        4 => Bits::low_ones(width, w - 1),
        5 => fill(0x55),
        6 => fill(0xaa),
        _ => {
            let bytes: Vec<u8> = (0..len).map(|_| rng.next_u64() as u8).collect();
            Bits::from_le_bytes(width, &bytes)
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Shape {
    /// One block of pure operations.
    Straight,
    /// A branch whose arms merge through block parameters.
    Diamond,
    /// A loop of at most seven iterations carrying block parameters.
    Loop,
    /// Any of the above with fast/slow, little/big-endian memory accesses.
    Memory,
    /// Any of the above with register reads and writes.
    Registers,
    /// Calls whose continuations resume after the host changes registers.
    Call,
}

impl Shape {
    pub const ALL: [Self; 6] = [
        Self::Straight,
        Self::Diamond,
        Self::Loop,
        Self::Memory,
        Self::Registers,
        Self::Call,
    ];

    pub const fn name(self) -> &'static str {
        match self {
            Self::Straight => "straight",
            Self::Diamond => "diamond",
            Self::Loop => "loop",
            Self::Memory => "memory",
            Self::Registers => "registers",
            Self::Call => "call",
        }
    }
}

/// One concrete input: arguments, the full register bank, and both memory windows.
#[derive(Clone, Debug)]
pub struct Input {
    pub args: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    pub fast: Vec<u8>,
    pub slow: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct Case {
    pub seed: u64,
    pub index: usize,
    pub shape: Shape,
    pub function: Function,
    pub inputs: Vec<Input>,
}

impl Case {
    pub fn has_calls(&self) -> bool {
        self.function.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }))
    }

    /// No register or memory instructions.
    pub fn is_pure(&self) -> bool {
        self.function.blocks.iter().flat_map(|b| &b.insts).all(|i| i.op.is_pure())
    }

    /// No block is reachable from itself (the SMT exporter and SAT equivalence
    /// require this; the other oracles execute loops).
    pub fn is_acyclic(&self) -> bool {
        // Depth-first search for a back edge: 1 = on the stack, 2 = finished.
        let blocks = &self.function.blocks;
        let mut state = vec![0u8; blocks.len()];
        let mut stack = vec![(0usize, 0usize)];
        state[0] = 1;
        while let Some(&mut (block, ref mut next)) = stack.last_mut() {
            let Some(edge) = blocks[block].term.edges().nth(*next) else {
                state[block] = 2;
                stack.pop();
                continue;
            };
            *next += 1;
            let to = edge.block.0 as usize;
            match state[to] {
                0 => {
                    state[to] = 1;
                    stack.push((to, 0));
                }
                1 => return false,
                _ => {}
            }
        }
        true
    }

    /// The exact reproduction recipe and canonical printed IR.
    pub fn describe(&self) -> String {
        format!(
            "seed={:#x} case={} shape={} (reproduce: IR_FUZZ_SEED={:#x} IR_FUZZ_CASES={})\n{}",
            self.seed,
            self.index,
            self.shape.name(),
            self.seed,
            self.index + 1,
            self.function
        )
    }
}

/// Generate case `index` of the batch named by `seed`.
pub fn generate(seed: u64, index: usize) -> Case {
    let shape = Shape::ALL[index % Shape::ALL.len()];
    let mut rng = Rng::new(seed ^ (index as u64).wrapping_mul(0xd1b5_4a32_d192_ed03));
    let memory = matches!(shape, Shape::Memory);
    let registers = matches!(shape, Shape::Registers | Shape::Call) || (memory && rng.chance(50));
    let cfg = match shape {
        Shape::Straight => Cfg::Straight,
        Shape::Diamond => Cfg::Diamond,
        Shape::Loop => Cfg::Loop,
        Shape::Memory | Shape::Registers => rng.pick(&[Cfg::Straight, Cfg::Diamond, Cfg::Loop]),
        Shape::Call => Cfg::Call,
    };
    let params: Vec<Width> = (0..1 + rng.below(4)).map(|_| width(rng.pick(&WIDTHS))).collect();
    let mut g = Gen {
        rng,
        widths: Vec::new(),
        pool: Vec::new(),
        insts: Vec::new(),
        memory,
        registers,
    };
    let params: Vec<Binding> = params.into_iter().map(|w| g.bind(w)).collect();
    let (blocks, returns) = match cfg {
        Cfg::Straight => g.straight(),
        Cfg::Diamond => g.diamond(),
        Cfg::Loop => g.bounded_loop(),
        Cfg::Call => g.call(),
    };
    let function = Function {
        name: format!("fuzz_{seed:x}_{index}"),
        params,
        returns,
        blocks,
    };
    let case = Case {
        seed,
        index,
        shape,
        inputs: (0..INPUTS).map(|_| g.input(&function)).collect(),
        function,
    };
    if let Err(error) = verify(&case.function) {
        panic!("generator emitted unverified IR: {error}\n{}", case.describe());
    }
    case
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cfg {
    Straight,
    Diamond,
    Loop,
    Call,
}

struct Gen {
    rng: Rng,
    /// Width of every defined value, by `ValueId`.
    widths: Vec<Width>,
    /// Values dominating the insertion point.
    pool: Vec<ValueId>,
    insts: Vec<Inst>,
    memory: bool,
    registers: bool,
}

impl Gen {
    fn bind(&mut self, width: Width) -> Binding {
        let id = ValueId(self.widths.len() as u32);
        self.widths.push(width);
        self.pool.push(id);
        Binding { id, width }
    }

    fn width_of(&self, operand: &Operand) -> Width {
        match operand {
            Operand::Value(id) => self.widths[id.0 as usize],
            Operand::Imm(bits) => bits.width(),
        }
    }

    fn emit(&mut self, op: Op, args: Vec<Operand>) -> Vec<Operand> {
        let widths: Vec<Width> = args.iter().map(|a| self.width_of(a)).collect();
        let results: Vec<Binding> = match result_widths(&op, &widths) {
            Ok(widths) => widths.into_iter().map(|w| self.bind(w)).collect(),
            Err(error) => panic!("generator emitted ill-typed {op:?} {widths:?}: {error}"),
        };
        let values = results.iter().map(|b| Operand::Value(b.id)).collect();
        self.insts.push(Inst { results, op, args });
        values
    }

    fn emit1(&mut self, op: Op, args: Vec<Operand>) -> Operand {
        self.emit(op, args).swap_remove(0)
    }

    fn imm(width: Width, value: u64) -> Operand {
        Operand::Imm(Bits::from_u64(width, value))
    }

    /// An operand of `width`: usually an available value, else a corner literal or
    /// a conversion of another value.
    fn value(&mut self, width: Width) -> Operand {
        let matching: Vec<ValueId> =
            self.pool.iter().copied().filter(|id| self.widths[id.0 as usize] == width).collect();
        if !matching.is_empty() && self.rng.chance(80) {
            // Prefer recent definitions to build deep chains.
            let recent = matching.len().saturating_sub(6);
            let id = if self.rng.chance(50) {
                matching[recent + self.rng.below(matching.len() - recent)]
            } else {
                self.rng.pick(&matching)
            };
            return Operand::Value(id);
        }
        if self.rng.chance(35) {
            return Operand::Imm(corner(&mut self.rng, width));
        }
        let source = Operand::Value(self.rng.pick(&self.pool));
        let from = self.width_of(&source);
        let op = match from.bits().cmp(&width.bits()) {
            std::cmp::Ordering::Greater if self.rng.chance(50) => Op::Trunc(width),
            std::cmp::Ordering::Greater => Op::Extract {
                lo: self.rng.below(usize::from(from.bits() - width.bits()) + 1) as u16,
                width,
            },
            std::cmp::Ordering::Less if self.rng.chance(50) => Op::ZExt(width),
            std::cmp::Ordering::Less => Op::SExt(width),
            std::cmp::Ordering::Equal => return source,
        };
        self.emit1(op, vec![source])
    }

    fn some_width(&mut self) -> Width {
        if self.rng.chance(60) {
            let id = self.rng.pick(&self.pool);
            self.widths[id.0 as usize]
        } else {
            width(self.rng.pick(&WIDTHS))
        }
    }

    /// Shift and rotate counts at and beyond the width, all ones, or in range.
    fn count(&mut self, width: Width) -> Operand {
        if self.rng.chance(50) {
            return self.value(width);
        }
        let w = u64::from(width.bits());
        let random = self.rng.next_u64() % w;
        match self.rng.pick(&[0, 1, 2, 3, 4, 5, 6]) {
            0 => Self::imm(width, 0),
            1 => Self::imm(width, 1),
            2 => Self::imm(width, w - 1),
            3 => Self::imm(width, w),
            4 => Self::imm(width, w + 1),
            5 => Operand::Imm(Bits::low_ones(width, width.bits())),
            _ => Self::imm(width, random),
        }
    }

    fn pure(&mut self) {
        let w = self.some_width();
        let bits = w.bits();
        match self.rng.below(19) {
            0..=3 => {
                let op = self.rng.pick(&[
                    Binary::Add,
                    Binary::Sub,
                    Binary::Mul,
                    Binary::And,
                    Binary::Or,
                    Binary::Xor,
                ]);
                let args = vec![self.value(w), self.value(w)];
                self.emit(Op::Binary(op), args);
            }
            4 | 5 => {
                let op = self.rng.pick(&[
                    Binary::Shl,
                    Binary::LShr,
                    Binary::AShr,
                    Binary::Rol,
                    Binary::Ror,
                ]);
                let args = vec![self.value(w), self.count(w)];
                self.emit(Op::Binary(op), args);
            }
            6 | 7 => {
                let op =
                    self.rng.pick(&[Binary::UDiv, Binary::SDiv, Binary::URem, Binary::SRem]);
                let dividend = if self.rng.chance(25) {
                    Operand::Imm(Bits::one_hot(w, bits - 1).unwrap_or_else(|| Bits::from_u64(w, 0)))
                } else {
                    self.value(w)
                };
                let divisor = match self.rng.below(10) {
                    0..=2 => Self::imm(w, 0),
                    3 | 4 => Operand::Imm(Bits::low_ones(w, bits)),
                    _ => self.value(w),
                };
                self.emit(Op::Binary(op), vec![dividend, divisor]);
            }
            8 => {
                let op = self.rng.pick(&[
                    Binary::Eq,
                    Binary::Ne,
                    Binary::ULt,
                    Binary::ULe,
                    Binary::SLt,
                    Binary::SLe,
                ]);
                let args = vec![self.value(w), self.value(w)];
                self.emit(Op::Binary(op), args);
            }
            9 => {
                let op = self.rng.pick(Unary::ALL);
                let arg = self.value(w);
                self.emit(Op::Unary(op), vec![arg]);
            }
            10 => {
                let op = if self.rng.chance(50) { Op::Adc } else { Op::Sbb };
                let carry = if self.rng.chance(50) {
                    Self::imm(Width::B1, self.rng.next_u64() & 1)
                } else {
                    self.value(Width::B1)
                };
                let args = vec![self.value(w), self.value(w), carry];
                self.emit(op, args);
            }
            11 => {
                let args = vec![self.value(Width::B1), self.value(w), self.value(w)];
                self.emit(Op::Select, args);
            }
            12 => {
                let source = self.value(w);
                let take = 1 + self.rng.below(usize::from(bits));
                let lo = self.rng.below(usize::from(bits) - take + 1);
                self.emit(Op::Extract { lo: lo as u16, width: width(take as u16) }, vec![source]);
            }
            13 => {
                let low = self.some_width();
                let high = if bits + low.bits() > MAX_CONCAT { Width::B1 } else { w };
                let args = vec![self.value(high), self.value(low)];
                self.emit(Op::Concat, args);
            }
            14 => {
                let from = width(self.rng.pick(&WIDTHS).min(bits));
                let op = if self.rng.chance(50) { Op::ZExt(w) } else { Op::SExt(w) };
                let arg = self.value(from);
                self.emit(op, vec![arg]);
            }
            15 => {
                let from = width(self.rng.pick(&WIDTHS).max(bits));
                let arg = self.value(from);
                self.emit(Op::Trunc(w), vec![arg]);
            }
            16 if bits.is_multiple_of(8) => {
                let source = self.value(w);
                let indices = if self.rng.chance(50) {
                    self.value(w)
                } else {
                    // Some indices name bytes above the source width (which read as zero).
                    let lanes = usize::from(bits / 8);
                    let bytes: Vec<u8> =
                        (0..lanes).map(|_| self.rng.below(lanes + 2) as u8).collect();
                    Operand::Imm(Bits::from_le_bytes(w, &bytes))
                };
                self.emit(Op::ByteSelect, vec![source, indices]);
            }
            17 => {
                let lanes: Vec<u16> = (1..=bits).filter(|l| bits.is_multiple_of(*l)).collect();
                let lane = width(self.rng.pick(&lanes));
                let op = self.rng.pick(&[
                    Binary::Add,
                    Binary::Sub,
                    Binary::Mul,
                    Binary::UDiv,
                    Binary::SRem,
                    Binary::Xor,
                    Binary::Shl,
                    Binary::AShr,
                    Binary::Ror,
                ]);
                let args = vec![self.value(w), self.value(w)];
                self.emit(Op::LaneMap { lane, op }, args);
            }
            _ => {
                let value = corner(&mut self.rng, w);
                self.emit(Op::Const(value), Vec::new());
            }
        }
    }

    /// An in-bounds address meeting the access's alignment, in one of the two windows.
    fn address(&mut self) -> (Access, Operand) {
        let size = self.rng.pick(&[1usize, 1, 2, 2, 4, 4, 8, 8, 3, 16]);
        let natural = size > 1 && size.is_power_of_two() && self.rng.chance(50);
        let access = Access {
            width: width(size as u16 * 8),
            endian: if self.rng.chance(50) { Endian::Little } else { Endian::Big },
            align: if natural { size as u16 } else { 1 },
        };
        let base = if self.rng.chance(50) { FAST_BASE } else { SLOW_BASE };
        if self.rng.chance(20) {
            let offset = if natural {
                self.rng.below(REGION_LEN / size) * size
            } else {
                self.rng.below(REGION_LEN - size + 1)
            };
            return (access, Self::imm(Width::B32, base + offset as u64));
        }
        let x = self.value(Width::B32);
        let offset = if natural {
            let slot = self.emit1(
                Op::Binary(Binary::And),
                vec![x, Self::imm(Width::B32, (REGION_LEN / size - 1) as u64)],
            );
            let shift = u64::from(size.trailing_zeros());
            self.emit1(Op::Binary(Binary::Shl), vec![slot, Self::imm(Width::B32, shift)])
        } else {
            // The largest all-ones mask that keeps every byte inside the window.
            let mut mask = 1;
            while mask * 2 - 1 <= REGION_LEN - size {
                mask *= 2;
            }
            self.emit1(Op::Binary(Binary::And), vec![x, Self::imm(Width::B32, mask as u64 - 1)])
        };
        let base = Self::imm(Width::B32, base);
        let args = if self.rng.chance(50) { vec![offset, base] } else { vec![base, offset] };
        (access, self.emit1(Op::Binary(Binary::Add), args))
    }

    fn event(&mut self) {
        let memory = self.memory && (!self.registers || self.rng.chance(60));
        let write = self.rng.chance(45);
        if memory {
            let (access, address) = self.address();
            if write {
                let value = self.value(access.width);
                self.emit(Op::WriteMem(access), vec![address, value]);
            } else {
                self.emit(Op::ReadMem(access), vec![address]);
            }
        } else {
            let (reg, w) = self.rng.pick(&REGISTERS);
            if write {
                let value = self.value(w);
                self.emit(Op::WriteReg(reg, w), vec![value]);
            } else {
                self.emit(Op::ReadReg(reg, w), Vec::new());
            }
        }
    }

    fn ops(&mut self, count: usize) {
        for _ in 0..count {
            if (self.memory || self.registers) && self.rng.chance(35) {
                self.event();
            } else {
                self.pure();
            }
        }
    }

    fn some_ops(&mut self) {
        let count = 2 + self.rng.below(7);
        self.ops(count);
    }

    fn condition(&mut self) -> Operand {
        if self.rng.chance(70) {
            let w = self.some_width();
            let op = self.rng.pick(&[Binary::Eq, Binary::Ne, Binary::ULt, Binary::SLe]);
            let args = vec![self.value(w), self.value(w)];
            self.emit1(Op::Binary(op), args)
        } else {
            self.value(Width::B1)
        }
    }

    fn close(&mut self, params: Vec<Binding>, term: Term) -> Block {
        Block { params, insts: std::mem::take(&mut self.insts), term }
    }

    /// Fold every value defined at `pool[from..]` into one `bv64`, so a wrong
    /// result anywhere is observable: rotate, then xor in each value's low and
    /// (for wide values) high 64 bits.
    fn digest(&mut self, from: usize) -> Operand {
        let ids = self.pool[from..].to_vec();
        let mut acc = Self::imm(Width::B64, 0x9e37_79b9_7f4a_7c15);
        for id in ids {
            let value = Operand::Value(id);
            let bits = self.widths[id.0 as usize].bits();
            let parts = match bits.cmp(&64) {
                std::cmp::Ordering::Less => vec![self.emit1(Op::ZExt(Width::B64), vec![value])],
                std::cmp::Ordering::Equal => vec![value],
                std::cmp::Ordering::Greater => vec![
                    self.emit1(Op::Trunc(Width::B64), vec![value.clone()]),
                    self.emit1(Op::Extract { lo: bits - 64, width: Width::B64 }, vec![value]),
                ],
            };
            for part in parts {
                let rotated =
                    self.emit1(Op::Binary(Binary::Rol), vec![acc, Self::imm(Width::B64, 5)]);
                acc = self.emit1(Op::Binary(Binary::Xor), vec![rotated, part]);
            }
        }
        acc
    }

    /// A digest of every dominating value, then up to two recent values.
    fn returns(&mut self) -> (Term, Vec<Width>) {
        let mut values = vec![self.digest(0)];
        for _ in 0..self.rng.below(3) {
            let recent = self.pool.len().saturating_sub(8);
            values.push(Operand::Value(self.pool[recent + self.rng.below(self.pool.len() - recent)]));
        }
        let widths = values.iter().map(|v| self.width_of(v)).collect();
        (Term::Return(values), widths)
    }

    /// Entry stays block 0; the rest are numbered in a random order, so block
    /// numbering is generally not a dominance order.
    fn layout(&mut self, count: usize) -> Vec<BlockId> {
        let mut ids: Vec<u32> = (1..count as u32).collect();
        for i in (1..ids.len()).rev() {
            ids.swap(i, self.rng.below(i + 1));
        }
        std::iter::once(BlockId(0)).chain(ids.into_iter().map(BlockId)).collect()
    }

    fn place(layout: &[BlockId], blocks: Vec<Block>) -> Vec<Block> {
        let mut placed: Vec<Option<Block>> = (0..blocks.len()).map(|_| None).collect();
        for (block, id) in blocks.into_iter().zip(layout) {
            placed[id.0 as usize] = Some(block);
        }
        placed.into_iter().map(|b| b.expect("every layout slot is filled")).collect()
    }

    fn straight(&mut self) -> (Vec<Block>, Vec<Width>) {
        let count = 4 + self.rng.below(10);
        self.ops(count);
        let (term, returns) = self.returns();
        (vec![self.close(Vec::new(), term)], returns)
    }

    fn diamond(&mut self) -> (Vec<Block>, Vec<Width>) {
        // Logical order: entry, then, [else,] merge.
        let skip_else = self.rng.chance(25);
        let layout = self.layout(if skip_else { 3 } else { 4 });
        let merge = layout[layout.len() - 1];
        self.some_ops();
        let cond = self.condition();
        // Slot 0 carries a digest of each arm's own values into the merge.
        let mut merged = vec![Width::B64];
        merged.extend((0..self.rng.below(3)).map(|_| self.some_width()));
        let no = if skip_else {
            let args = merged.iter().map(|&w| self.value(w)).collect();
            Edge { block: merge, args }
        } else {
            Edge { block: layout[2], args: Vec::new() }
        };
        let yes = Edge { block: layout[1], args: Vec::new() };
        let mut blocks = vec![self.close(Vec::new(), Term::BranchIf { cond, yes, no })];
        let mark = self.pool.len();
        for _ in 0..if skip_else { 1 } else { 2 } {
            self.some_ops();
            let mut args = vec![self.digest(mark)];
            args.extend(merged[1..].iter().map(|&w| self.value(w)));
            blocks.push(self.close(Vec::new(), Term::Jump(Edge { block: merge, args })));
            self.pool.truncate(mark);
        }
        let params = merged.iter().map(|&w| self.bind(w)).collect();
        self.some_ops();
        let (term, returns) = self.returns();
        blocks.push(self.close(params, term));
        (Self::place(&layout, blocks), returns)
    }

    fn bounded_loop(&mut self) -> (Vec<Block>, Vec<Width>) {
        // Logical order: entry, header, body, exit.
        let layout = self.layout(4);
        self.some_ops();
        let seed = self.value(Width::B8);
        let trips = self.emit1(Op::Binary(Binary::And), vec![seed, Self::imm(Width::B8, 7)]);
        // Slot 0 accumulates a digest of every iteration's body values.
        let mut carried = vec![Width::B64];
        carried.extend((0..1 + self.rng.below(2)).map(|_| self.some_width()));
        let mut args = vec![trips];
        args.extend(carried.iter().map(|&w| self.value(w)));
        let mut blocks = vec![self.close(Vec::new(), Term::Jump(Edge { block: layout[1], args }))];

        let counter = self.bind(Width::B8);
        let params: Vec<Binding> = carried.iter().map(|&w| self.bind(w)).collect();
        let done = self.emit1(
            Op::Binary(Binary::Eq),
            vec![Operand::Value(counter.id), Self::imm(Width::B8, 0)],
        );
        let term = Term::BranchIf {
            cond: done,
            yes: Edge { block: layout[3], args: Vec::new() },
            no: Edge { block: layout[2], args: Vec::new() },
        };
        let mut header_params = vec![counter];
        header_params.extend(params.iter().copied());
        blocks.push(self.close(header_params, term));
        let mark = self.pool.len();

        self.some_ops();
        let mut next = vec![self.emit1(
            Op::Binary(Binary::Sub),
            vec![Operand::Value(counter.id), Self::imm(Width::B8, 1)],
        )];
        let body = self.digest(mark);
        for (i, param) in params.iter().enumerate() {
            let carry = Operand::Value(param.id);
            if i == 0 {
                let rotated =
                    self.emit1(Op::Binary(Binary::Rol), vec![carry, Self::imm(Width::B64, 7)]);
                next.push(self.emit1(Op::Binary(Binary::Xor), vec![rotated, body.clone()]));
                continue;
            }
            let op = self.rng.pick(&[Binary::Add, Binary::Xor, Binary::Mul, Binary::Sub, Binary::Rol]);
            let step = self.value(param.width);
            next.push(self.emit1(Op::Binary(op), vec![carry, step]));
        }
        blocks.push(self.close(Vec::new(), Term::Jump(Edge { block: layout[1], args: next })));
        self.pool.truncate(mark);

        self.some_ops();
        let (term, returns) = self.returns();
        blocks.push(self.close(Vec::new(), term));
        (Self::place(&layout, blocks), returns)
    }

    fn call(&mut self) -> (Vec<Block>, Vec<Width>) {
        // Logical order: entry, continuation, [second continuation].
        let calls = if self.rng.chance(50) { 2 } else { 1 };
        let layout = self.layout(calls + 1);
        let mut blocks = Vec::new();
        let mut params = Vec::new();
        for next in &layout[1..] {
            self.some_ops();
            let context = Self::imm(Width::B32, self.rng.next_u64() & 3);
            let target = if self.rng.chance(50) {
                Self::imm(Width::B32, CALL_TARGET)
            } else {
                let x = self.value(Width::B32);
                self.emit1(Op::Binary(Binary::Add), vec![x, Self::imm(Width::B32, CALL_TARGET)])
            };
            let carried: Vec<Width> = (0..self.rng.below(3)).map(|_| self.some_width()).collect();
            let args = carried.iter().map(|&w| self.value(w)).collect();
            let continuation = Edge { block: *next, args };
            let term = Term::Call { context, target, continuation };
            blocks.push(self.close(std::mem::take(&mut params), term));
            params = carried.iter().map(|&w| self.bind(w)).collect();
        }
        self.some_ops();
        let (term, returns) = if self.rng.chance(30) {
            let context = self.value(Width::B32);
            let target = if self.rng.chance(50) { Width::B32 } else { Width::B64 };
            (Term::IndirectJump { context, target: self.value(target) }, Vec::new())
        } else {
            self.returns()
        };
        blocks.push(self.close(params, term));
        (Self::place(&layout, blocks), returns)
    }

    fn input(&mut self, function: &Function) -> Input {
        let rng = &mut self.rng;
        Input {
            args: function.params.iter().map(|p| corner(rng, p.width)).collect(),
            registers: REGISTERS.iter().map(|&(reg, w)| (reg, corner(rng, w))).collect(),
            fast: (0..REGION_LEN).map(|_| rng.next_u64() as u8).collect(),
            slow: (0..REGION_LEN).map(|_| rng.next_u64() as u8).collect(),
        }
    }
}
