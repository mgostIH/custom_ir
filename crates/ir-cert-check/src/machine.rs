//! Original SSA semantics. A block proof is shared by every incoming edge.
//! No symbolic ghost, proof declaration or post-state is an IR operand.
use crate::error::Result;
use crate::induction::{Environment, Procedure};
use crate::theorem_v2::Kernel;
use crate::{ExprId, Op};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Image {
    pub base: u64,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Original {
    pub pc: u64,
    pub context: u32,
    pub image: Option<Image>,
    pub abi: Option<crate::call::Abi>,
    pub parameters: Vec<Binding>,
    pub returns: Vec<u16>,
    pub blocks: Vec<Block>,
}

impl Original {
    /// Compare the executable SSA in the common statement arena. Ghost
    /// updates and a site's choice of contracts are theorem annotations;
    /// the machine continuation and its return address are not.
    pub(crate) fn same_body(&self, other: &Self, k: &mut Kernel<'_>) -> Result<bool> {
        if self.abi != other.abi
            || self.parameters != other.parameters
            || self.returns != other.returns
            || self.blocks.len() != other.blocks.len()
        {
            return Ok(false);
        }
        for (a, b) in self.blocks.iter().zip(&other.blocks) {
            if a.params != b.params
                || a.instructions.len() != b.instructions.len()
                || !a.term.same_control(&b.term, k)?
            {
                return Ok(false);
            }
            for (x, y) in a.instructions.iter().zip(&b.instructions) {
                if x.results != y.results || !k.same_operands(&x.args, &y.args)? {
                    return Ok(false);
                }
                if let (Operation::Constant(i), Operation::Constant(j)) = (x.op, y.op) {
                    if !k.same_immediate(i, j)? {
                        return Ok(false);
                    }
                } else if x.op != y.op {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

impl Kernel<'_> {
    // IDs of literals are just arena references. Charge the bytes on each
    // comparison: one wide literal can be referenced by many instructions.
    fn same_immediate(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        let (Op::Bits(x), Op::Bits(y)) = (&self.expr(a)?.op, &self.expr(b)?.op) else {
            return Ok(false);
        };
        self.budget.charge(x.little_endian().len(), self.at)?;
        Ok(x == y)
    }

    fn same_operand(&mut self, a: Operand, b: Operand) -> Result<bool> {
        if let (Operand::Immediate(x), Operand::Immediate(y)) = (a, b) {
            self.same_immediate(x, y)
        } else {
            Ok(a == b)
        }
    }

    fn same_operands(&mut self, a: &[Operand], b: &[Operand]) -> Result<bool> {
        if a.len() != b.len() {
            return Ok(false);
        }
        for (&x, &y) in a.iter().zip(b) {
            if !self.same_operand(x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The lifted profile uses sign-extended 48-bit virtual addresses.
pub(crate) fn canonical(x: u64) -> bool {
    ((x << 16) as i64 >> 16) as u64 == x
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Binding {
    pub id: u32,
    pub width: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operand {
    Value(u32),
    Immediate(ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Edge {
    pub block: u32,
    pub args: Vec<Operand>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Terminator {
    Jump(Edge),
    Branch {
        condition: Operand,
        yes: Edge,
        no: Edge,
    },
    Return(Vec<Operand>),
    Transfer {
        context: Operand,
        target: Operand,
    },
    Call {
        context: Operand,
        target: Operand,
        continuation: Edge,
        site: crate::call::Site,
    },
    Trap(u32),
}

impl Terminator {
    fn same_control(&self, other: &Self, k: &mut Kernel<'_>) -> Result<bool> {
        let same_head = match self {
            Self::Jump(_) => matches!(other, Self::Jump(_)),
            Self::Branch { condition, .. } => matches!(other, Self::Branch { condition: c, .. }
                if k.same_operand(*condition, *c)?),
            Self::Return(values) => matches!(other, Self::Return(v) if k.same_operands(values, v)?),
            Self::Transfer { context, target } => {
                matches!(other, Self::Transfer {context: c, target: t}
                if k.same_operand(*context, *c)? && k.same_operand(*target, *t)?)
            }
            Self::Call {
                context,
                target,
                site,
                ..
            } => matches!(other, Self::Call {context: c, target: t, site: s, ..}
                if site.resume == s.resume && k.same_operand(*context, *c)? && k.same_operand(*target, *t)?),
            Self::Trap(reason) => matches!(other, Self::Trap(r) if reason == r),
        };
        if !same_head {
            return Ok(false);
        }
        // Equal terminator variants have the same number and order of arms.
        for (a, b) in self.edges().zip(other.edges()) {
            if a.block != b.block || !k.same_operands(&a.args, &b.args)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn edges(&self) -> impl Iterator<Item = &Edge> {
        match self {
            Self::Jump(e)
            | Self::Call {
                continuation: e, ..
            } => [Some(e), None],
            Self::Branch { yes, no, .. } => [Some(yes), Some(no)],
            Self::Return(_) | Self::Transfer { .. } | Self::Trap(_) => [None, None],
        }
        .into_iter()
        .flatten()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Access {
    pub width: u16,
    pub align: u16,
    pub big_endian: bool,
}

/// The pure opcode numbers are the raw core tags 11..=30 (including
/// comparison tags 26..=29); 9 is equality. Extension/extraction use the
/// externally supplied result width, not one inferred from the proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    Constant(ExprId),
    Word(u8),
    Extract(u16),
    Truncate,
    ZeroExtend,
    SignExtend,
    Select,
    NotEqual,
    PopCount,
    AddCarry,
    SubBorrow,
    ReadReg(u16),
    WriteReg(u16),
    Load(Access),
    Store(Access),
    Trap(u32),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Instruction {
    pub op: Operation,
    pub args: Vec<Operand>,
    pub results: Vec<Binding>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Source {
    Register(u16),
    Ssa(u32),
    Ghost(u32),
    Literal(ExprId),
}

/// On the selected edge, read `from` in the frozen block-entry environment
/// (`before`), never from instruction results, successor bindings or other
/// updates. Install the value in the outgoing state alongside the machine
/// effects (`after`). A call export must use a distinct destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Update {
    pub ordinal: u16,
    pub slot: u32,
    pub from: Source,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Block {
    pub params: Vec<Binding>,
    pub instructions: Vec<Instruction>,
    pub term: Terminator,
    pub updates: Vec<Update>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InstructionDerivation {
    pub ordinal: u32,
    pub results: Vec<ExprId>,
    /// Address order, regardless of the machine endianness. Each access,
    /// including a store later undone, must have exactly its byte witnesses.
    pub access: Vec<ExprId>,
}

pub(crate) fn mask(w: u16) -> u128 {
    u128::MAX >> (128 - w)
}
fn signed(x: u128, w: u16) -> i128 {
    ((x << (128 - w)) as i128) >> (128 - w)
}

pub(crate) fn concrete(op: u8, w: u16, a: u128, b: u128) -> Option<u128> {
    let n = b.min(128) as u32;
    let value = match op {
        9 => u128::from(a == b),
        11 => !a,
        12 => a.wrapping_neg(),
        13 => a & b,
        14 => a | b,
        15 => a ^ b,
        16 => a.wrapping_add(b),
        17 => a.wrapping_sub(b),
        18 => a.wrapping_mul(b),
        19 => a.checked_div(b).unwrap_or(u128::MAX),
        20 => a.checked_rem(b).unwrap_or(a),
        21 => {
            let x = signed(a, w);
            if b == 0 {
                if x < 0 { 1 } else { u128::MAX }
            } else {
                x.wrapping_div(signed(b, w)) as u128
            }
        }
        22 => {
            if b == 0 {
                a
            } else {
                signed(a, w).wrapping_rem(signed(b, w)) as u128
            }
        }
        23 => a.checked_shl(n).unwrap_or(0),
        24 => a.checked_shr(n).unwrap_or(0),
        25 => (signed(a, w) >> n.min(127)) as u128,
        26 => u128::from(a < b),
        27 => u128::from(a <= b),
        28 => u128::from(signed(a, w) < signed(b, w)),
        29 => u128::from(signed(a, w) <= signed(b, w)),
        _ => return None,
    };
    Some(value & mask(w))
}

pub(crate) fn word_tag(op: &Op) -> Option<u8> {
    use Op::*;
    match op {
        Eq => Some(9),
        BvNot => Some(11),
        Neg => Some(12),
        BvAnd => Some(13),
        BvOr => Some(14),
        BvXor => Some(15),
        Add => Some(16),
        Sub => Some(17),
        Mul => Some(18),
        Udiv => Some(19),
        Urem => Some(20),
        Sdiv => Some(21),
        Srem => Some(22),
        Shl => Some(23),
        Lshr => Some(24),
        Ashr => Some(25),
        Ult => Some(26),
        Ule => Some(27),
        Slt => Some(28),
        Sle => Some(29),
        Concat => Some(30),
        Bool(_)
        | Bits(_)
        | Var(_)
        | Not
        | And
        | Or
        | Xor
        | Implies
        | Ite
        | Extract { .. }
        | ZeroExtend(_)
        | SignExtend(_)
        | Select
        | Store
        | ConstArray => None,
    }
}

impl Kernel<'_> {
    pub(crate) fn reg(&self, p: &Procedure, reg: u16) -> Result<usize> {
        p.registers
            .binary_search(&reg)
            .map_err(|_| self.at.invalid("unbound register"))
    }
    pub(crate) fn cell(&self, p: &Procedure, address: u64) -> Result<usize> {
        p.cells
            .binary_search_by_key(&address, |x| x.address)
            .map_err(|_| self.at.invalid("unmapped byte"))
    }
    pub(crate) fn operand(&self, env: &Environment, op: Operand) -> Result<ExprId> {
        match op {
            Operand::Value(id) => env
                .ssa
                .binary_search_by_key(&id, |x| x.0)
                .map(|i| env.ssa[i].1)
                .map_err(|_| self.at.invalid("unbound incoming SSA value")),
            Operand::Immediate(x) => {
                self.input(x)?;
                if !matches!(self.expr(x)?.op, Op::Bits(_)) {
                    return Err(self.at.invalid("nonliteral immediate"));
                }
                Ok(x)
            }
        }
    }
    fn pure(&self, op: Operation, args: &[ExprId], results: &[ExprId]) -> Result<bool> {
        use Operation::*;
        let Some(&out) = results.first() else {
            return Ok(false);
        };
        let w = self.width(out)?;
        let width = |i: usize| {
            args.get(i)
                .ok_or_else(|| self.at.invalid("missing operand"))
                .and_then(|&x| self.width(x))
        };
        let val = |i: usize| {
            args.get(i)
                .ok_or_else(|| self.at.invalid("missing operand"))
                .and_then(|&x| self.literal(x))
        };
        if matches!(op, AddCarry | SubBorrow) {
            if args.len() != 3
                || results.len() != 3
                || w > 128
                || width(0)? != w
                || width(1)? != w
                || width(2)? != 1
            {
                return Ok(false);
            }
            let (a, b, c) = (val(0)?, val(1)?, val(2)?);
            let sub = op == SubBorrow;
            let (v, carry) = if sub {
                (
                    a.wrapping_sub(b).wrapping_sub(c) & mask(w),
                    a < b || (a == b && c != 0),
                )
            } else {
                let m = mask(w) - a;
                (
                    a.wrapping_add(b).wrapping_add(c) & mask(w),
                    b > m || (b == m && c != 0),
                )
            };
            let overflow = ((a ^ (if sub { !b } else { b })) & (1 << (w - 1)) == 0)
                && ((a ^ v) >> (w - 1) != 0);
            return Ok(self.literal(out)? == v
                && self.number(results[1], 1)? == u64::from(carry)
                && self.number(results[2], 1)? == u64::from(overflow));
        }
        if results.len() != 1 {
            return Ok(false);
        }
        let result = self.expr(out)?;
        if let Constant(x) = op {
            return Ok(args.is_empty()
                && self.same(
                    self.operand(&Environment::default(), Operand::Immediate(x))?,
                    out,
                )?);
        }
        let n = width(0)?;
        let valid = match op {
            Word(11 | 12) | PopCount => args.len() == 1 && w == n,
            Word(9 | 26..=29) | NotEqual => args.len() == 2 && width(1)? == n && w == 1,
            Word(13..=25) => args.len() == 2 && width(1)? == n && w == n,
            Word(30) => args.len() == 2 && n.checked_add(width(1)?) == Some(w),
            Extract(lo) => args.len() == 1 && lo.checked_add(w).is_some_and(|end| end <= n),
            Truncate => args.len() == 1 && w <= n,
            ZeroExtend | SignExtend => args.len() == 1 && n <= w,
            Select => args.len() == 3 && n == 1 && width(1)? == w && width(2)? == w,
            Word(_) | Constant(_) | AddCarry | SubBorrow | Load(_) | Store(_) | ReadReg(_)
            | WriteReg(_) | Trap(_) => false,
        };
        if !valid {
            return Ok(false);
        }
        if !matches!(result.op, Op::Bits(_)) {
            if let Word(code @ (9 | 26..=29)) = op
                && result.op == Op::Ite
            {
                let guard = self.expr(result.args[0])?;
                return Ok(word_tag(&guard.op) == Some(code)
                    && guard.args == args
                    && self.number(result.args[1], 1)? == 1
                    && self.number(result.args[2], 1)? == 0);
            }
            return Ok(result.args == args
                && match op {
                    Word(code) => word_tag(&result.op) == Some(code),
                    Extract(low) => {
                        result.op
                            == Op::Extract {
                                low,
                                high: low + (w - 1),
                            }
                    }
                    Truncate => {
                        result.op
                            == Op::Extract {
                                low: 0,
                                high: w - 1,
                            }
                    }
                    ZeroExtend => result.op == Op::ZeroExtend(w - n),
                    SignExtend => result.op == Op::SignExtend(w - n),
                    Constant(_) | Select | PopCount | NotEqual | AddCarry | SubBorrow | Load(_)
                    | Store(_) | ReadReg(_) | WriteReg(_) | Trap(_) => false,
                });
        }
        if n > 128 || w > 128 {
            return Err(self.at.invalid("unsupported concrete width"));
        }
        let a = val(0)?;
        let v = match op {
            Word(30) => (a << width(1)?) | val(1)?,
            Word(code) => concrete(code, n, a, if args.len() == 1 { 0 } else { val(1)? })
                .ok_or_else(|| self.at.invalid("unsupported word operation"))?,
            PopCount => u128::from(a.count_ones()),
            NotEqual => u128::from(a != val(1)?),
            Extract(lo) => a >> lo,
            Truncate | ZeroExtend => a,
            SignExtend => signed(a, n) as u128,
            Select => val(if a == 1 { 1 } else { 2 })?,
            Constant(_) | AddCarry | SubBorrow | Load(_) | Store(_) | ReadReg(_) | WriteReg(_)
            | Trap(_) => return Ok(false),
        };
        Ok(self.literal(out)? == v & mask(w))
    }

    pub(crate) fn bind(&mut self, env: &mut Environment, b: Binding, x: ExprId) -> Result<()> {
        if self.width(x)? != b.width {
            return Err(self.at.invalid("SSA result width"));
        }
        match env.ssa.binary_search_by_key(&b.id, |x| x.0) {
            Ok(i) => env.ssa[i].1 = x,
            Err(i) => {
                self.budget.charge(env.ssa.len() - i, self.at)?;
                self.budget.push(&mut env.ssa, (b.id, x), self.at)?;
                env.ssa[i..].rotate_right(1);
            }
        }
        Ok(())
    }

    pub(crate) fn execute(
        &mut self,
        p: &Procedure,
        env: &mut Environment,
        block: &Block,
        steps: &[InstructionDerivation],
    ) -> Result<()> {
        if steps.len() != block.instructions.len() {
            return Err(self.at.invalid("missing original instruction"));
        }
        for (i, (inst, step)) in block.instructions.iter().zip(steps).enumerate() {
            self.budget.charge(32, self.at)?;
            if step.ordinal as usize != i
                || step.results.len() != inst.results.len()
                || inst.args.len() > 3
                || inst.results.len() > 3
            {
                return Err(self.at.invalid("instruction order or arity"));
            }
            let mut args = [ExprId(0); 3];
            for (dst, &arg) in args.iter_mut().zip(&inst.args) {
                *dst = self.operand(env, arg)?;
            }
            let args = &args[..inst.args.len()];
            let results = step.results.as_slice();
            use Operation::*;
            if !matches!(inst.op, Load(_) | Store(_)) && !step.access.is_empty() {
                return Err(self.at.invalid("spurious memory operation"));
            }
            let valid = match (inst.op, args, results) {
                (ReadReg(r), [], [x]) => self.same(env.regs[self.reg(p, r)?], *x)?,
                (WriteReg(r), [x], []) => {
                    let slot = &mut env.regs[self.reg(p, r)?];
                    if self.width(*slot)? != self.width(*x)? {
                        return Err(self.at.invalid("register width"));
                    }
                    *slot = *x;
                    true
                }
                (Load(access), [address], [x]) | (Store(access), [address, x], []) => {
                    let write = matches!(inst.op, Store(_));
                    let width = self.width(*address)?;
                    let base = self.number(*address, width)?;
                    let bytes = usize::from(access.width / 8);
                    if bytes == 0
                        || bytes > 16
                        || !access.width.is_multiple_of(8)
                        || self.width(*x)? != access.width
                        || step.access.len() != bytes
                        || !access.align.is_power_of_two()
                        || !base.is_multiple_of(u64::from(access.align))
                        || u128::from(base) + (bytes - 1) as u128 > mask(width)
                    {
                        return Err(self
                            .at
                            .invalid("access width, alignment, wrap or missing lanes"));
                    }
                    self.budget.charge(bytes * 32, self.at)?;
                    for (lane, &byte) in step.access.iter().enumerate() {
                        let address = base + lane as u64;
                        let offset = self.cell(p, address)?;
                        let cell = p.cells[offset];
                        if (write && !cell.write)
                            || (!write && !cell.read)
                            || self.width(byte)? != 8
                        {
                            return Err(self.at.invalid("access outside footprint"));
                        }
                        let index = if access.big_endian {
                            bytes - 1 - lane
                        } else {
                            lane
                        };
                        if !(if bytes == 1 {
                            self.same(byte, *x)?
                        } else {
                            self.literal(byte)? == (self.literal(*x)? >> (8 * index)) & 255
                        }) {
                            return Err(self.at.invalid("wrong byte lane"));
                        }
                        if write {
                            env.memory[offset] = byte;
                        } else if !self.same(env.memory[offset], byte)? {
                            return Err(self.at.invalid("stale RAM read"));
                        }
                    }
                    true
                }
                (op, _, _) => self.pure(op, args, results)?,
            };
            if !valid {
                return Err(self.at.invalid("instruction result or effect"));
            }
            for (&b, &x) in inst.results.iter().zip(results) {
                self.bind(env, b, x)?;
            }
        }
        Ok(())
    }
}
