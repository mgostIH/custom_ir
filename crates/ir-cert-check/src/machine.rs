//! Original SSA semantics. A block proof is shared by every incoming edge.
//! No symbolic ghost, proof declaration or post-state is an IR operand.
use crate::error::Result;
use crate::induction::{BlockDerivation, Conclusion, Environment, Induction, Procedure, Sequent};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Op, Ownership};

mod expansion;
pub use expansion::{Builder, Expansion};

/// Symbolic RAM is the single memory slot of every phase. The entry slot is
/// the immutable snapshot. The final array observation, if present, follows
/// register observations in the exit evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Ram {
    pub slices: Vec<Slice>,
    pub post: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slice {
    pub base: ExprId,
    /// Logical byte length, BV64 or BV65.
    pub length: ExprId,
    pub read: bool,
    pub write: bool,
}

/// An ordered stream of (input ID, immutable response), excluding undefined
/// values. Only standalone procedures can consume a stream: call summaries
/// do not thread a cursor and `Goal::Simulation` does not couple host events.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct MachineContract {
    pub ram: Option<Ram>,
    pub responses: Vec<(u32, ExprId)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InputKind {
    Undefined,
    Host,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Coverage {
    /// Sufficient only. Failure must not be used to infer a fault.
    Single,
    /// Exact permitted union, one obligation per address lane.
    Union,
    /// Entry geometry, before any transfers. Required exactly when at least
    /// one slice base or length is not a literal.
    Layout,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FaultProof {
    pub coverage: Coverage,
    pub safe: ExprId,
    pub evidence: Evidence,
}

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
    /// Number of low zero bits; all zero yields the input width.
    /// Symbolic machine profile only (wire opcode 19).
    TrailingZeros,
    AddCarry,
    SubBorrow,
    ByteSelect,
    /// Core binary word tag, or 31/32 for rotate left/right.
    LaneMap {
        lane: u16,
        op: u8,
    },
    ReadInput {
        id: u32,
        kind: InputKind,
    },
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
    /// Finite: byte witnesses in address order. Symbolic: a store's single
    /// resulting RAM term; loads have just the normal word result.
    pub access: Vec<ExprId>,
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

impl<'a> Kernel<'a> {
    pub(crate) fn ram(&self) -> Option<&'a Ram> {
        self.contract?.ram.as_ref()
    }

    pub(crate) fn check_ram(&self, x: ExprId) -> Result<()> {
        if self.expr(x)?.sort != expansion::ram_sort() {
            return Err(self.at.invalid("expected Array(BV64,BV8)"));
        }
        Ok(())
    }

    pub(crate) fn check_machine(&mut self, p: &Procedure) -> Result<()> {
        let Some(contract) = self.contract else {
            return Ok(());
        };
        if !contract.responses.is_empty() {
            self.budget.charge(p.original.blocks.len(), self.at)?;
            if p.original.abi.is_some()
                || p.reference.is_some()
                || self.spec().is_some_and(|c| c.stream.is_some())
                || p.original
                    .blocks
                    .iter()
                    .any(|b| matches!(b.term, Terminator::Call { .. }))
            {
                return Err(self
                    .at
                    .invalid("host responses require a standalone procedure"));
            }
        }
        self.budget.charge(contract.responses.len(), self.at)?;
        for &(_, x) in &contract.responses {
            self.input(x)?;
            self.width(x)?;
        }
        if let Some(ram) = &contract.ram {
            if !p.cells.is_empty()
                || !p.post_memory.is_empty()
                || p.reference.is_some()
                || (p.original.abi.is_some() && self.spec().is_none())
            {
                return Err(self.at.invalid("mixed finite and array RAM contracts"));
            }
            self.check_layout(&ram.slices, p.domain)?;
            if let Some(post) = ram.post {
                self.input(post)?;
                self.check_ram(post)?;
            }
        }
        Ok(())
    }

    fn check_layout(&mut self, slices: &[Slice], domain: Option<ExprId>) -> Result<()> {
        self.budget.charge(slices.len(), self.at)?;
        let mut symbolic = false;
        for &Slice { base, length, .. } in slices {
            self.input(base)?;
            self.input(length)?;
            if self.width(base)? != 64 || !matches!(self.width(length)?, 64 | 65) {
                return Err(self.at.invalid("RAM slice width"));
            }
            let (Op::Bits(_), Op::Bits(len)) = (&self.expr(base)?.op, &self.expr(length)?.op)
            else {
                symbolic = true;
                continue;
            };
            // A length >= 2^64 cannot fit in one canonical half. For an
            // empty slice the base itself still has to be canonical.
            let start = self.number(base, 64)?;
            let bytes = len.little_endian();
            let mut low = [0; 8];
            low.copy_from_slice(&bytes[..8]);
            let delta = u64::from_le_bytes(low).saturating_sub(1);
            if bytes.get(8).is_some_and(|&high| high != 0)
                || !canonical(start)
                || start
                    .checked_add(delta)
                    .is_none_or(|end| start >> 47 != end >> 47)
            {
                return Err(self.at.invalid("invalid RAM slice geometry"));
            }
        }
        if symbolic {
            // The seed establishes inhabitation only, not universal safety.
            // Neither phase invariants nor facts learned later are in scope.
            let Some((proof, rest)) = self.faults.split_first() else {
                return Err(self.at.invalid("missing RAM layout proof"));
            };
            if proof.coverage != Coverage::Layout {
                return Err(self
                    .at
                    .invalid("expected RAM layout proof before transfers"));
            }
            self.faults = rest;
            let built = expansion::Builder::new(&self.core.expressions, self.budget, self.at)
                .layout(slices)?;
            built.check(self, &[], Some(proof.safe))?;
            self.check_safety(*proof, domain.as_slice())?;
        }
        Ok(())
    }

    fn check_safety(&mut self, proof: FaultProof, facts: &[ExprId]) -> Result<()> {
        if proof.evidence == Evidence::Direct && !facts.contains(&proof.safe) {
            if self.evaluate(proof.safe, &[])?.little_endian() != [1] {
                return Err(self.at.invalid("false RAM safety obligation"));
            }
            Ok(())
        } else {
            self.establish(proof.safe, proof.evidence, facts)
        }
    }

    // A phase is a universally quantified step. Each choice is disjoint from
    // the incoming sequent, even on a back edge. Its value can cross an edge
    // only as a checked substitution for the next phase's state.
    fn undefined_choice(&mut self, x: ExprId, phase: &BlockDerivation) -> Result<DeclId> {
        let Op::Var(d) = self.expr(x)?.op else {
            return Err(self.at.invalid("undefined input must be a fresh variable"));
        };
        if self.events.is_empty() {
            self.events = self
                .budget
                .filled(self.core.declarations.len(), false, self.at)?;
        }
        if self
            .core
            .declarations
            .get(d.0 as usize)
            .is_none_or(|decl| decl.ownership != Ownership::Auxiliary)
            || std::mem::replace(&mut self.events[d.0 as usize], true)
        {
            return Err(self.at.invalid("reused undefined input"));
        }
        let mut live = self
            .budget
            .filled(self.core.expressions.len(), false, self.at)?;
        for root in phase
            .entry_env
            .slots()
            .chain(phase.invariant)
            .chain(phase.rank.map(|r| r.measure))
        {
            live[root.0 as usize] = true;
        }
        for (i, node) in self.core.expressions.iter().enumerate().rev() {
            if live[i] {
                if node.op == Op::Var(d) {
                    return Err(self.at.invalid("undefined input in phase prestate"));
                }
                self.budget.charge(node.args.len(), self.at)?;
                for child in &node.args {
                    live[child.0 as usize] = true;
                }
            }
        }
        Ok(d)
    }

    // Edge propagation, not proof table order: joins must agree, and an
    // input-consuming cycle cannot reuse a finite stream on the next visit.
    pub(crate) fn host_cursors(&mut self, p: &Procedure, d: &Induction) -> Result<Vec<usize>> {
        let Some(contract) = self.contract.filter(|m| !m.responses.is_empty()) else {
            return Ok(Vec::new());
        };
        let mut offsets = self.budget.filled(d.phases.len(), usize::MAX, self.at)?;
        let mut pending = self.budget.reserve(d.phases.len(), self.at)?;
        offsets[0] = 0;
        pending.push(0usize);
        while let Some(i) = pending.pop() {
            let phase = &d.phases[i];
            let block = &p.original.blocks[phase.block as usize];
            self.budget
                .charge(block.instructions.len() + phase.outgoing.len(), self.at)?;
            let count = block
                .instructions
                .iter()
                .filter(|inst| {
                    matches!(
                        inst.op,
                        Operation::ReadInput {
                            kind: InputKind::Host,
                            ..
                        }
                    )
                })
                .count();
            let end = offsets[i]
                .checked_add(count)
                .filter(|&n| n <= contract.responses.len())
                .ok_or_else(|| self.at.invalid("host response stream exhausted"))?;
            for arm in &phase.outgoing {
                match arm.conclusion {
                    Conclusion::Next { phase, .. } => {
                        let j = phase as usize;
                        if offsets[j] == usize::MAX {
                            offsets[j] = end;
                            pending.push(j);
                        } else if offsets[j] != end {
                            return Err(self.at.invalid("inconsistent host response order"));
                        }
                    }
                    Conclusion::Exit(_) if end != contract.responses.len() => {
                        return Err(self.at.invalid("unused host responses"));
                    }
                    Conclusion::Exit(_) | Conclusion::Unreachable(_) => (),
                }
            }
        }
        Ok(offsets)
    }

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
    fn pure(&mut self, op: Operation, args: &[ExprId], results: &[ExprId]) -> Result<bool> {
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
        if self.symbolic
            && (matches!(op, ByteSelect | LaneMap { .. } | TrailingZeros)
                || (matches!(op, AddCarry | SubBorrow | Select | NotEqual | PopCount)
                    && !matches!(self.expr(out)?.op, Op::Bits(_))))
        {
            let built = expansion::Builder::new(&self.core.expressions, self.budget, self.at)
                .scalar(op, args)?;
            built.check(self, results, None)?;
            return Ok(true);
        }
        if matches!(op, AddCarry | SubBorrow) {
            if args.len() != 3
                || results.len() != 3
                || (!self.symbolic && w > 128)
                || width(0)? != w
                || width(1)? != w
                || width(2)? != 1
            {
                return Ok(false);
            }
            expansion::carry_width(w, self.at)?;
            let (a, b, c) = (val(0)?, val(1)?, val(2)?);
            let bytes = self.budget.filled(a.little_endian().len(), 0, self.at)?;
            let (v, carry, overflow) =
                crate::scalar::add(a, b, c.little_endian() == [1], op == SubBorrow, bytes)?;
            return Ok(self.literal(out)? == &v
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
            Word(_)
            | Constant(_)
            | AddCarry
            | SubBorrow
            | TrailingZeros
            | ByteSelect
            | LaneMap { .. }
            | ReadInput { .. }
            | Load(_)
            | Store(_)
            | ReadReg(_)
            | WriteReg(_)
            | Trap(_) => false,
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
                    Constant(_)
                    | Select
                    | PopCount
                    | TrailingZeros
                    | NotEqual
                    | AddCarry
                    | SubBorrow
                    | ByteSelect
                    | LaneMap { .. }
                    | ReadInput { .. }
                    | Load(_)
                    | Store(_)
                    | ReadReg(_)
                    | WriteReg(_)
                    | Trap(_) => false,
                });
        }
        if !self.symbolic && (n > 128 || w > 128) {
            return Err(self.at.invalid("unsupported concrete width"));
        }
        let a = val(0)?;
        if op == Select {
            let selected = val(if a.little_endian() == [1] { 1 } else { 2 })?;
            self.budget
                .charge(selected.little_endian().len(), self.at)?;
            return Ok(self.literal(out)? == selected);
        }
        let b = if args.len() > 1 { val(1)? } else { a };
        Ok(self.literal(out)? == &crate::scalar::compute(op, w, a, b, self.budget, self.at)?)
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
        phase: &BlockDerivation,
        mut cursor: usize,
        seq: &mut Sequent<'_>,
    ) -> Result<()> {
        let steps = &phase.instructions;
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
                (ReadInput { id, kind }, [], [x]) if self.symbolic => match kind {
                    InputKind::Host => {
                        let expected = self.contract.and_then(|m| m.responses.get(cursor));
                        cursor += 1;
                        expected == Some(&(id, *x))
                    }
                    InputKind::Undefined => {
                        let choice = self.undefined_choice(*x, phase)?;
                        self.budget.push(&mut seq.visible, choice, self.at)?;
                        true
                    }
                },
                (Load(access), [_], [_]) | (Store(access), [_, _], []) if self.ram().is_some() => {
                    let write = matches!(inst.op, Store(_));
                    let ram = self.ram().expect("checked RAM");
                    let Some((proof, rest)) = self.faults.split_first() else {
                        return Err(self.at.invalid("missing transfer safety evidence"));
                    };
                    self.faults = rest;
                    let built =
                        expansion::Builder::new(&self.core.expressions, self.budget, self.at)
                            .transfer(access, env.memory[0], args, &ram.slices, proof.coverage)?;
                    if !write && !step.access.is_empty() {
                        return Err(self.at.invalid("spurious load effect"));
                    }
                    built.check(
                        self,
                        if write { &step.access } else { results },
                        Some(proof.safe),
                    )?;
                    self.check_safety(*proof, &seq.facts)?;
                    if write {
                        env.memory[0] = step.access[0];
                    }
                    true
                }
                (Load(access), [address], [x]) | (Store(access), [address, x], []) => {
                    let write = matches!(inst.op, Store(_));
                    let width = self.width(*address)?;
                    let base = self.number(*address, width)?;
                    let bytes = usize::from(access.width / 8);
                    if bytes == 0
                        || (!self.symbolic && bytes > 16)
                        || !access.width.is_multiple_of(8)
                        || self.width(*x)? != access.width
                        || step.access.len() != bytes
                        || !access.align.is_power_of_two()
                        || !base.is_multiple_of(u64::from(access.align))
                        || base
                            .checked_add((bytes - 1) as u64)
                            .is_none_or(|end| end > u64::MAX >> (64 - width))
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
                            self.literal(byte)?.little_endian()[0]
                                == self.literal(*x)?.little_endian()[index]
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
