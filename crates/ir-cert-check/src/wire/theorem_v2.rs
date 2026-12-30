//! Theorem-v2 packet: literal profile, length-prefixed canonical statement,
//! extra expressions, core lexical contexts and proof tables, phase proofs,
//! optional equation proof. Unsigned fields use minimal ULEB32 except fixed
//! LE64 addresses. Every recursive container has statically bounded nesting.
use super::{Bounds, Reader, Writer};
use crate::call::{Abi, Invocation, Site, Summary};
use crate::error::{ErrorLocation, Result};
use crate::induction::{
    ArmDerivation, BlockDerivation, Cell, Conclusion, Environment, Induction, Procedure, Progress,
    Rank, Universal,
};
use crate::machine::{
    Access, Binding, Block, Edge, Image, InputKind, Instruction, InstructionDerivation, Operand,
    Operation, Original, Source, Terminator, Update,
};
use crate::monitor::{Consumption, Point, Reference};
use crate::theorem_v2::{Artifact, Evidence, Goal, PROFILE, Problem};
use crate::{CheckerBudget, DeclId, ErrorKind, ExprId, ProofId, Section};

pub(super) trait Field: Sized {
    fn put(&self, w: &mut Writer) -> Result<()>;
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self>;
}
impl Field for u16 {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.uint(u32::from(*self));
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        r.small()
    }
}
impl Field for u32 {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.uint(*self);
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        r.uint()
    }
}
impl Field for u64 {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.0.extend_from_slice(&self.to_le_bytes());
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        let mut a = [0; 8];
        a.copy_from_slice(r.take(8)?);
        Ok(Self::from_le_bytes(a))
    }
}
impl Field for bool {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.0.push(u8::from(*self));
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        match r.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(r.at().malformed("Boolean tag")),
        }
    }
}
impl Field for ExprId {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.0.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        r.expr()
    }
}
impl Field for DeclId {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.0.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        r.decl()
    }
}
impl Field for ProofId {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.0.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        r.proof()
    }
}
impl<A: Field, B: Field> Field for (A, B) {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.0.put(w)?;
        self.1.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok((A::get(r, b)?, B::get(r, b)?))
    }
}
impl<T: Field> Field for Option<T> {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.is_some().put(w)?;
        if let Some(v) = self {
            v.put(w)?;
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        bool::get(r, b)?.then(|| T::get(r, b)).transpose()
    }
}
impl<T: Field> Field for Vec<T> {
    fn put(&self, w: &mut Writer) -> Result<()> {
        w.count(self.len())?;
        for x in self {
            x.put(w)?;
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        let n = r.count(1)?;
        let mut v = b.reserve(n, r.at())?;
        for _ in 0..n {
            v.push(T::get(r, b)?);
        }
        Ok(v)
    }
}
impl Field for Image {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.base.put(w)?;
        w.count(self.bytes.len())?;
        w.0.extend_from_slice(&self.bytes);
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        let base = u64::get(r, b)?;
        let n = r.count(1)?;
        Ok(Self {
            base,
            bytes: r.blob(n, b)?,
        })
    }
}
impl Field for Goal {
    fn put(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Equation { left, right } => w.fields(0, &[left.0, right.0]),
            Self::Procedure(i) => w.fields(1, &[*i]),
            Self::Simulation { left, right } => w.fields(2, &[*left, *right]),
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        Ok(match r.byte()? {
            0 => Self::Equation {
                left: r.expr()?,
                right: r.expr()?,
            },
            1 => Self::Procedure(r.uint()?),
            2 => Self::Simulation {
                left: r.uint()?,
                right: r.uint()?,
            },
            _ => return Err(r.at().malformed("theorem goal")),
        })
    }
}
impl Field for Progress {
    fn put(&self, w: &mut Writer) -> Result<()> {
        (*self == Self::Matched).put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(if bool::get(r, b)? {
            Self::Matched
        } else {
            Self::Ranked
        })
    }
}
impl Field for Evidence {
    fn put(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Direct => w.0.push(0),
            Self::Core(id) => w.fields(1, &[id.0]),
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(if bool::get(r, b)? {
            Self::Core(r.proof()?)
        } else {
            Self::Direct
        })
    }
}
impl Field for Operand {
    fn put(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Value(id) => w.fields(0, &[*id]),
            Self::Immediate(x) => w.fields(1, &[x.0]),
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(if bool::get(r, b)? {
            Self::Immediate(r.expr()?)
        } else {
            Self::Value(r.uint()?)
        })
    }
}
impl Field for Operation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        use Operation::*;
        match *self {
            Constant(x) => w.fields(0, &[x.0]),
            Word(code) => w.0.extend_from_slice(&[1, code]),
            Extract(lo) => w.fields(2, &[lo.into()]),
            ZeroExtend => w.0.push(3),
            SignExtend => w.0.push(4),
            Select => w.0.push(5),
            NotEqual => w.0.push(6),
            PopCount => w.0.push(7),
            TrailingZeros => w.0.push(19),
            AddCarry => w.0.push(8),
            SubBorrow => w.0.push(9),
            ReadReg(r) => w.fields(10, &[r.into()]),
            WriteReg(r) => w.fields(11, &[r.into()]),
            Load(a) => {
                w.0.push(12);
                a.put(w)?;
            }
            Store(a) => {
                w.0.push(13);
                a.put(w)?;
            }
            Trap(t) => w.fields(14, &[t]),
            Truncate => w.0.push(15),
            ByteSelect => w.0.push(16),
            LaneMap { lane, op } => {
                w.fields(17, &[lane.into()]);
                w.0.push(op);
            }
            ReadInput { id, kind } => {
                w.fields(18, &[id]);
                (kind == InputKind::Host).put(w)?;
            }
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        use Operation::*;
        Ok(match r.byte()? {
            0 => Constant(r.expr()?),
            1 => Word(r.byte()?),
            2 => Extract(r.small()?),
            3 => ZeroExtend,
            4 => SignExtend,
            5 => Select,
            6 => NotEqual,
            7 => PopCount,
            8 => AddCarry,
            9 => SubBorrow,
            10 => ReadReg(r.small()?),
            11 => WriteReg(r.small()?),
            12 => Load(Access::get(r, b)?),
            13 => Store(Access::get(r, b)?),
            14 => Trap(r.uint()?),
            15 => Truncate,
            16 if r.bounds.symbolic => ByteSelect,
            17 if r.bounds.symbolic => LaneMap {
                lane: r.small()?,
                op: r.byte()?,
            },
            18 if r.bounds.symbolic => ReadInput {
                id: r.uint()?,
                kind: if bool::get(r, b)? {
                    InputKind::Host
                } else {
                    InputKind::Undefined
                },
            },
            19 if r.bounds.symbolic => TrailingZeros,
            _ => return Err(r.at().malformed("instruction opcode")),
        })
    }
}
impl Field for Source {
    fn put(&self, w: &mut Writer) -> Result<()> {
        match *self {
            Self::Register(r) => w.fields(0, &[r.into()]),
            Self::Ssa(v) => w.fields(1, &[v]),
            Self::Ghost(g) => w.fields(2, &[g]),
            Self::Literal(x) => w.fields(3, &[x.0]),
        }
        Ok(())
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        Ok(match r.byte()? {
            0 => Self::Register(r.small()?),
            1 => Self::Ssa(r.uint()?),
            2 => Self::Ghost(r.uint()?),
            3 => Self::Literal(r.expr()?),
            _ => return Err(r.at().malformed("ghost source")),
        })
    }
}
impl Field for Terminator {
    fn put(&self, w: &mut Writer) -> Result<()> {
        use Terminator::*;
        match self {
            Jump(e) => {
                w.0.push(0);
                e.put(w)
            }
            Branch { condition, yes, no } => {
                w.0.push(1);
                condition.put(w)?;
                yes.put(w)?;
                no.put(w)
            }
            Return(v) => {
                w.0.push(2);
                v.put(w)
            }
            Transfer { context, target } => {
                w.0.push(3);
                context.put(w)?;
                target.put(w)
            }
            Call {
                context,
                target,
                continuation,
                site,
            } => {
                w.0.push(4);
                context.put(w)?;
                target.put(w)?;
                continuation.put(w)?;
                site.put(w)
            }
            Trap(t) => {
                w.0.push(5);
                t.put(w)
            }
        }
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        use Terminator::*;
        Ok(match r.byte()? {
            0 => Jump(Edge::get(r, b)?),
            1 => Branch {
                condition: Operand::get(r, b)?,
                yes: Edge::get(r, b)?,
                no: Edge::get(r, b)?,
            },
            2 => Return(Vec::get(r, b)?),
            3 => Transfer {
                context: Operand::get(r, b)?,
                target: Operand::get(r, b)?,
            },
            4 => Call {
                context: Operand::get(r, b)?,
                target: Operand::get(r, b)?,
                continuation: Edge::get(r, b)?,
                site: Site::get(r, b)?,
            },
            5 => Trap(r.uint()?),
            _ => return Err(r.at().malformed("terminator")),
        })
    }
}
impl Field for Conclusion {
    fn put(&self, w: &mut Writer) -> Result<()> {
        match self {
            Self::Unreachable(proof) => {
                w.0.push(0);
                proof.put(w)
            }
            Self::Next {
                phase,
                bindings,
                invariant,
                descent,
            } => {
                w.fields(1, &[*phase]);
                bindings.put(w)?;
                invariant.put(w)?;
                descent.put(w)
            }
            Self::Exit(proofs) => {
                w.0.push(2);
                proofs.put(w)
            }
        }
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(match r.byte()? {
            0 => Self::Unreachable(Evidence::get(r, b)?),
            1 => Self::Next {
                phase: r.uint()?,
                bindings: Vec::get(r, b)?,
                invariant: Option::get(r, b)?,
                descent: Option::get(r, b)?,
            },
            2 => Self::Exit(Vec::get(r, b)?),
            _ => return Err(r.at().malformed("arm conclusion")),
        })
    }
}

impl Field for Binding {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.id.put(w)?;
        self.width.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            id: r.uint()?,
            width: r.small()?,
        })
    }
}
impl Field for Edge {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.block.put(w)?;
        self.args.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            block: r.uint()?,
            args: Vec::get(r, b)?,
        })
    }
}
impl Field for Access {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.width.put(w)?;
        self.align.put(w)?;
        self.big_endian.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            width: r.small()?,
            align: r.small()?,
            big_endian: bool::get(r, b)?,
        })
    }
}
impl Field for Instruction {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.op.put(w)?;
        self.args.put(w)?;
        self.results.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            op: Operation::get(r, b)?,
            args: Vec::get(r, b)?,
            results: Vec::get(r, b)?,
        })
    }
}
impl Field for Update {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.ordinal.put(w)?;
        self.slot.put(w)?;
        self.from.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            ordinal: r.small()?,
            slot: r.uint()?,
            from: Source::get(r, b)?,
        })
    }
}
impl Field for Block {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.params.put(w)?;
        self.instructions.put(w)?;
        self.term.put(w)?;
        self.updates.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            params: Vec::get(r, b)?,
            instructions: Vec::get(r, b)?,
            term: Terminator::get(r, b)?,
            updates: Vec::get(r, b)?,
        })
    }
}
impl Field for Original {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.pc.put(w)?;
        self.context.put(w)?;
        self.image.put(w)?;
        self.abi.put(w)?;
        self.parameters.put(w)?;
        self.returns.put(w)?;
        self.blocks.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            pc: u64::get(r, b)?,
            context: r.uint()?,
            image: Option::get(r, b)?,
            abi: Option::get(r, b)?,
            parameters: Vec::get(r, b)?,
            returns: Vec::get(r, b)?,
            blocks: Vec::get(r, b)?,
        })
    }
}
impl Field for Cell {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.address.put(w)?;
        self.read.put(w)?;
        self.write.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            address: u64::get(r, b)?,
            read: bool::get(r, b)?,
            write: bool::get(r, b)?,
        })
    }
}
impl Field for Environment {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.regs.put(w)?;
        self.memory.put(w)?;
        self.ghosts.put(w)?;
        self.ssa.put(w)?;
        self.monitor.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            regs: Vec::get(r, b)?,
            memory: Vec::get(r, b)?,
            ghosts: Vec::get(r, b)?,
            ssa: Vec::get(r, b)?,
            monitor: Option::get(r, b)?,
        })
    }
}
impl Field for Universal {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.base.put(w)?;
        self.bound.put(w)?;
        self.values.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            base: u64::get(r, b)?,
            bound: r.uint()?,
            values: Vec::get(r, b)?,
        })
    }
}
impl Field for Procedure {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.original.put(w)?;
        self.progress.put(w)?;
        self.registers.put(w)?;
        self.cells.put(w)?;
        self.entry.put(w)?;
        self.domain.put(w)?;
        self.imports.put(w)?;
        self.exports.put(w)?;
        self.post_regs.put(w)?;
        self.post_memory.put(w)?;
        self.post_return.put(w)?;
        self.reference.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            original: Original::get(r, b)?,
            progress: Progress::get(r, b)?,
            registers: Vec::get(r, b)?,
            cells: Vec::get(r, b)?,
            entry: Environment::get(r, b)?,
            domain: Option::get(r, b)?,
            imports: r.uint()?,
            exports: Vec::get(r, b)?,
            post_regs: Vec::get(r, b)?,
            post_memory: Vec::get(r, b)?,
            post_return: Vec::get(r, b)?,
            reference: Option::get(r, b)?,
        })
    }
}
impl Field for Rank {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.major.put(w)?;
        self.measure.put(w)?;
        self.minor.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            major: r.uint()?,
            measure: r.expr()?,
            minor: r.uint()?,
        })
    }
}
impl Field for InstructionDerivation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.ordinal.put(w)?;
        self.results.put(w)?;
        self.access.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            ordinal: r.uint()?,
            results: Vec::get(r, b)?,
            access: Vec::get(r, b)?,
        })
    }
}
impl Field for ArmDerivation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.ordinal.put(w)?;
        self.guard.put(w)?;
        self.target.put(w)?;
        self.arguments.put(w)?;
        self.ghosts.put(w)?;
        self.consume.put(w)?;
        self.call.put(w)?;
        self.conclusion.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            ordinal: r.small()?,
            guard: Option::get(r, b)?,
            target: Option::get(r, b)?,
            arguments: Vec::get(r, b)?,
            ghosts: Vec::get(r, b)?,
            consume: Vec::get(r, b)?,
            call: Option::get(r, b)?,
            conclusion: Conclusion::get(r, b)?,
        })
    }
}
impl Field for BlockDerivation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.block.put(w)?;
        self.entry_env.put(w)?;
        self.invariant.put(w)?;
        self.rank.put(w)?;
        self.instructions.put(w)?;
        self.outgoing.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            block: r.uint()?,
            entry_env: Environment::get(r, b)?,
            invariant: Option::get(r, b)?,
            rank: Option::get(r, b)?,
            instructions: Vec::get(r, b)?,
            outgoing: Vec::get(r, b)?,
        })
    }
}
impl Field for Induction {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.seed.put(w)?;
        self.cuts.put(w)?;
        self.phases.put(w)?;
        self.summary.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            seed: Vec::get(r, b)?,
            cuts: Vec::get(r, b)?,
            phases: Vec::get(r, b)?,
            summary: Option::get(r, b)?,
        })
    }
}
impl Field for Abi {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.stack.put(w)?;
        self.alignment.put(w)?;
        self.residue.put(w)?;
        self.arguments.put(w)?;
        self.preserved.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            stack: r.small()?,
            alignment: r.small()?,
            residue: r.small()?,
            arguments: Vec::get(r, b)?,
            preserved: Vec::get(r, b)?,
        })
    }
}
impl Field for Site {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.resume.put(w)?;
        self.dependencies.put(w)?;
        self.imports.put(w)?;
        self.exports.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            resume: u64::get(r, b)?,
            dependencies: Vec::get(r, b)?,
            imports: Vec::get(r, b)?,
            exports: Vec::get(r, b)?,
        })
    }
}
impl Field for Summary {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.registers.put(w)?;
        self.memory.put(w)?;
        self.exports.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            registers: Vec::get(r, b)?,
            memory: Vec::get(r, b)?,
            exports: Vec::get(r, b)?,
        })
    }
}
impl Field for Invocation {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.callee.put(w)?;
        self.context.put(w)?;
        self.actuals.put(w)?;
        self.imports.put(w)?;
        self.bindings.put(w)?;
        self.requires.put(w)?;
        self.post.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            callee: r.uint()?,
            context: r.uint()?,
            actuals: Vec::get(r, b)?,
            imports: Vec::get(r, b)?,
            bindings: Vec::get(r, b)?,
            requires: Option::get(r, b)?,
            post: Summary::get(r, b)?,
        })
    }
}
impl Field for Point {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.cursor.put(w)?;
        self.state.put(w)
    }
    fn get(r: &mut Reader<'_>, _: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            cursor: r.uint()?,
            state: r.expr()?,
        })
    }
}
impl Field for Reference {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.base.put(w)?;
        self.length.put(w)?;
        self.initial.put(w)?;
        self.state.put(w)?;
        self.byte.put(w)?;
        self.step.put(w)?;
        self.observe.put(w)?;
        self.result.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            base: u64::get(r, b)?,
            length: r.uint()?,
            initial: r.expr()?,
            state: r.decl()?,
            byte: r.decl()?,
            step: r.expr()?,
            observe: r.expr()?,
            result: r.small()?,
        })
    }
}
impl Field for Consumption {
    fn put(&self, w: &mut Writer) -> Result<()> {
        self.address.put(w)?;
        self.next.put(w)
    }
    fn get(r: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Self> {
        Ok(Self {
            address: u64::get(r, b)?,
            next: r.expr()?,
        })
    }
}

pub fn encode_problem(p: &Problem) -> Result<Vec<u8>> {
    let mut w = Writer(Vec::new());
    w.section(&p.declarations, Writer::declaration)?;
    w.section(&p.expressions, Writer::expression)?;
    p.subjects.put(&mut w)?;
    p.goal.put(&mut w)?;
    Ok(w.0)
}

pub fn encode(a: &Artifact) -> Result<Vec<u8>> {
    let mut w = Writer(PROFILE.as_bytes().to_vec());
    let statement = encode_problem(&a.problem)?;
    w.count(statement.len())?;
    w.0.extend_from_slice(&statement);
    w.count(a.extension.len())?;
    for e in &a.extension {
        w.expression(e)?;
    }
    w.section(&a.contexts, Writer::context)?;
    w.section(&a.proofs, Writer::step)?;
    a.inductions.put(&mut w)?;
    a.equation.put(&mut w)?;
    Ok(w.0)
}

/// Decode only. No theorem authority follows from parsing the packet.
pub fn decode(bytes: &[u8], budget: &mut CheckerBudget) -> Result<Artifact> {
    packet(None, bytes, budget)
}
pub(crate) fn decode_expected(
    expected: &[u8],
    bytes: &[u8],
    budget: &mut CheckerBudget,
) -> Result<Artifact> {
    packet(Some(expected), bytes, budget)
}
fn packet(expected: Option<&[u8]>, bytes: &[u8], b: &mut CheckerBudget) -> Result<Artifact> {
    let at = ErrorLocation::new(Section::Header);
    b.input(bytes.len(), at)?;
    let mut r = Reader {
        remaining: bytes,
        end: bytes.len(),
        location: at,
        bounds: Bounds::default(),
    };
    if r.take(PROFILE.len())? != PROFILE.as_bytes() {
        return Err(at.malformed("not a theorem-v2 proof"));
    }
    let n = r.count(1)?;
    let body = r.take(n)?;
    if expected.is_some_and(|x| x != body) {
        return Err(ErrorLocation::new(Section::Statement).error(
            ErrorKind::ExpectedMismatch,
            "original IR or requested theorem differs",
        ));
    }
    let mut s = Reader {
        remaining: body,
        end: bytes.len() - r.remaining.len(),
        location: ErrorLocation::new(Section::Statement),
        bounds: Bounds::default(),
    };
    let problem = read_problem(&mut s, b)?;
    s.finish()?;
    r.bounds = s.bounds;
    read_proof(problem, r, b, None)
}

pub(super) fn read_problem(s: &mut Reader<'_>, b: &mut CheckerBudget) -> Result<Problem> {
    let declarations = s.section(
        Section::Declarations,
        b.limits.max_declarations,
        b,
        Reader::declaration,
    )?;
    s.bounds.declarations = declarations.len();
    let expressions = s.section(
        Section::Expressions,
        b.limits.max_expressions,
        b,
        Reader::expression,
    )?;
    s.bounds.expressions = expressions.len();
    Ok(Problem {
        declarations,
        expressions,
        subjects: Vec::get(s, b)?,
        goal: Goal::get(s, b)?,
    })
}

pub(super) fn read_proof(
    problem: Problem,
    mut r: Reader<'_>,
    b: &mut CheckerBudget,
    symbolic: Option<&mut super::theorem_v3::ProofTables>,
) -> Result<Artifact> {
    let n = r.count(3)?;
    if n > b.limits.max_expressions - r.bounds.expressions
        || n > u32::MAX as usize - r.bounds.expressions
    {
        return Err(r.at().exceeded("expression extension"));
    }
    let mut extension = b.reserve(n, r.at())?;
    for _ in 0..n {
        extension.push(r.expression(b)?);
        r.bounds.expressions += 1;
    }
    let contexts = r.section(Section::Contexts, b.limits.max_contexts, b, Reader::context)?;
    r.bounds.contexts = contexts.len();
    let step = if symbolic.is_some() {
        Reader::symbolic_step
    } else {
        Reader::finite_step
    };
    let proofs = r.section(Section::Proofs, b.limits.max_proofs, b, step)?;
    r.bounds.proofs = proofs.len();
    r.location = ErrorLocation::new(Section::Statement);
    if let Some(out) = symbolic {
        *out = Field::get(&mut r, b)?;
    }
    let inductions = Vec::get(&mut r, b)?;
    let equation = Option::get(&mut r, b)?;
    r.finish()?;
    Ok(Artifact {
        problem,
        extension,
        contexts,
        proofs,
        inductions,
        equation,
    })
}
