//! Translate the verified pre-optimization body, including every arm. Never
//! consult the optimization log, live evaluator or a sampled execution.
use super::*;
use ir_core::ast as a;
use k::call::{Abi, Site};
use m::{Operation as O, Terminator as T};

fn binary(b: a::Binary) -> Result<u8> {
    use a::Binary::*;
    Ok(match b {
        Eq => 9,
        And => 13,
        Or => 14,
        Xor => 15,
        Add => 16,
        Sub => 17,
        Mul => 18,
        UDiv => 19,
        URem => 20,
        SDiv => 21,
        SRem => 22,
        Shl => 23,
        LShr => 24,
        AShr => 25,
        ULt => 26,
        ULe => 27,
        SLt => 28,
        SLe => 29,
        Rol => 31,
        Ror => 32,
        Ne => return Err(invalid(b)),
    })
}
fn bindings(items: &[a::Binding]) -> Vec<m::Binding> {
    items
        .iter()
        .map(|b| m::Binding {
            id: b.id.0,
            width: b.width.bits(),
        })
        .collect()
}
fn trap(reason: a::TrapReason) -> Result<u32> {
    match reason {
        a::TrapReason::Arch(code) => Ok(code),
        a::TrapReason::Unimplemented
        | a::TrapReason::FpSubnormal
        | a::TrapReason::FpRoundingMode
        | a::TrapReason::FpControlState => Err(invalid(reason)),
    }
}
impl Dag {
    fn immediate(&mut self, v: &a::Bits) -> Result<X> {
        self.literal(v.width().bits(), v.to_le_bytes())
    }
    fn operand(&mut self, v: &a::Operand) -> Result<m::Operand> {
        Ok(match v {
            a::Operand::Imm(v) => m::Operand::Immediate(self.immediate(v)?),
            a::Operand::Value(id) => m::Operand::Value(id.0),
        })
    }
    fn operands(&mut self, v: &[a::Operand]) -> Result<Vec<m::Operand>> {
        v.iter().map(|op| self.operand(op)).collect()
    }
    fn edge(&mut self, e: &a::Edge) -> Result<m::Edge> {
        Ok(m::Edge {
            block: e.block.0,
            args: self.operands(&e.args)?,
        })
    }
    fn operation(&mut self, v: &a::Op) -> Result<O> {
        use a::Op::*;
        Ok(match v {
            Const(bits) => O::Constant(self.immediate(bits)?),
            Unary(a::Unary::Not) => O::Word(11),
            Unary(a::Unary::Neg) => O::Word(12),
            Unary(a::Unary::Popcnt) => O::PopCount,
            Unary(a::Unary::Ctz) => O::TrailingZeros,
            Binary(a::Binary::Ne) => O::NotEqual,
            Binary(b) => O::Word(binary(*b)?),
            Concat => O::Word(30),
            Extract { lo, .. } => O::Extract(*lo),
            Trunc(_) => O::Truncate,
            ZExt(_) => O::ZeroExtend,
            SExt(_) => O::SignExtend,
            Select => O::Select,
            Adc => O::AddCarry,
            Sbb => O::SubBorrow,
            LaneMap { lane, op } => O::LaneMap {
                lane: lane.bits(),
                op: binary(*op)?,
            },
            ByteSelect => O::ByteSelect,
            ReadReg(r, _) => O::ReadReg(r.0),
            WriteReg(r, _) => O::WriteReg(r.0),
            ReadMem(a) | WriteMem(a) => {
                let access = m::Access {
                    width: a.width.bits(),
                    align: a.align,
                    big_endian: a.endian == a::Endian::Big,
                };
                if matches!(v, ReadMem(_)) {
                    O::Load(access)
                } else {
                    O::Store(access)
                }
            }
            ReadInput(id, _) => O::ReadInput {
                id: *id,
                kind: m::InputKind::Undefined,
            },
            Trap(t) => O::Trap(trap(*t)?),
            Observe(_) | Unary(_) | Fp(_) | Havoc(_) | Barrier(_) | DeviceRead(..)
            | DeviceWrite(..) => return Err(invalid(v)),
        })
    }
    pub(super) fn original(
        &mut self,
        program: &crate::receipt::Program,
        file: &[u8],
        mut sites: BTreeMap<a::BlockId, Site>,
    ) -> Result<m::Original> {
        let f = program.original().function();
        let entry = program.entry();
        let (image, abi) = if let Some(body) = program.machine_body() {
            let crate::receipt::Origin::Machine(origin) = program.origin() else {
                return Err(Error::InvalidTransition);
            };
            if program.machine().image_key(file) != origin.image
                || program.machine() != crate::receipt::MachineKind::X86SysVElf64
            {
                return Err(Error::AbiMismatch);
            }
            let start = body.file_offset as usize;
            let end = start
                .checked_add(body.mapped_len as usize)
                .ok_or(Error::InvalidTerm)?;
            let bytes = file.get(start..end).ok_or(Error::InvalidTerm)?.to_vec();
            let image = m::Image {
                base: body.mapped_start,
                bytes,
            };
            let abi = Abi {
                stack: body.sp.0,
                alignment: 16,
                residue: 8,
                arguments: super::super::SYSV_ARGS.into(),
                preserved: super::super::SYSV_SAVED.into(),
            };
            (Some(image), Some(abi))
        } else {
            if !file.is_empty() {
                return Err(Error::InvalidTransition);
            }
            (None, None)
        };
        let mut blocks = Vec::with_capacity(f.blocks.len());
        for (index, b) in f.blocks.iter().enumerate() {
            let mut instructions = Vec::with_capacity(b.insts.len());
            for inst in &b.insts {
                instructions.push(m::Instruction {
                    op: self.operation(&inst.op)?,
                    args: self.operands(&inst.args)?,
                    results: bindings(&inst.results),
                });
            }
            let term = match &b.term {
                a::Term::Jump(e) => T::Jump(self.edge(e)?),
                a::Term::BranchIf { cond, yes, no } => T::Branch {
                    condition: self.operand(cond)?,
                    yes: self.edge(yes)?,
                    no: self.edge(no)?,
                },
                a::Term::Return(v) => T::Return(self.operands(v)?),
                a::Term::IndirectJump { context, target } => T::Transfer {
                    context: self.operand(context)?,
                    target: self.operand(target)?,
                },
                a::Term::Call {
                    context,
                    target,
                    continuation,
                } => T::Call {
                    context: self.operand(context)?,
                    target: self.operand(target)?,
                    continuation: self.edge(continuation)?,
                    site: sites
                        .remove(&a::BlockId(index as u32))
                        .ok_or(Error::InvalidTransition)?,
                },
                a::Term::TrapExit(t) => T::Trap(trap(*t)?),
            };
            blocks.push(m::Block {
                params: bindings(&b.params),
                instructions,
                term,
                updates: vec![],
            });
        }
        if !sites.is_empty() {
            return Err(Error::InvalidTransition);
        }
        Ok(m::Original {
            pc: entry.pc,
            context: entry.context.0,
            image,
            abi,
            parameters: bindings(&f.params),
            returns: f.returns.iter().map(|w| w.bits()).collect(),
            blocks,
        })
    }
}
