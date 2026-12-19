//! Call coordinates derived from a transfer and its linked IR edge. Descriptors
//! are not evidence that the callee actually returns through this boundary.
use crate::{Abi, CodePointerKind, Lifted, ReturnAddress, TargetProfile, Transfer};
use ir_core::{
    ast::{BlockId, ContextId, Endian, Function, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnBoundary {
    StackSlot {
        sp: RegId,
        offset: i64,
        width: Width,
        endian: Endian,
        context: ContextId,
        adjust: u16,
    },
    Link {
        reg: RegId,
        context: ContextId,
    },
    Interwork {
        reg: RegId,
    },
    IrReturn,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Continuation {
    pub caller: Address,
    pub site: Site,
    pub resume: Address,
    pub edge: BlockId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallBoundary {
    pub target: Address,
    pub machine_target: Address,
    pub continuation: Continuation,
    pub return_boundary: ReturnBoundary,
}

impl ReturnBoundary {
    pub fn from_abi(abi: &Abi<'_>, resume: Address) -> Result<Self, &'static str> {
        let profile = match abi.code_pointer {
            CodePointerKind::X86Long => TargetProfile::x86_64_elf(),
            CodePointerKind::GbaInterwork => TargetProfile::gba_rom(),
            CodePointerKind::MipsO32 => TargetProfile::mips_o32_n64(),
            CodePointerKind::None => return Err("no machine convention"),
        };
        profile
            .canonicalize_pc(resume.context, resume.pc)
            .map_err(|_| "invalid continuation")?;
        match abi.return_address {
            ReturnAddress::Stack { context, endian }
                if context == resume.context
                    && abi.pointer_width == Width::B64
                    && abi.call_return_stack_adjust == 8
                    && endian == Endian::Little
                    && abi.code_pointer == CodePointerKind::X86Long =>
            {
                Ok(Self::StackSlot {
                    sp: abi.stack_pointer,
                    offset: 0,
                    width: abi.pointer_width,
                    endian,
                    context,
                    adjust: 8,
                })
            }
            ReturnAddress::Link { reg, contexts }
                if abi.code_pointer == CodePointerKind::MipsO32
                    && contexts.contains(&resume.context) =>
            {
                Ok(Self::Link {
                    reg,
                    context: resume.context,
                })
            }
            ReturnAddress::Interwork { reg }
                if abi.code_pointer == CodePointerKind::GbaInterwork =>
            {
                Ok(Self::Interwork { reg })
            }
            ReturnAddress::None
            | ReturnAddress::Stack { .. }
            | ReturnAddress::Link { .. }
            | ReturnAddress::Interwork { .. } => Err("incompatible return convention"),
        }
    }

    /// For an interworking token ARM clears bit 1 too, unlike code-pointer admission.
    pub fn decode(self, token: u64) -> Option<Address> {
        let (profile, context, pc) = match self {
            Self::StackSlot { context, .. } => (TargetProfile::x86_64_elf(), context, token),
            Self::Link { context, .. } => (TargetProfile::mips_o32_n64(), context, token),
            Self::Interwork { .. } => (
                TargetProfile::gba_rom(),
                ContextId((token & 1) as u32),
                token & if token & 1 == 0 { !3 } else { !1 },
            ),
            Self::IrReturn => return None,
        };
        profile.canonicalize_pc(context, pc).ok()?;
        Some(Address { context, pc })
    }
}

impl CallBoundary {
    /// `captured` is the actual linked target (for JALR, before the delay slot).
    pub fn from_lifted(
        abi: &Abi<'_>,
        caller: Address,
        lifted: &Lifted,
        linked: &Function,
        at: BlockId,
        captured: Address,
    ) -> Result<Self, &'static str> {
        let (source, resume) = lifted.exits.call_site().ok_or("not a lifted call")?;
        let Some(Term::Call {
            context,
            target,
            continuation,
        }) = linked.blocks.get(at.0 as usize).map(|b| &b.term)
        else {
            return Err("not a linked call");
        };
        if continuation.block.0 as usize >= linked.blocks.len()
            || !lifted.provenance.contains_key(&Site::Term(source))
            || matches!(context, Operand::Imm(v) if v.low_u64() as u32 != captured.context.0)
            || matches!(target, Operand::Imm(v) if v.low_u64() != captured.pc)
        {
            return Err("call site or captured target mismatch");
        }
        let machine_target = match lifted.exits.transfer {
            Transfer::DirectCall(call) if call.target == captured => {
                call.original_target.unwrap_or(call.target)
            }
            Transfer::ComputedCall(_) => captured,
            Transfer::DirectCall(_) | Transfer::Jump | Transfer::Other => {
                return Err("machine call mismatch");
            }
        };
        Ok(Self {
            target: captured,
            machine_target,
            continuation: Continuation {
                caller,
                site: Site::Term(at),
                resume,
                edge: continuation.block,
            },
            return_boundary: ReturnBoundary::from_abi(abi, resume)?,
        })
    }
}
