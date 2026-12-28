//! Call coordinates derived from a transfer and its linked IR edge. Descriptors
//! are not evidence that the callee actually returns through this boundary.
use crate::{Lifted, MachineTarget, ReturnAddress, Transfer, registers::gba, target::{ExecutionPc, ReturnToken, TargetError}};
use ir_core::{
    ast::{BlockId, ContextId, Endian, Function, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnStorage {
    Link { reg: RegId },
    Stack { sp: RegId, offset: i64, width: Width, endian: Endian, adjust: u16 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TokenRule {
    Exact { context: ContextId },
    Interwork { arm: ContextId, thumb: ContextId, tag_bit: u8, arm_mask: u64, thumb_mask: u64 },
}

/// A checked convention, not proof of a machine return.
/// ```compile_fail
/// use arch_common::call::*;
/// fn retarget(b: ReturnBoundary, r: TokenRule) -> ReturnBoundary {
///     ReturnBoundary { rule: r, ..b }
/// }
/// ```
/// ```
/// use arch_common::{MachineTarget, call::*};
/// use ir_core::ast::ContextId;
/// let t = MachineTarget::X86_WIN64;
/// let pc = t.pc(ContextId(0), 0x401000).expect("PC");
/// let b = t.return_boundary(pc).expect("boundary");
/// assert_eq!(b.decode(b.encode_resume(pc).expect("token")), Ok(pc));
/// ```
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReturnBoundary {
    target: MachineTarget,
    storage: ReturnStorage,
    rule: TokenRule,
}

impl MachineTarget {
    pub fn return_boundary(self, resume: ExecutionPc) -> Result<ReturnBoundary, TargetError> {
        let Address { context, pc } = resume.address();
        self.pc(context, pc).map_err(TargetError::InvalidPc)?;
        let abi = self.abi();
        let (storage, rule) = match abi.return_address {
            ReturnAddress::Stack { context, endian } => (
                ReturnStorage::Stack { sp: abi.stack_pointer, offset: 0, width: abi.pointer_width,
                    endian, adjust: abi.call_return_stack_adjust },
                TokenRule::Exact { context },
            ),
            ReturnAddress::Link { reg, .. } => (ReturnStorage::Link { reg }, TokenRule::Exact { context }),
            ReturnAddress::Interwork { reg } => (ReturnStorage::Link { reg }, TokenRule::Interwork {
                arm: gba::ARM, thumb: gba::THUMB, tag_bit: 0, arm_mask: !3, thumb_mask: !1,
            }),
            ReturnAddress::None => return Err(TargetError::InvalidContinuation),
        };
        Ok(ReturnBoundary { target: self, storage, rule })
    }
}

impl ReturnBoundary {
    pub const fn target(&self) -> MachineTarget { self.target }
    pub const fn storage(&self) -> ReturnStorage { self.storage }
    pub const fn rule(&self) -> TokenRule { self.rule }

    pub fn capture(&self, raw: u64) -> Result<ReturnToken, TargetError> {
        let token = ReturnToken(raw);
        self.decode(token)?;
        Ok(token)
    }

    pub fn decode(&self, token: ReturnToken) -> Result<ExecutionPc, TargetError> {
        let raw = token.raw();
        let (context, pc) = match self.rule {
            TokenRule::Exact { context } => (context, raw),
            TokenRule::Interwork { arm, thumb, tag_bit, arm_mask, thumb_mask } => {
                if raw & (1 << tag_bit) == 0 { (arm, raw & arm_mask) } else { (thumb, raw & thumb_mask) }
            }
        };
        self.target.pc(context, pc).map_err(TargetError::InvalidPc)
    }

    pub fn encode_resume(&self, pc: ExecutionPc) -> Result<ReturnToken, TargetError> {
        let address = pc.address();
        let raw = match self.rule {
            TokenRule::Interwork { thumb, tag_bit, .. } if address.context == thumb => address.pc | (1 << tag_bit),
            TokenRule::Exact { .. } | TokenRule::Interwork { .. } => address.pc,
        };
        let token = ReturnToken(raw);
        if self.decode(token)? != pc { return Err(TargetError::InvalidContinuation); }
        Ok(token)
    }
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
    pub return_boundary: Option<ReturnBoundary>,
}

/// Saved before attaching the synthetic continuation consumes the lift's transfer.
#[derive(Clone, Copy, Debug)]
pub struct LiftedCall {
    source: Address,
    resume: Address,
    transfer: Transfer,
    boundary: ReturnBoundary,
}
impl LiftedCall {
    pub fn capture(target: MachineTarget, lifted: &Lifted) -> Result<Self, &'static str> {
        let (block, resume) = lifted.exits.call_site().ok_or("not a lifted call")?;
        let source = lifted
            .provenance
            .get(&Site::Term(block))
            .and_then(|b| b.first())
            .ok_or("missing call provenance")?
            .address;
        let pc = target.pc(resume.context, resume.pc).map_err(|_| "invalid continuation")?;
        let boundary = target.return_boundary(pc).map_err(|_| "incompatible return convention")?;
        if source.context != resume.context
            || source.pc.checked_add(lifted.len as u64) != Some(resume.pc)
            || target.pc(source.context, source.pc).is_err()
        {
            return Err("invalid lifted resume");
        }
        Ok(Self {
            source,
            resume,
            transfer: lifted.exits.transfer,
            boundary,
        })
    }

    pub fn source(self) -> Address {
        self.source
    }

    pub fn resume(self) -> Address {
        self.resume
    }

    /// Linked and optional pre-redirection targets. Computed calls have no fixed target.
    pub fn direct_targets(self) -> Option<(Address, Option<Address>)> {
        match self.transfer {
            Transfer::DirectCall(call) => Some((call.target, call.original_target)),
            Transfer::ComputedCall(_) | Transfer::Jump | Transfer::Other => None,
        }
    }

    /// The caller supplies the linked block corresponding to this exact local
    /// transfer. `captured` comes from the interpreter, not a post-slot register.
    pub fn bind(
        self,
        caller: Address,
        linked: &Function,
        at: BlockId,
        captured: Address,
    ) -> Result<CallBoundary, &'static str> {
        self.boundary.target.pc(captured.context, captured.pc)
            .map_err(|_| "invalid captured target")?;
        self.boundary.target.pc(caller.context, caller.pc)
            .map_err(|_| "invalid caller")?;
        let Some(Term::Call {
            context,
            target,
            continuation,
        }) = linked.blocks.get(at.0 as usize).map(|b| &b.term)
        else {
            return Err("not a linked call");
        };
        if continuation.block.0 as usize >= linked.blocks.len()
            || matches!(self.boundary.rule(), TokenRule::Exact { .. })
                && captured.context != self.source.context
            || matches!(context, Operand::Imm(v) if v.low_u64() as u32 != captured.context.0)
            || matches!(target, Operand::Imm(v) if v.low_u64() != captured.pc)
        {
            return Err("call site or captured target mismatch");
        }
        let machine_target = match self.transfer {
            Transfer::DirectCall(call) if call.target == captured => {
                call.original_target.unwrap_or(call.target)
            }
            Transfer::ComputedCall(_) => captured,
            Transfer::DirectCall(_) | Transfer::Jump | Transfer::Other => {
                return Err("machine call mismatch");
            }
        };
        self.boundary.target.pc(machine_target.context, machine_target.pc)
            .map_err(|_| "invalid machine target")?;
        Ok(CallBoundary {
            target: captured,
            machine_target,
            continuation: Continuation {
                caller,
                site: Site::Term(at),
                resume: self.resume,
                edge: continuation.block,
            },
            return_boundary: Some(self.boundary),
        })
    }
}

impl CallBoundary {
    pub fn from_lifted(
        target: MachineTarget,
        caller: Address,
        lifted: &Lifted,
        linked: &Function,
        at: BlockId,
        captured: Address,
    ) -> Result<Self, &'static str> {
        LiftedCall::capture(target, lifted)?.bind(caller, linked, at, captured)
    }
}
