use super::{Address, Error, Function, MachineKind};
use crate::{Base, FrozenFuncRef, FuncRef, MxcsrPolicy, SnapshotKey, Target};
use arch_common::{Lifter, Window, target::AbiId};
use ir_sat::receipt::Program;
use ir_workbench::claim::{publication, receipts};

/// The verified original, before any proof annotations. No user-provided lifter.
#[derive(Debug)]
pub struct Body {
    pub(super) program: Program,
    pub(super) frozen: Option<SnapshotKey>,
}

impl Body {
    /// Reacquire from the admitted base and its original bytes, preserving loader
    /// mappings, ABI, linked calls, decoder policy and instruction provenance.
    pub fn lift<T: Target>(
        function: FuncRef<'_, T, Base>,
        policy: MxcsrPolicy,
    ) -> Result<Self, Error> {
        let code = function.code();
        let original = publication::reacquire(
            code.image(),
            code.base.source().map(std::sync::Arc::as_ref),
            function.address(),
            policy,
            None,
        )
        .map_err(|e| Error::Unsupported(e.to_string()))?;
        Ok(Self {
            program: original.program().clone(),
            frozen: None,
        })
    }

    /// Lift a contiguous x86-64 mapping with the lossless decoder. `base` is
    /// the first byte's VA; `pc` selects the entry. Pass the *same* mapping for
    /// all callees. This binds these bytes, not a containing ELF or PE file.
    pub fn x86_bytes(
        kind: MachineKind,
        base: u64,
        bytes: &[u8],
        pc: u64,
        window_budget: usize,
    ) -> Result<Self, Error> {
        if !matches!(
            kind,
            MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus
        ) {
            return Err(Error::AbiMismatch);
        }
        let context = arch_common::registers::x86::LONG;
        let entry = Address { context, pc };
        let abi = kind.target().abi();
        let sites = receipts::windows(entry, window_budget, abi.pointer_width, |address| {
            let window = address
                .pc
                .checked_sub(base)
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|n| bytes.get(n..));
            window
                .map(|bytes| arch_x86::X86.lift(Window { address, bytes }))
                .transpose()
        })
        .map_err(Error::Unsupported)?;
        let program = Program::linked(kind, abi, &arch_x86::X86, base, bytes, entry, &sites)
            .map_err(Error::Unsupported)?;
        Ok(Self {
            program,
            frozen: None,
        })
    }

    /// Check a supplied function as IR. The address identifies this procedure
    /// for register calls, not a claim that a machine contains these instructions.
    pub fn supplied(kind: MachineKind, entry: Address, function: Function) -> Result<Self, Error> {
        let program = Program::supplied(entry, kind, kind.target().abi(), function)
            .map_err(Error::Unsupported)?;
        Ok(Self {
            program,
            frozen: None,
        })
    }

    /// Parse textual IR, then admit it exactly as in [`Self::supplied`].
    pub fn parse(kind: MachineKind, entry: Address, source: &str) -> Result<Self, Error> {
        Self::supplied(
            kind,
            entry,
            ir_core::text::parse(source).map_err(Error::Unsupported)?,
        )
    }

    /// Use the snapshot's lifted function as **supplied IR only**. Retain the
    /// fetch-window premise and key; never give a frozen handle image authority.
    pub fn frozen_ir<T: Target>(function: FrozenFuncRef<'_, T>) -> Result<Self, Error> {
        let lift = function
            .lift()
            .map_err(|e| Error::Unsupported(e.to_string()))?;
        let kind = match T::MACHINE.abi_id() {
            AbiId::SysV => MachineKind::X86SysVElf64,
            AbiId::Win64 => MachineKind::X86Win64Pe32Plus,
            AbiId::Aapcs => MachineKind::GbaAapcs,
            AbiId::O32 => MachineKind::MipsO32N64,
        };
        let mut body = Self::supplied(kind, lift.entry(), lift.function().clone())?;
        body.frozen = Some(lift.key());
        Ok(body)
    }

    /// Inspect the admitted original, including machine provenance and call sites.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Block numbers for cuts and edge ordinals refer to this CFG.
    pub fn function(&self) -> &Function {
        self.program.original().function()
    }
}
