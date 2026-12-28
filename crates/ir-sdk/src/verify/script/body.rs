use super::{Address, BlockId, Error, Function, MachineKind, Site, ast};
use crate::{Base, FrozenFuncRef, FuncRef, MxcsrPolicy, SnapshotKey, Target};
use arch_common::{Lifter, Window, target::AbiId};
use ir_core::provenance::{Provenance, SiteOrigin};
use ir_sat::receipt::Program;
use ir_workbench::claim::{publication, receipts};
use std::fmt::{self, Write};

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

    /// Find the unique instruction entry at `pc` across all machine contexts.
    /// Guard, trap and resume blocks within a lift are not separate entries.
    pub fn block_at(&self, pc: u64) -> Result<BlockId, Error> {
        let code = self.program.machine_body().ok_or(Error::AbiMismatch)?;
        unique_block(
            format_args!("instruction at {pc:#x}"),
            entries(&code.provenance, |at, _| at.pc == pc),
        )
    }

    /// Find the unique machine entry whose first original instruction has
    /// exactly `bytes`. Later instructions in a bundle are not entry points.
    /// On MIPS, a splitting or trapping delay slot can leave only slot bytes
    /// in the entry block. Such a window matches neither the branch nor the
    /// slot by bytes; use [`Self::block_at`] with the branch PC instead.
    pub fn unique_instruction_block(&self, bytes: &[u8]) -> Result<BlockId, Error> {
        let code = self.program.machine_body().ok_or(Error::AbiMismatch)?;
        unique_block(
            format_args!("instruction with bytes {bytes:02x?}"),
            entries(&code.provenance, |_, first| first == Some(bytes)),
        )
    }

    /// Find the unique linked call block with immediate target `target_pc`.
    /// This selects the call terminator, not its setup or synthetic resume.
    /// The linked IR operand decides the match, not the opcode: MIPS
    /// `jalr $ra, $zero` has immediate target zero. SSA targets are not inferred.
    pub fn call_site_to(&self, target_pc: u64) -> Result<BlockId, Error> {
        let code = self.program.machine_body().ok_or(Error::AbiMismatch)?;
        let sites = code.calls.iter().filter_map(|(&block, call)| {
            let ast::Term::Call {
                target: ast::Operand::Imm(target),
                ..
            } = &self.function().blocks[block.0 as usize].term
            else {
                return None;
            };
            (target.low_u64() == target_pc).then_some((call.source(), block))
        });
        unique_block(format_args!("call to {target_pc:#x}"), sites)
    }
}

// Linking preserves every terminator, even for an instruction with no IR
// operations. Only the original local block zero starts a machine window;
// derived resumes can carry the very same bytes and local site.
fn entries(
    provenance: &Provenance,
    matches: impl Fn(Address, Option<&[u8]>) -> bool,
) -> impl Iterator<Item = (Address, BlockId)> {
    provenance
        .range(Site::Term(BlockId(0))..)
        .filter_map(move |(&site, bundle)| {
            let Site::Term(block) = site else {
                return None;
            };
            let SiteOrigin::Original(origin) = provenance.origin(site) else {
                return None;
            };
            if origin.original_local_site != Site::Term(BlockId(0)) {
                return None;
            }
            let at = origin.window_address;
            // A delay slot can own the terminator. Linking drops pure sites,
            // so the first retained branch effect need not have IR index zero.
            let first = bundle
                .first()
                .filter(|inst| inst.address == at)
                .or_else(|| {
                    provenance
                        .range(Site::Inst(block, 0)..=Site::Inst(block, usize::MAX))
                        .filter_map(|(_, bundle)| bundle.first())
                        .find(|inst| inst.address == at)
                });
            matches(at, first.map(|inst| inst.bytes.as_ref())).then_some((at, block))
        })
}

fn unique_block(
    query: fmt::Arguments<'_>,
    mut matches: impl Iterator<Item = (Address, BlockId)>,
) -> Result<BlockId, Error> {
    let Some(first) = matches.next() else {
        return Err(Error::Unsupported(format!("no matching {query}")));
    };
    let Some(second) = matches.next() else {
        return Ok(first.1);
    };
    let mut sites = vec![first, second];
    sites.extend(matches);
    sites.sort_unstable_by_key(|(at, block)| (at.pc, at.context, *block));
    let mut message = format!("ambiguous {query}:");
    for (at, block) in sites {
        write!(message, " {:#x}/ctx{} (bb{})", at.pc, at.context.0, block.0)
            .expect("writing to a String");
    }
    Err(Error::Unsupported(message))
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::registers::gba::{ARM, THUMB};

    fn mips_window(branch: u32, slot: u32) -> Result<Body, Error> {
        let entry = Address {
            context: arch_common::registers::mips::MIPS,
            pc: 0xffff_ffff_8000_1000,
        };
        let program = Program::lift(
            MachineKind::MipsO32N64,
            &arch_common::abi::O32,
            &arch_mips::Vr4300,
            entry.pc,
            &(u64::from(branch) << 32 | u64::from(slot)).to_be_bytes(),
            entry,
        )
        .map_err(Error::Unsupported)?;
        Ok(Body {
            program,
            frozen: None,
        })
    }

    #[test]
    fn mips_slot_bytes_never_identify_the_branch() -> Result<(), Error> {
        // J, BGEZ $zero, JR $zero, with a trapping SYSCALL or a guarded LW.
        for branch in [0x0800_0404, 0x0401_0003, 0x0000_0008] {
            for slot in [0x0000_000c, 0x8c82_0000] {
                let body = mips_window(branch, slot)?;
                let pc = body.program().entry().pc;
                assert_eq!(body.block_at(pc)?, BlockId(0));
                assert!(matches!(body.block_at(pc + 4), Err(Error::Unsupported(_))));
                for word in [branch, slot] {
                    assert!(matches!(
                        body.unique_instruction_block(&word.to_be_bytes()),
                        Err(Error::Unsupported(_))
                    ));
                }
            }
        }
        Ok(())
    }

    #[test]
    fn mips_link_write_preserves_branch_bytes_after_a_pure_comparison() -> Result<(), Error> {
        // BLTZAL $zero falls through. With SYSCALL in the slot, only the
        // $ra write retains the branch bytes; with NOP the term does too.
        let branch = 0x0410_0003u32;
        let syscall = 0x0000_000cu32;
        let single = mips_window(branch, syscall)?;
        let entry = single.program().entry();
        let branch = branch.to_be_bytes();
        assert_eq!(single.unique_instruction_block(&branch)?, BlockId(0));

        let next = Address {
            pc: entry.pc + 8,
            ..entry
        };
        let bytes = [branch, [0; 4], branch, syscall.to_be_bytes()];
        let program = Program::linked(
            MachineKind::MipsO32N64,
            &arch_common::abi::O32,
            &arch_mips::Vr4300,
            entry.pc,
            bytes.as_flattened(),
            entry,
            &[entry, next],
        )
        .map_err(Error::Unsupported)?;
        let body = Body {
            program,
            frozen: None,
        };
        let Err(Error::Unsupported(message)) = body.unique_instruction_block(&branch) else {
            panic!("both BLTZAL windows must match");
        };
        assert!(message.contains("ambiguous"));
        assert!(message.contains(&format!("{:#x}", entry.pc)));
        assert!(message.contains(&format!("{:#x}", next.pc)));
        for slot in [[0; 4], syscall.to_be_bytes()] {
            assert!(matches!(
                body.unique_instruction_block(&slot),
                Err(Error::Unsupported(_))
            ));
        }
        Ok(())
    }

    #[test]
    fn mips_jalr_zero_has_a_linked_immediate_target() -> Result<(), Error> {
        let body = mips_window(0x0000_f809, 0)?;
        assert_eq!(body.call_site_to(0)?, BlockId(0));
        Ok(())
    }

    #[test]
    fn thumb_call_suffix_and_derived_resume_are_not_entries() -> Result<(), Error> {
        let entry = Address {
            context: THUMB,
            pc: 0x0800_0000,
        };
        let program = Program::lift(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            entry.pc,
            &[0, 0xf0, 0, 0xf8],
            entry,
        )
        .map_err(Error::Unsupported)?;
        let body = Body {
            program,
            frozen: None,
        };
        assert_eq!(body.block_at(entry.pc)?, BlockId(0));
        assert_eq!(body.unique_instruction_block(&[0, 0xf0])?, BlockId(0));
        assert!(matches!(
            body.block_at(entry.pc + 2),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            body.unique_instruction_block(&[0, 0xf8]),
            Err(Error::Unsupported(_))
        ));
        Ok(())
    }

    #[test]
    fn block_at_rejects_the_same_pc_in_two_contexts() -> Result<(), Error> {
        // Thumb B back to BX PC, which enters ARM at the original Thumb PC.
        let base = 0x0800_0000;
        let entry = Address {
            context: THUMB,
            pc: base + 4,
        };
        let arm = Address {
            context: ARM,
            ..entry
        };
        let program = Program::linked(
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            &arch_gba::Gba,
            base,
            &[0x78, 0x47, 0, 0, 0xfc, 0xe7, 0, 0xef],
            entry,
            &[entry, Address { pc: base, ..entry }, arm],
        )
        .map_err(Error::Unsupported)?;
        let body = Body {
            program,
            frozen: None,
        };
        let Err(Error::Unsupported(message)) = body.block_at(entry.pc) else {
            panic!("PC alone must not select an execution mode");
        };
        assert!(message.contains("ambiguous"));
        assert!(
            message
                .split_once("0x8000004/ctx0")
                .is_some_and(|(_, rest)| rest.contains("0x8000004/ctx1"))
        );
        assert_eq!(body.unique_instruction_block(&[0xfc, 0xe7])?, BlockId(0));
        Ok(())
    }
}
