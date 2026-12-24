use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_core::{MemoryContract, ast::*, provenance::Address};

use crate::{
    discover::{DiagnosticKind, Discovery, EdgeEvidence},
    effects::registers::{Graph, Target},
    extract::destination,
    frame::{self, FrameContract},
};

/// Entry reads of ABI arguments and internally tracked definite overwrites from
/// canonical callee bodies. A missing input entry makes no narrower claim.
/// Apply only with the same machine image, independently admitted code, normal
/// memory and ABI used for discovery; no relocated or cross-image reuse.
#[derive(Default)]
pub struct CalleeInputs {
    abi: Option<AbiKey>,
    narrowed: BTreeMap<Address, BTreeSet<RegId>>,
    kills: BTreeMap<Address, BTreeSet<RegId>>,
}

impl CalleeInputs {
    pub fn len(&self) -> usize { self.narrowed.len() }
    pub fn is_empty(&self) -> bool { self.narrowed.is_empty() }
    pub fn get(&self, address: &Address) -> Option<&BTreeSet<RegId>> { self.narrowed.get(address) }

    pub(super) fn for_abi(
        &self, address: &Address, abi: &Abi<'_>,
    ) -> (Option<&BTreeSet<RegId>>, Option<&BTreeSet<RegId>>) {
        if self.abi.as_ref().is_some_and(|key| key.matches(abi)) {
            (self.get(address), self.kills.get(address))
        } else {
            (None, None)
        }
    }

    /// Only verified whole bodies can narrow inputs or prove a kill. Missing
    /// callees and unresolved transfers are opaque at their actual sites.
    pub fn recover(discovery: &Discovery, abi: &Abi<'_>) -> Result<Self, String> {
        Self::recover_for_frame(discovery, abi, FrameContract::AbiPrivateLocals)
    }

    pub(crate) fn recover_for_frame(
        discovery: &Discovery, abi: &Abi<'_>, frame_contract: FrameContract,
    ) -> Result<Self, String> {
        let direct_calls: BTreeSet<_> = discovery.edges().iter().filter(|e| e.evidence == EdgeEvidence::Direct)
            .map(|e| (e.function, e.source, e.target)).collect();
        let mut incomplete: BTreeSet<_> = discovery.graph.diagnostics.iter().filter(|d| {
            match d.kind {
                // A resolver stop is diagnostic only; the residual transfer itself
                // is handled as opaque at its actual site by the register graph.
                DiagnosticKind::MachineReturn | DiagnosticKind::ResidualIndirect
                | DiagnosticKind::ResolverStopped(_) | DiagnosticKind::FunctionLimit | DiagnosticKind::MxcsrControlGuard => false,
                DiagnosticKind::Unavailable | DiagnosticKind::DecodeFailed(_) | DiagnosticKind::InvalidLift(_)
                | DiagnosticKind::InvalidTarget | DiagnosticKind::BlockLimit => {
                    // A refused child is represented by its Call. Rejecting its
                    // parent would discard overwrites before that opaque boundary.
                    !d.target.is_some_and(|target| direct_calls.contains(&(d.function, d.source, target)))
                }
                DiagnosticKind::UnsupportedInstruction | DiagnosticKind::IndirectLimit
                | DiagnosticKind::IndirectAnalysisLimit | DiagnosticKind::ReadOnlyBytesUnavailable
                | DiagnosticKind::ValueBudgetExceeded
                | DiagnosticKind::ValueAnalysisFailed(_) | DiagnosticKind::ResolverFailed(_)
                | DiagnosticKind::ObservedGuard | DiagnosticKind::ObservedExternalEntry => true,
            }
        }).map(|d| d.function).collect();
        incomplete.extend(discovery.edges().iter().filter(|e| !matches!(e.evidence,
            EdgeEvidence::Direct | EdgeEvidence::RomStatic { .. }
        )).map(|e| e.function));
        let complete: Vec<_> = discovery.bodies.iter().map(|(a, body)| (a, body.function())).filter(|(a, _)| !incomplete.contains(a)).collect();
        let indices: BTreeMap<_, _> = complete.iter().enumerate().map(|(i, (a, _))| (**a, i)).collect();
        let mut graph = Graph::default();
        graph.track(abi.all_arg_registers_with_companions());
        let mut result = Self { abi: Some(AbiKey::new(abi)), ..Self::default() };
        for (&address, f) in complete.iter().copied() {
            let recovered = if f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) {
                Some(frame::recover_verified(f, abi, frame_contract, Some(address.context))?)
            } else { None };
            let exits = crate::effects::registers::Exits { incomplete: false, dead: &|_| false };
            graph.add(f, None, recovered.as_ref(), MemoryContract::Normal, exits, |block| {
                destination(&f.blocks[block.0 as usize].term)
                    .and_then(|a| indices.get(&a).copied()).map_or(Target::Unknown, Target::Resident)
            });
        }
        let facts = graph.solve(true).ok_or("L3 callee input recovery exhausted the register-transfer work budget")?;
        for ((&address, _), mut facts) in complete.into_iter().zip(facts) {
            // An opaque transfer in the support body may use either bank. It
            // cannot narrow a banked interface or supply actual FP input evidence.
            if facts.opaque && !abi.fp_args.is_empty() { continue; }
            facts.inputs.retain(|&r| abi.is_arg_register(r) || abi.is_arg_companion(r));
            if abi.all_arg_registers_with_companions().any(|r| !facts.inputs.contains(&r)) {
                result.narrowed.insert(address, facts.inputs);
            }
            if !facts.kills.is_empty() { result.kills.insert(address, facts.kills); }
        }
        Ok(result)
    }
}

// Match the ABI used to recover machine returns, not just its argument numbers.
#[derive(PartialEq, Eq)]
struct AbiScalars {
    stack_pointer: RegId,
    stack_alignment: u16,
    call_return_stack_adjust: u16,
    call_stack_home: u16,
    pointer_width: Width,
    pointer_displacement: PointerDisplacement,
    code_pointer: arch_common::CodePointerKind,
    return_address: ReturnAddress<'static>,
    arg_banks: ArgBankLayout,
}

impl AbiScalars {
    fn of<'a>(abi: &Abi<'a>) -> (Self, &'a [ContextId]) {
        let (return_address, contexts) = match abi.return_address {
            ReturnAddress::None => (ReturnAddress::None, &[][..]),
            ReturnAddress::Stack { context, endian } => (ReturnAddress::Stack { context, endian }, &[][..]),
            ReturnAddress::Link { reg, contexts } => (ReturnAddress::Link { reg, contexts: &[] }, contexts),
            ReturnAddress::Interwork { reg } => (ReturnAddress::Interwork { reg }, &[][..]),
        };
        (Self {
            stack_pointer: abi.stack_pointer,
            stack_alignment: abi.stack_alignment,
            call_return_stack_adjust: abi.call_return_stack_adjust,
            call_stack_home: abi.call_stack_home,
            pointer_width: abi.pointer_width,
            pointer_displacement: abi.pointer_displacement,
            code_pointer: abi.code_pointer,
            return_address,
            arg_banks: abi.arg_banks,
        }, contexts)
    }
}

struct AbiKey {
    scalars: AbiScalars,
    return_contexts: Vec<ContextId>,
    args: Vec<RegId>,
    results: Vec<RegId>,
    fp_args: Vec<RegId>,
    fp_results: Vec<RegId>,
    callee_saved: Vec<RegId>,
}

impl AbiKey {
    fn new(abi: &Abi<'_>) -> Self {
        let (scalars, contexts) = AbiScalars::of(abi);
        Self { scalars, return_contexts: contexts.to_vec(), args: abi.args.to_vec(),
            results: abi.results.to_vec(), fp_args: abi.fp_args.to_vec(), fp_results: abi.fp_results.to_vec(),
            callee_saved: abi.callee_saved.to_vec() }
    }

    fn matches(&self, abi: &Abi<'_>) -> bool {
        let (scalars, contexts) = AbiScalars::of(abi);
        self.scalars == scalars && self.return_contexts == contexts && self.args == abi.args
            && self.results == abi.results && self.fp_args == abi.fp_args && self.fp_results == abi.fp_results
            && self.callee_saved == abi.callee_saved
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovered_arguments_are_not_reused_for_an_uncoupled_o32_bank() -> Result<(), String> {
        let abi = &arch_common::abi::O32;
        let entry = Address { context: arch_common::registers::mips::MIPS, pc: 0x1000 };
        let mut discovery = Discovery::default();
        discovery.insert_standalone(entry, ir_core::text::parse("fn @leading_fp() -> () {
            entry: %arg: bv64 = read_reg[47, bv64]
            write_reg[35, bv64] %arg
            ret
        }")?, Default::default())?;
        let recovered = CalleeInputs::recover(&discovery, abi)?;
        assert_eq!(recovered.for_abi(&entry, abi).0, Some(&BTreeSet::from([abi.fp_args[0]])));
        let uncoupled = Abi { arg_banks: ArgBankLayout::Independent, ..*abi };
        assert_eq!(recovered.for_abi(&entry, &uncoupled), (None, None));
        Ok(())
    }

    #[test]
    fn work_exhaustion_is_not_an_empty_successful_input_scan() -> Result<(), String> {
        let mut f = ir_core::text::parse("fn @wide_bank() -> () { entry: ret }")?;
        // Distinct registers force the graph to solve many banks over the same block.
        f.blocks[0].insts.extend((0..12_000).map(|reg| Inst {
            results: vec![],
            op: Op::WriteReg(RegId(reg), Width::B8),
            args: vec![Operand::Imm(Bits::from_u64(Width::B8, 0))],
        }));
        let mut discovery = Discovery::default();
        discovery.insert_standalone(Address { context: ContextId(0), pc: 0 }, f, Default::default())?;
        match CalleeInputs::recover(&discovery, &arch_common::abi::AAPCS) {
            Err(error) => assert!(error.contains("register-transfer work budget"), "{error}"),
            Ok(_) => panic!("register-transfer work exhaustion must be reported"),
        }
        Ok(())
    }

    #[test]
    fn sysv_ymm_companion_input_is_tracked_and_preserved() -> Result<(), String> {
        let abi = &arch_common::abi::SYSV;
        let entry = Address { context: arch_common::registers::x86::LONG, pc: 0x401000 };
        let mut discovery = Discovery::default();
        discovery.insert_standalone(entry, ir_core::text::parse("fn @ymm_id() -> () {
            entry: %lo: bv128 = read_reg[32, bv128]
            %hi: bv128 = read_reg[48, bv128]
            write_reg[32, bv128] %lo
            write_reg[48, bv128] %hi
            ret
        }")?, Default::default())?;
        let recovered = CalleeInputs::recover(&discovery, abi)?;
        assert_eq!(
            recovered.for_abi(&entry, abi).0,
            Some(&BTreeSet::from([RegId(32), RegId(48)]))
        );
        Ok(())
    }
}
