//! The point at which a path-sensitive analysis may safely specialize *all* uses of SSA.
use super::{ValueAnalysis, analyze, inputs::analyze_verified_with_abi_stack};
use crate::frame::FrameContract;
use arch_common::Abi;
use ir_core::{ast::{Function, ValueId}, provenance::Provenance, verify::verify};
use ir_passes::{saturate::{self, KnownBits, RulePacks}, simplify::simplify};
use std::{collections::HashMap, fmt};

impl ValueAnalysis {
    /// Facts valid on every execution of the defining instruction or block parameter.
    /// Successor refinements must not be used here: rewriting the defining expression
    /// changes its value for every successor. Facts are conditional on any opt-in
    /// assumptions used to construct this analysis. Function arguments start unconstrained.
    pub fn definition_known_bits(&self) -> HashMap<ValueId, KnownBits> {
        self.definitions.iter().filter_map(|(&id, &(_, site))| {
            let env = self.exits[site.block()?].as_ref()?;
            let (zero, one) = env.values.get(&id)?.known_bits()?;
            ((zero | one) != 0).then_some((id, KnownBits { zero, one }))
        }).collect()
    }
}

/// Saturate and clean up an independent, canonical L1 artifact. No calling-convention,
/// alignment, memory-content or dynamic execution assumptions enter the fact producer.
/// Instruction indices in the result are not indices into the input provenance map.
pub fn optimize_with_facts(canonical: Function) -> Result<Function, String> {
    optimize_with_rule_packs(canonical, RulePacks::CORE)
}

/// Like [`optimize_with_facts`], with caller-selected rule packs.
/// Pack selection does not impose any ABI assumptions on execution.
pub fn optimize_with_rule_packs(mut canonical: Function, packs: RulePacks) -> Result<Function, String> {
    let facts = analyze(&canonical)?.definition_known_bits();
    saturate::saturate_with_packs(&mut canonical, &facts, packs)?;
    simplify(&mut canonical)?;
    verify(&canonical)?;
    Ok(canonical)
}

/// Optimize the caller's independent L1 copy, retaining exact origins for the
/// surviving memory/opaque events and terminators only. Used for static slices
/// anchored at an observed hardware transaction.
pub fn optimize_with_fact_sources(
    f: &mut Function,
    source: &ir_core::provenance::Provenance,
) -> Result<ir_core::provenance::Provenance, String> {
    let facts = analyze(f)?.definition_known_bits();
    Ok(ir_passes::saturate_with_fact_sources(f, source, &facts)?.provenance)
}

/// Clean an independent presentation copy under its selected frame contract.
pub(crate) fn clean_with_fact_sources(
    f: &mut Function,
    source: &Provenance,
    abi: &Abi<'_>,
    frame: FrameContract,
    packs: RulePacks,
) -> Result<Provenance, String> {
    verify(f)?;
    let facts = match frame {
        FrameContract::AbiPrivateLocals => analyze_verified_with_abi_stack(f, abi)?,
        FrameContract::StrictFlatMemory => super::analyze_verified(f)?,
    }.definition_known_bits();
    Ok(ir_passes::clean_with_pack_sources(f, source, &facts, packs)?.provenance)
}

/// Counts exclude terminators. Both alternatives start from the *same* canonical IR;
/// neither mutates the function whose provenance the inspector presents.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SaturationCounts {
    pub canonical: usize,
    pub unconditional: usize,
    pub guided: usize,
}

impl fmt::Display for SaturationCounts {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "L1 ops: canonical {}, egglog {}, definition-fact egglog {}", self.canonical, self.unconditional, self.guided)
    }
}

pub fn compare_saturation(f: &Function) -> Result<SaturationCounts, String> {
    let count = |body: &Function| body.blocks.iter().map(|b| b.insts.len()).sum();
    let guided = count(&optimize_with_facts(f.clone())?);
    let mut plain = f.clone();
    saturate::saturate(&mut plain)?;
    simplify(&mut plain)?;
    verify(&plain)?;
    Ok(SaturationCounts { canonical: count(f), unconditional: count(&plain), guided })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;
    use ir_core::ast::{BlockId, Operand, Width};

    #[test]
    fn abi_stack_facts_follow_reads_not_calls_or_register_names() -> Result<(), String> {
        let f = parse("fn @stack_reads(%replacement: bv32) -> (bv32, bv32, bv32, bv32, bv32) {
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %odd: bv32 = sub %sp, 13:bv32
                write_reg[4, bv32] %odd
                %frame: bv32 = sub %sp, 24:bv32
                write_reg[13, bv32] %frame
                call 0:bv32, 0x1000:bv32, resume(%odd)
            resume(%snapshot: bv32):
                %post_call: bv32 = read_reg[13, bv32]
                %saved: bv32 = read_reg[4, bv32]
                write_reg[13, bv32] %saved
                %copied: bv32 = read_reg[13, bv32]
                barrier[fence]
                %clobbered: bv32 = read_reg[13, bv32]
                write_reg[13, bv32] %snapshot
                %restored: bv32 = read_reg[13, bv32]
                write_reg[13, bv32] %replacement
                %overwritten: bv32 = read_reg[13, bv32]
                ret %post_call, %copied, %clobbered, %restored, %overwritten
        }")?;
        let abi = Abi { call_return_stack_adjust: 6, ..arch_common::abi::AAPCS };
        let bits = analyze_verified_with_abi_stack(&f, &abi)?.definition_known_bits();
        let read = |i: usize| bits.get(&f.blocks[1].insts[i].results[0].id).copied();
        assert_eq!(read(0), Some(KnownBits { zero: 1, one: 6 })); // -24 + 6
        assert_eq!(read(3), Some(KnownBits { zero: 4, one: 3 })); // -13
        assert_eq!(read(5), None);
        assert_eq!(read(7), read(3));
        assert_eq!(read(9), None);
        Ok(())
    }

    #[test]
    fn amd64_stack_residues_include_the_entry_push_and_return_adjustment() -> Result<(), String> {
        let f = parse("fn @stack_reads() -> bv64 {
            entry:
                %sp: bv64 = read_reg[4, bv64]
                %frame: bv64 = sub %sp, 16:bv64
                write_reg[4, bv64] %frame
                call 0:bv32, 0x1000:bv64, resume
            resume:
                %restored: bv64 = read_reg[4, bv64]
                ret %restored
        }")?;
        for abi in [&arch_common::abi::SYSV, &arch_common::abi::WIN64] {
            let bits = analyze_verified_with_abi_stack(&f, abi)?.definition_known_bits();
            assert_eq!(bits[&f.blocks[0].insts[0].results[0].id], KnownBits { zero: 7, one: 8 });
            assert_eq!(bits[&f.blocks[1].insts[0].results[0].id], KnownBits { zero: 15, one: 0 });
        }
        Ok(())
    }

    #[test]
    fn call_adjustment_and_alignment_use_the_pointer_width() -> Result<(), String> {
        let f = parse("fn @narrow() -> (bv8) {
            entry:
                %sp: bv8 = read_reg[13, bv8]
                %frame: bv8 = sub %sp, 10:bv8
                write_reg[13, bv8] %frame
                call 0:bv32, 1:bv8, resume
            resume:
                %sp8: bv8 = read_reg[13, bv8]
                ret %sp8
        }")?;
        let abi = Abi {
            pointer_width: Width::B8,
            stack_alignment: 512,
            call_return_stack_adjust: 261,
            ..arch_common::abi::AAPCS
        };
        let bits = analyze_verified_with_abi_stack(&f, &abi)?.definition_known_bits();
        let insts = &f.blocks[1].insts;
        // The aligned entry has all eight bits clear; -10 + 261 == 251 mod 256.
        assert_eq!(bits[&insts[0].results[0].id], KnownBits { zero: 4, one: 251 });
        let wider = Abi { pointer_width: Width::B16, ..abi };
        assert!(analyze_verified_with_abi_stack(&f, &wider)?.definition_known_bits().is_empty());
        Ok(())
    }

    #[test]
    fn a_backedge_with_a_replacement_sp_invalidates_the_read() -> Result<(), String> {
        let f = parse("fn @loop(%again: bv1, %replacement: bv32) -> (bv32) {
            entry:
                call 0:bv32, 0x1000:bv32, resume
            resume:
                %sp: bv32 = read_reg[13, bv32]
                br_if %again, replace, done
            replace:
                write_reg[13, bv32] %replacement
                jump resume
            done:
                ret %sp
        }")?;
        let bits = analyze_verified_with_abi_stack(&f, &arch_common::abi::AAPCS)?.definition_known_bits();
        assert!(!bits.contains_key(&f.blocks[1].insts[0].results[0].id));
        Ok(())
    }

    #[test]
    fn definition_masks_do_not_leak_facts_from_a_use() -> Result<(), String> {
        let f = parse("fn @guard(%x: bv8) -> (bv8) {
            entry:
                %masked: bv8 = and %x, 15:bv8
                %test: bv1 = ult %masked, 4:bv8
                br_if %test, small(%masked), other
            small(%arg: bv8):
                ret %arg
            other:
                ret %masked
        }")?;
        let a = analyze(&f)?;
        let known = a.definition_known_bits();
        assert!(!known.contains_key(&f.params[0].id));
        assert_eq!(known[&f.blocks[0].insts[0].results[0].id].zero, 0xf0);
        assert_eq!(known[&f.blocks[1].params[0].id].zero, 0xfc);
        Ok(())
    }

    #[test]
    fn bv1_bitwise_condition_is_not_an_ordering_comparison() -> Result<(), String> {
        // x=y=1 reaches yes. Treating `and` as an ordered comparison once
        // marked that arm impossible, making otherwise valid SSA facts unsafe.
        let f = parse("fn @bits(%x: bv1) -> (bv1) {
            entry:
                %c: bv1 = and %x, %x
                br_if %c, yes, no
            yes:
                ret %x
            no:
                ret 0:bv1
        }")?;
        let a = analyze(&f)?;
        assert!(a.operand(BlockId(1), &Operand::Value(f.params[0].id)).expect("reachable true edge").contains(1));
        assert!(a.reachable(BlockId(2)));
        Ok(())
    }
}
