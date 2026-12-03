//! The point at which a path-sensitive analysis may safely specialize *all* uses of SSA.
use super::{ValueAnalysis, analyze};
use ir_core::{ast::{Function, ValueId}, verify::verify};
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
    use ir_core::ast::{BlockId, Operand};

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
