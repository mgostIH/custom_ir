use ir_analysis::discover::{IndirectRequest, IndirectResolver, IndirectTargets};
use ir_core::{ast::*, provenance::Address};
use ir_sat::{Aig, Cdcl, Lit, Word, blast};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
};

/// Enumerate a small overapproximation of (context, target) jointly, not a few random PCs.
/// Instructions in the exit block retain their exact total bitvector semantics. A phi,
/// incoming SSA definition, memory load or other event is a free word, shared at all uses
/// of that SSA result. Dropping path constraints this way can add possibilities, never
/// remove one. Publish no candidates unless the entire projection fits the requested cap.
#[derive(Default)]
pub struct SatResolver;

fn unknown() -> IndirectTargets {
    IndirectTargets {
        targets: vec![],
        exhaustive: false,
    }
}

fn word<'a>(words: &'a BTreeMap<ValueId, Word>, arg: &Operand) -> Result<Cow<'a, [Lit]>, String> {
    match arg {
        Operand::Value(id) => words
            .get(id)
            .map(|w| Cow::Borrowed(w.as_slice()))
            .ok_or_else(|| format!("missing SAT operand %{}", id.0)),
        Operand::Imm(bits) => Ok(Cow::Owned(Aig::constant(bits))),
    }
}

impl IndirectResolver for SatResolver {
    fn resolve(&mut self, r: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
        // Bounded by expression size as well as result cardinality; large or wide queries
        // remain unresolved, not partially linked. Skip dispatch on an unconstrained return.
        const MAX_OPS: usize = 96;
        const MAX_GATES: usize = 24_000;
        let cap = r.max_targets.min(32);
        if cap == 0 {
            return Ok(unknown());
        }
        let body = &r.function.blocks[r.block.0 as usize];
        let mut needed = BTreeSet::new();
        let mut leaves = BTreeSet::new();
        let mut selected = Vec::new();
        let mark = |set: &mut BTreeSet<ValueId>, arg: &Operand| {
            if let Operand::Value(id) = arg {
                set.insert(*id);
            }
        };
        for arg in [r.context, r.target] {
            mark(&mut needed, arg);
        }
        for inst in body.insts.iter().rev() {
            if !inst.results.iter().any(|b| needed.contains(&b.id)) {
                continue;
            }
            if inst.op.is_total_pure() {
                if selected.len() >= MAX_OPS
                    || inst.results.iter().any(|r| r.width.bits() > 64)
                    || inst
                        .args
                        .iter()
                        .any(|a| matches!(a,Operand::Imm(b) if b.width().bits()>64))
                {
                    return Ok(unknown());
                }
                selected.push(inst);
                for b in &inst.results {
                    needed.remove(&b.id);
                }
                for arg in &inst.args {
                    mark(&mut needed, arg);
                }
            } else {
                for b in &inst.results {
                    if needed.remove(&b.id) {
                        leaves.insert(b.id);
                    }
                }
            }
        }
        if selected.is_empty() {
            return Ok(unknown());
        }
        leaves.append(&mut needed);
        let mut aig = Aig::default();
        let mut words = BTreeMap::new();
        for b in r
            .function
            .params
            .iter()
            .chain(r.function.blocks.iter().flat_map(|b| {
                b.params
                    .iter()
                    .chain(b.insts.iter().flat_map(|i| &i.results))
            }))
        {
            if leaves.remove(&b.id) {
                if b.width.bits() > 64 {
                    return Ok(unknown());
                }
                words.insert(b.id, aig.fresh(b.width));
            }
            if leaves.is_empty() {
                break;
            }
        }
        for inst in selected.into_iter().rev() {
            // Verified total integer ops have at most three operands.
            let mut input = [const { Cow::Borrowed(&[] as &[Lit]) }; 3];
            for (dst, arg) in input.iter_mut().zip(&inst.args) {
                *dst = word(&words, arg)?;
            }
            let refs = input.each_ref().map(AsRef::as_ref);
            let outputs = blast(&mut aig, &inst.op, &refs[..inst.args.len()])?;
            drop(input);
            if aig.node_count() > MAX_GATES {
                return Ok(unknown());
            }
            words.extend(inst.results.iter().map(|b| b.id).zip(outputs));
        }
        let context = word(&words, r.context)?;
        let target = word(&words, r.target)?;
        if context.len() != 32 || target.len() > 64 {
            return Ok(unknown());
        }
        let mut solver = aig.encode::<Cdcl>()?;
        let mut targets = Vec::new();
        let mut exclude = Vec::with_capacity(context.len() + target.len());
        while let Some(model) = solver.solve(&[])? {
            if targets.len() == cap {
                return Ok(unknown());
            }
            targets.push(Address {
                context: ContextId(model.bits(&context).low_u64() as u32),
                pc: model.bits(&target).low_u64(),
            });
            exclude.clear();
            exclude.extend(
                context
                    .iter()
                    .chain(target.iter())
                    .filter(|lit| lit.as_const().is_none())
                    .map(|&lit| if model.get(lit) { !lit } else { lit }),
            );
            solver.add_clause(&exclude)?;
        }
        targets.sort_unstable();
        Ok(IndirectTargets {
            targets,
            exhaustive: true,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn model_blocking_keeps_mode_and_pc_correlated_and_rejects_partial_answers()
    -> Result<(), String> {
        let f = parse(
            "fn @jump(%x: bv32) -> () { entry:
            %bit: bv1 = trunc[bv1] %x
            %mode: bv32 = zext[bv32] %bit
            %target: bv32 = select %bit, 8192:bv32, 4096:bv32
            indirect_jump %mode, %target
        }",
        )?;
        let Term::IndirectJump { context, target } = &f.blocks[0].term else {
            panic!("indirect exit")
        };
        let a = Address {
            context: ContextId(0),
            pc: 4096,
        };
        let request = |max_targets| IndirectRequest {
            function: &f,
            block: BlockId(0),
            source: a,
            context,
            target,
            readonly: &[],
            max_targets,
        };
        let found = SatResolver.resolve(request(2))?;
        assert!(found.exhaustive);
        assert_eq!(
            found.targets,
            [
                a,
                Address {
                    context: ContextId(1),
                    pc: 8192
                }
            ]
        );
        let unknown = SatResolver.resolve(request(1))?;
        assert!(!unknown.exhaustive);
        assert!(unknown.targets.is_empty());
        Ok(())
    }
}
