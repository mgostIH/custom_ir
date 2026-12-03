//! Share only total, deterministic expressions, never architectural or potentially faulting FP ops.
use ir_core::ast::{Binding, Function, Operand, ValueId};
use std::collections::{HashMap, hash_map::Entry};

fn replace(arg: &mut Operand, aliases: &HashMap<ValueId, ValueId>) {
    if let Operand::Value(id) = arg && let Some(&first) = aliases.get(id) { *id = first; }
}

/// The first instruction in a block dominates every later identical expression.
/// Keep instruction sites stable here: `simplify_tracked` will drop unused duplicates.
/// In particular a multi-result expression has a separate alias for each output.
pub(super) fn local(f: &mut Function) {
    let mut aliases = HashMap::new();
    for block in &mut f.blocks {
        let mut available: HashMap<_, &[Binding]> = HashMap::new();
        for inst in &mut block.insts {
            for arg in &mut inst.args { replace(arg, &aliases); }
            if inst.op.is_total_pure() {
                match available.entry((&inst.op, inst.args.as_slice())) {
                    Entry::Vacant(slot) => { slot.insert(inst.results.as_slice()); }
                    Entry::Occupied(slot) => {
                        for (dup, first) in inst.results.iter().zip(*slot.get()) {
                            aliases.insert(dup.id, first.id);
                        }
                    }
                }
            }
        }
    }
    if !aliases.is_empty() {
        // Numbered block order isn't dominance order. A use in an earlier numbered
        // successor still needs substitution; representatives are never aliases.
        for block in &mut f.blocks {
            for inst in &mut block.insts {
                for arg in &mut inst.args { replace(arg, &aliases); }
            }
            block.term.visit_operands_mut(|arg| replace(arg, &aliases));
        }
    }
}
