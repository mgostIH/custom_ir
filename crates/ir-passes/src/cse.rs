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

#[cfg(test)]
mod tests {
    use super::local;
    use ir_core::{
        ast::{Bits, Function, Op, Operand, RegId, Width},
        text::parse,
        verify::verify,
    };
    use ir_eval::{Executable, Exit, memory::Ram};
    use std::collections::BTreeMap;

    type Observation = (Result<Exit, String>, Vec<u8>, BTreeMap<RegId, Bits>);

    fn observe(f: &Function, args: &[Bits]) -> Result<Observation, String> {
        let mut ram = Ram { base: 0x100, bytes: (0..16).collect(), ..Ram::default() };
        ram.regs.insert(RegId(3), Bits::from_u64(Width::B8, 0x5a));
        let exit = Executable::new(f)?.start(args)?.run(&mut ram, 64);
        Ok((exit, ram.bytes, ram.regs))
    }

    /// Run `local` and replay both versions on every argument tuple.
    fn replay_equal(source: &str, inputs: &[Vec<Bits>]) -> Result<Function, String> {
        let f = parse(source)?;
        let mut g = f.clone();
        local(&mut g);
        verify(&g)?;
        for args in inputs {
            assert_eq!(observe(&g, args)?, observe(&f, args)?, "args {args:?}\n{g}");
        }
        Ok(g)
    }

    fn byte_corners() -> impl Iterator<Item = u64> + Clone {
        [0, 1, 2, 0x7f, 0x80, 0x81, 0xaa, 0x55, 0xfe, 0xff].into_iter()
    }

    fn args(f: &Function) -> Vec<Vec<Operand>> {
        f.blocks.iter().flat_map(|b| &b.insts).map(|i| i.args.clone()).collect()
    }

    fn result(f: &Function, inst: usize, output: usize) -> Operand {
        Operand::Value(f.blocks[0].insts[inst].results[output].id)
    }

    #[test]
    fn multi_result_adc_and_sbb_alias_each_output_and_replay_identically() -> Result<(), String> {
        let source = "fn @flags(%a: bv8, %b: bv8, %c: bv1) -> (bv8, bv1, bv1, bv8, bv1, bv1) {
        entry:
            %s: bv8, %co: bv1, %v: bv1 = adc %a, %b, %c
            %t: bv8, %co2: bv1, %v2: bv1 = adc %a, %b, %c
            %d: bv8, %bo: bv1, %w: bv1 = sbb %a, %b, %c
            %e: bv8, %bo2: bv1, %w2: bv1 = sbb %a, %b, %c
            %x: bv8 = xor %t, %e
            %y: bv1 = xor %co2, %bo2
            %z: bv1 = and %v2, %w2
            ret %x, %y, %z, %s, %co, %w
        }";
        let mut inputs = Vec::new();
        for a in byte_corners() {
            for b in byte_corners() {
                for c in 0..2 {
                    inputs.push(vec![
                        Bits::from_u64(Width::B8, a),
                        Bits::from_u64(Width::B8, b),
                        Bits::from_u64(Width::B1, c),
                    ]);
                }
            }
        }
        let g = replay_equal(source, &inputs)?;
        // Each duplicate output is redirected to the same output of its first instance.
        let first = |inst, out| result(&g, inst, out);
        assert_eq!(args(&g)[4..], [
            vec![first(0, 0), first(2, 0)],
            vec![first(0, 1), first(2, 1)],
            vec![first(0, 2), first(2, 2)],
        ], "\n{g}");
        Ok(())
    }

    #[test]
    fn duplicate_used_from_an_earlier_numbered_block_is_substituted() -> Result<(), String> {
        // bb1 is numbered before its dominator bb2, so its use is visited before
        // the alias exists; the second sweep must still redirect it.
        let source = "fn @order(%a: bv8, %b: bv8) -> (bv8) {
        entry:
            jump second
        use_late:
            %z: bv8 = add %dup, %a
            %q: bv8 = udiv %z, %dup
            ret %q
        second:
            %first: bv8 = mul %a, %b
            %dup: bv8 = mul %a, %b
            jump use_late
        }";
        let inputs: Vec<_> = byte_corners()
            .flat_map(|a| byte_corners().map(move |b| [a, b].map(|n| Bits::from_u64(Width::B8, n)).to_vec()))
            .collect();
        let g = replay_equal(source, &inputs)?;
        let first = Operand::Value(g.blocks[2].insts[0].results[0].id);
        let dup = Operand::Value(g.blocks[2].insts[1].results[0].id);
        let used: Vec<_> = g.blocks[1].insts.iter().flat_map(|i| &i.args).collect();
        assert!(used.contains(&&first) && !used.contains(&&dup), "\n{g}");
        Ok(())
    }

    #[test]
    fn state_accesses_and_faulting_fp_are_never_merged() -> Result<(), String> {
        let source = "fn @state(%a: bv32, %b: bv32, %rm: bv3) -> (bv8, bv8, bv8, bv8, bv32, bv32, bv5) {
        entry:
            %m1: bv8 = read_mem[bv8, le, align=1] 0x104:bv32
            write_mem[bv8, le, align=1] 0x104:bv32, 0x77:bv8
            %m2: bv8 = read_mem[bv8, le, align=1] 0x104:bv32
            %r1: bv8 = read_reg[3, bv8]
            write_reg[3, bv8] 0x11:bv8
            write_reg[3, bv8] 0x11:bv8
            %r2: bv8 = read_reg[3, bv8]
            %f1: bv32, %x1: bv5 = fdiv[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on] %a, %b, %rm
            %f2: bv32, %x2: bv5 = fdiv[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on] %a, %b, %rm
            ret %m1, %m2, %r1, %r2, %f1, %f2, %x2
        }";
        let word = |n| Bits::from_u64(Width::B32, n);
        let mut inputs = Vec::new();
        // 1.0/3.0, 0/0, x/0, and a subnormal operand that traps under this policy.
        for (a, b) in [(0x3f80_0000, 0x4040_0000), (0, 0), (0x3f80_0000, 0), (1, 0x3f80_0000)] {
            for rm in 0..5 {
                inputs.push(vec![word(a), word(b), Bits::from_u64(Width::B3, rm)]);
            }
        }
        let g = replay_equal(source, &inputs)?;
        assert_eq!(g, parse(source)?, "no state or FP operation may be shared");
        assert!(g.blocks[0].insts.iter().all(|i| !i.op.is_total_pure() || matches!(i.op, Op::Const(_))));
        Ok(())
    }
}
