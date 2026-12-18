//! Share only total, deterministic expressions, never architectural or potentially faulting FP ops.
use ir_core::ast::{Function, Op, Operand, ValueId};
use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};

type Aliases = HashMap<ValueId, ValueId>;

/// Representatives are never aliases, so one lookup is final.
fn resolve(id: ValueId, aliases: &Aliases) -> ValueId {
    aliases.get(&id).copied().unwrap_or(id)
}

fn key(op: &Op, args: &[Operand], aliases: &Aliases) -> u64 {
    let mut h = DefaultHasher::new();
    op.hash(&mut h);
    for arg in args {
        match arg {
            Operand::Value(id) => {
                h.write_u8(0);
                resolve(*id, aliases).hash(&mut h);
            }
            Operand::Imm(bits) => {
                h.write_u8(1);
                bits.hash(&mut h);
            }
        }
    }
    h.finish()
}

fn same_args(a: &[Operand], b: &[Operand], aliases: &Aliases) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|pair| match pair {
        (Operand::Value(x), Operand::Value(y)) => resolve(*x, aliases) == resolve(*y, aliases),
        (Operand::Imm(x), Operand::Imm(y)) => x == y,
        (Operand::Value(_), Operand::Imm(_)) | (Operand::Imm(_), Operand::Value(_)) => false,
    })
}

/// Preorder intervals of the dominator tree given by `idom` (the entry is its
/// own dominator, `usize::MAX` marks an unreachable block): `a` dominates `b`
/// exactly when `b`'s preorder number lies in `a`'s interval.
fn intervals(idom: &[usize]) -> Vec<(usize, usize)> {
    let n = idom.len();
    let mut first = vec![0usize; n + 1];
    for (b, &d) in idom.iter().enumerate() {
        if d != usize::MAX && d != b {
            first[d + 1] += 1;
        }
    }
    for b in 0..n {
        first[b + 1] += first[b];
    }
    let mut next = first.clone();
    let mut children = vec![0usize; first[n]];
    for (b, &d) in idom.iter().enumerate() {
        if d != usize::MAX && d != b {
            children[next[d]] = b;
            next[d] += 1;
        }
    }
    let mut range = vec![(usize::MAX, 0); n];
    let mut count = 0;
    let mut stack = vec![(0usize, first[0])];
    range[0].0 = 0;
    while let Some((block, child)) = stack.last_mut() {
        if *child < first[*block + 1] {
            let c = children[*child];
            *child += 1;
            count += 1;
            range[c].0 = count;
            stack.push((c, first[c]));
        } else {
            range[*block].1 = count;
            stack.pop();
        }
    }
    range
}

/// Redirect every use of a total pure expression to an identical one that
/// dominates it: earlier in the same block, or in a dominating block. A
/// multi-result expression has a separate alias for each output. Instruction
/// sites stay: `simplify_tracked` drops the unused duplicates. `order` is a
/// reverse postorder of the reachable blocks (a dominator precedes every block
/// it dominates). Returns whether any use changed.
pub(super) fn dominated(f: &mut Function, order: &[usize], idom: &[usize], mut substituted: impl FnMut(ValueId)) -> bool {
    let range = intervals(idom);
    let dominates = |a: usize, b: usize| range[a].0 <= range[b].0 && range[b].0 <= range[a].1;
    let mut aliases = Aliases::new();
    let mut table: HashMap<u64, Vec<(usize, usize)>> = HashMap::new();
    for &block in order {
        for (index, inst) in f.blocks[block].insts.iter().enumerate() {
            if !inst.op.is_total_pure() {
                continue;
            }
            let candidates = table.entry(key(&inst.op, &inst.args, &aliases)).or_default();
            let found = candidates.iter().copied().find(|&(b, i)| {
                let first = &f.blocks[b].insts[i];
                dominates(b, block) && first.op == inst.op && same_args(&first.args, &inst.args, &aliases)
            });
            if let Some((b, i)) = found {
                for (dup, first) in inst.results.iter().zip(&f.blocks[b].insts[i].results) {
                    aliases.insert(dup.id, first.id);
                }
            } else {
                candidates.push((block, index));
            }
        }
    }
    if aliases.is_empty() {
        return false;
    }
    let mut changed = false;
    let mut replace = |arg: &mut Operand| {
        if let Operand::Value(id) = arg
            && let Some(&first) = aliases.get(id)
        {
            substituted(*id);
            *id = first;
            changed = true;
        }
    };
    // Numbered block order isn't dominance order: substitute in every block.
    for block in &mut f.blocks {
        for inst in &mut block.insts {
            inst.args.iter_mut().for_each(&mut replace);
        }
        block.term.visit_operands_mut(&mut replace);
    }
    changed
}

#[cfg(test)]
mod tests {
    use crate::simplify::Cfg;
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

    fn share(f: &mut Function) -> bool {
        let cfg = Cfg::new(f);
        super::dominated(f, &cfg.order, &cfg.idom(), |_| {})
    }

    /// Share and replay both versions on every argument tuple.
    fn replay_equal(source: &str, inputs: &[Vec<Bits>]) -> Result<Function, String> {
        let f = parse(source)?;
        let mut g = f.clone();
        share(&mut g);
        verify(&g)?;
        for args in inputs {
            assert_eq!(observe(&g, args)?, observe(&f, args)?, "args {args:?}\n{g}");
        }
        Ok(g)
    }

    fn byte_corners() -> impl Iterator<Item = u64> + Clone {
        [0, 1, 2, 0x7f, 0x80, 0x81, 0xaa, 0x55, 0xfe, 0xff].into_iter()
    }

    fn byte_pairs() -> Vec<Vec<Bits>> {
        byte_corners()
            .flat_map(|a| byte_corners().map(move |b| [a, b].map(|n| Bits::from_u64(Width::B8, n)).to_vec()))
            .collect()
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
        let g = replay_equal(source, &byte_pairs())?;
        let first = Operand::Value(g.blocks[2].insts[0].results[0].id);
        let dup = Operand::Value(g.blocks[2].insts[1].results[0].id);
        let used: Vec<_> = g.blocks[1].insts.iter().flat_map(|i| &i.args).collect();
        assert!(used.contains(&&first) && !used.contains(&&dup), "\n{g}");
        Ok(())
    }

    #[test]
    fn a_dominating_block_supplies_the_expression_but_a_sibling_does_not() -> Result<(), String> {
        // `%d` (bb `join`) is dominated by `entry`'s `%e`; `%l` and `%r` sit in
        // sibling arms, neither of which dominates the other or `join`.
        let source = "fn @arms(%a: bv8, %b: bv8) -> (bv8, bv8, bv8) {
        entry:
            %e: bv8 = and %a, %b
            %c: bv1 = ult %a, %b
            br_if %c, left, right
        left:
            %l: bv8 = sub %a, %b
            jump join(%l)
        right:
            %r: bv8 = sub %a, %b
            jump join(%r)
        join(%p: bv8):
            %d: bv8 = and %a, %b
            %s: bv8 = sub %a, %b
            ret %d, %s, %p
        }";
        let g = replay_equal(source, &byte_pairs())?;
        let entry = Operand::Value(g.blocks[0].insts[0].results[0].id);
        let ret = |n: usize| {
            let ir_core::ast::Term::Return(values) = &g.blocks[3].term else { panic!("unexpected terminator {:?}", g.blocks[3].term) };
            values[n].clone()
        };
        assert_eq!(ret(0), entry, "\n{g}");
        let own = Operand::Value(g.blocks[3].insts[1].results[0].id);
        assert_eq!(ret(1), own, "an arm's expression does not dominate the join\n{g}");
        // The right arm still passes its own value, not the left arm's.
        let right = Operand::Value(g.blocks[2].insts[0].results[0].id);
        assert!(g.blocks[2].term.edges().all(|e| e.args == [right.clone()]), "\n{g}");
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
