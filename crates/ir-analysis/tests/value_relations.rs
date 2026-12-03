use ir_analysis::value::{Relation, analyze};
use ir_core::{
    ast::{Bits, BlockId, Function, Operand, ValueId, Width},
    provenance::Site,
    text::parse,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};

use Relation::{Eq, Ne, Sle, Slt, Ule, Ult};

const RELATIONS: [Relation; 6] = [Ult, Ule, Slt, Sle, Eq, Ne];

#[test]
fn comparisons_and_widened_flags_on_both_edges() -> Result<(), String> {
    for (op, direct, inverted, swap) in [
        ("ult", Ult, Ule, true),
        ("ule", Ule, Ult, true),
        ("slt", Slt, Sle, true),
        ("sle", Sle, Slt, true),
        ("eq", Eq, Ne, false),
        ("ne", Ne, Eq, false),
    ] {
        for (width, extra, cond, first_is_true) in [
            (8, "", "%flag", true),
            (8, "%test: bv1 = ne 0:bv8, %word", "%test", true),
            (8, "%test: bv1 = eq %word, 0:bv8", "%test", false),
            (8, "%test: bv1 = ne %word, 1:bv8", "%test", false),
            (128, "%test: bv1 = eq 1:bv128, %word", "%test", true),
        ] {
            let f = parse(&format!(
                "fn @compare(%a: bv4, %b: bv4) -> () {{
                entry:
                    %flag: bv1 = {op} %a, %b
                    %word: bv{width} = zext[bv{width}] %flag
                    {extra}
                    br_if {cond}, first, second
                first:
                    ret
                second:
                    ret
                }}"
            ))?;
            let a = f.params[0].id;
            let b = f.params[1].id;
            let values = analyze(&f)?;
            let (yes, no) = if first_is_true {
                (BlockId(1), BlockId(2))
            } else {
                (BlockId(2), BlockId(1))
            };
            let (lhs, rhs) = if swap { (b, a) } else { (a, b) };
            assert!(values.relation(yes, a, b, direct), "{op}, {extra}");
            assert!(values.relation(no, lhs, rhs, inverted), "{op}, {extra}");
            assert!(!values.relation(yes, lhs, rhs, inverted), "{op}, {extra}");
            assert_eq!(values.relations(BlockId(0)).count(), 0);
        }
    }

    let f = parse(
        "fn @boolean(%a: bv1, %b: bv1) -> () {
        entry:
            %flag: bv1 = xor %a, %b
            %word: bv8 = zext[bv8] %flag
            %test: bv1 = eq %word, 0:bv8
            br_if %test, yes, no
        yes:
            ret
        no:
            ret
        }",
    )?;
    let values = analyze(&f)?;
    for id in [1, 2] {
        let block = BlockId(id);
        assert!(values.reachable(block));
        assert_eq!(values.relations(block).count(), 0);
    }
    Ok(())
}

#[test]
fn joins_preserve_common_implications_through_phi_renames() -> Result<(), String> {
    let f = parse(
        "fn @join(%a: bv4, %b: bv4, %c: bv4, %which: bv1) -> () {
        entry:
            br_if %which, strict, weak
        strict:
            %left: bv4 = add %a, 0:bv4
            %lt: bv1 = ult %left, %b
            br_if %lt, join(%left, %b), reject
        weak:
            %right: bv4 = add %a, 0:bv4
            %le: bv1 = ule %right, %b
            br_if %le, join(%right, %b), reject
        join(%x: bv4, %y: bv4):
            %ceiling: bv1 = ule %y, %c
            br_if %ceiling, check, reject
        check:
            %different: bv1 = ne %x, %c
            br_if %different, lower, equal
        lower:
            %bad: bv1 = ule %c, %x
            br_if %bad, impossible, reject
        equal:
            ret
        impossible:
            ret
        reject:
            ret
        }",
    )?;
    let values = analyze(&f)?;
    let join = BlockId(3);
    let check = BlockId(4);
    let lower = BlockId(5);
    let equal = BlockId(6);
    let impossible = BlockId(7);
    let [x, y] = [f.blocks[3].params[0].id, f.blocks[3].params[1].id];
    let b = f.params[1].id;
    let c = f.params[2].id;
    assert!(values.relation(join, x, y, Ule));
    assert!(!values.relation(join, x, y, Ult));
    assert!(values.relation(join, y, b, Eq));
    assert!(values.relation(check, x, c, Ule));
    assert!(values.relation(lower, x, c, Ult));
    assert!(values.relation(lower, c, x, Ne));
    assert!(values.relation(equal, c, x, Eq));
    assert!(values.relation(equal, x, c, Sle));
    assert_eq!(
        values.upper_bounds(lower, x).collect::<Vec<_>>(),
        vec![(Ult, c), (Ule, b), (Ule, y)],
    );
    assert!(!values.reachable(impossible));
    assert!(!values.relation(impossible, x, x, Eq));
    assert_eq!(values.upper_bounds(impossible, x).count(), 0);
    assert_eq!(values.relations(impossible).count(), 0);
    let left = f.blocks[1].insts[0].results[0].id;
    assert!(!values.relation(join, left, left, Eq));
    assert_eq!(values.upper_bounds(join, left).count(), 0);
    assert_eq!(values.relations(BlockId(99)).count(), 0);
    Ok(())
}

#[test]
fn add_sub_only_order_values_in_the_non_wrapping_order() -> Result<(), String> {
    let umax = u64::MAX;
    let smax = i64::MAX as u64;
    let smin = 1u64 << 63;
    for (op, base, amount, commuted, unsigned, signed) in [
        ("add", umax, 1, false, false, true),
        ("sub", 0, 1, false, false, true),
        ("add", smax, 1, true, true, false),
        ("sub", smin, 1, false, true, false),
        ("add", smin, 1, false, true, true),
        ("sub", umax, 1, false, true, true),
        ("add", 0, smin, false, true, false),
        ("sub", smin, smin, false, true, false),
        ("add", 0, 0, true, false, false),
    ] {
        let args = if commuted { format!("{amount}:bv64, %x") } else { format!("%x, {amount}:bv64") };
        let f = parse(&format!(
            "fn @offset() -> () {{
            entry:
                %x: bv64 = const {base}
                %y: bv64 = {op} {args}
                ret
            }}"
        ))?;
        let x = f.blocks[0].insts[0].results[0].id;
        let y = f.blocks[0].insts[1].results[0].id;
        let (lo, hi) = if op == "sub" { (y, x) } else { (x, y) };
        let values = analyze(&f)?;
        assert_eq!(values.relation(BlockId(0), lo, hi, Ult), unsigned, "{op} {base} {amount}");
        assert_eq!(values.relation(BlockId(0), lo, hi, Slt), signed, "{op} {base} {amount}");
    }
    Ok(())
}

#[test]
fn a_unit_step_moves_a_strict_bound_to_a_non_strict_bound() -> Result<(), String> {
    for (op, cmp, base, subtract, bound) in [
        ("add", "ult", u64::MAX - 2, false, Ule),
        ("sub", "ult", 2, true, Ule),
        ("add", "slt", i64::MAX as u64 - 2, false, Sle),
        ("sub", "slt", (i64::MIN + 2) as u64, true, Sle),
    ] {
        for amount in [1, 2] {
            let args = if subtract { "%limit, %base" } else { "%base, %limit" };
            let f = parse(&format!(
                "fn @adjacent(%limit: bv64) -> () {{
                entry:
                    %x: bv64 = const {base}
                    %z: bv64 = {op} %x, {amount}:bv64
                    jump compare(%x, %z)
                compare(%base: bv64, %step: bv64):
                    %test: bv1 = {cmp} {args}
                    br_if %test, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            let limit = f.params[0].id;
            let step = f.blocks[1].params[1].id;
            let (lhs, rhs) = if subtract { (limit, step) } else { (step, limit) };
            assert!(values.reachable(BlockId(2)));
            assert_eq!(values.relation(BlockId(2), lhs, rhs, bound), amount == 1, "{op} {amount} under {cmp}");
            assert!(!values.relation(BlockId(3), lhs, rhs, bound));
        }
    }
    Ok(())
}

#[test]
fn narrowing_recovers_an_invariant_established_on_both_loop_edges() -> Result<(), String> {
    let f = parse(
        "fn @narrow(%x: bv8, %y: bv8) -> () {
        entry:
            %valid: bv1 = ult %x, %y
            br_if %valid, header(1:bv8), reject
        header(%i: bv8):
            %more: bv1 = ult %i, 9:bv8
            br_if %more, body, done
        body:
            %next: bv8 = add %i, 1:bv8
            %still_valid: bv1 = ult %x, %y
            br_if %still_valid, header(%next), reject
        done:
            ret
        reject:
            ret
        }",
    )?;
    let values = analyze(&f)?;
    let x = f.params[0].id;
    let y = f.params[1].id;
    let i = f.blocks[1].params[0].id;
    assert!(values.relation(BlockId(1), x, y, Ult));
    assert!(values.relation(BlockId(3), x, y, Ult));
    assert_eq!(
        values.operand(BlockId(1), &Operand::Value(i)).and_then(|v| v.unsigned()),
        Some((1, 9)),
    );
    Ok(())
}

#[test]
fn an_oversized_order_degrades_to_top_without_losing_scalar_bounds() -> Result<(), String> {
    use std::fmt::Write;
    let mut source = String::from(
        "fn @large(%seed: bv8) -> () {\nentry:\n%v0: bv8 = and %seed, 7:bv8\n",
    );
    for i in 1..40 {
        writeln!(source, "%v{i}: bv8 = add %v{}, 1:bv8", i - 1).expect("String write");
    }
    source.push_str("ret\n}");
    let f = parse(&source)?;
    let values = analyze(&f)?;
    let last = f.blocks[0].insts[39].results[0].id;
    assert_eq!(values.relations(BlockId(0)).count(), 0);
    assert_eq!(
        values.operand(BlockId(0), &Operand::Value(last)).and_then(|v| v.unsigned()),
        Some((39, 46)),
    );
    Ok(())
}

struct NoEvents;

impl MachineEnv for NoEvents {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Err(format!("unexpected event in integer relation test: {event:?}"))
    }
}

fn concrete_relation(a: &Bits, b: &Bits, rel: Relation) -> bool {
    assert_eq!(a.width(), b.width());
    let msb = a.width().bits() - 1;
    let (unsigned, a_negative, b_negative) = match (a.as_biguint(), b.as_biguint()) {
        (Some(a), Some(b)) => (a.cmp(b), a.bit(msb.into()), b.bit(msb.into())),
        (None, None) => {
            let (a, b) = (a.low_u64(), b.low_u64());
            (a.cmp(&b), a >> msb != 0, b >> msb != 0)
        }
        _ => unreachable!("equal widths have equal representation"),
    };
    let signed = b_negative.cmp(&a_negative).then(unsigned);
    match rel {
        Ult => unsigned.is_lt(),
        Ule => unsigned.is_le(),
        Slt => signed.is_lt(),
        Sle => signed.is_le(),
        Eq => a == b,
        Ne => a != b,
    }
}

fn all_ids(f: &Function) -> Vec<ValueId> {
    f.params
        .iter()
        .chain(f.blocks.iter().flat_map(|b| &b.params))
        .chain(f.blocks.iter().flat_map(|b| b.insts.iter().flat_map(|i| &i.results)))
        .map(|x| x.id)
        .collect()
}

fn check_concrete(f: &Function, inputs: impl IntoIterator<Item = Vec<Bits>>, max_steps: usize) -> Result<(), String> {
    let analysis = analyze(f)?;
    let ids = all_ids(f);
    let mut facts = vec![Vec::new(); f.blocks.len()];
    for (index, facts) in facts.iter_mut().enumerate() {
        let block = BlockId(index as u32);
        facts.extend(analysis.relations(block));
        for &lhs in &ids {
            for (rel, rhs) in analysis.upper_bounds(block, lhs) {
                assert!(analysis.relation(block, lhs, rhs, rel));
            }
            for &rhs in &ids {
                for rel in RELATIONS {
                    if analysis.relation(block, lhs, rhs, rel) {
                        facts.push((lhs, rhs, rel));
                    }
                }
            }
        }
        facts.sort_unstable();
        facts.dedup();
    }
    let executable = Executable::new(f)?;
    let mut visited = vec![false; f.blocks.len()];
    for args in inputs {
        let mut machine = executable.start(&args)?;
        let mut returned = false;
        for _ in 0..max_steps {
            if let Some(Site::Term(block)) = machine.site() {
                visited[block.0 as usize] = true;
                assert!(analysis.reachable(block), "{block:?}, {args:?}");
                for &(lhs, rhs, rel) in &facts[block.0 as usize] {
                    let a = machine.value(lhs).expect("relation lhs in scope");
                    let b = machine.value(rhs).expect("relation rhs in scope");
                    assert!(concrete_relation(a, b, rel), "{block:?}, {lhs:?} {rel:?} {rhs:?}: {a:?}, {b:?} with {args:?}");
                }
            }
            if let Step::Exit(Exit::Return(_)) = machine.step(&mut NoEvents)? {
                returned = true;
                break;
            }
        }
        assert!(returned, "the concrete loop must terminate: {args:?}");
    }
    for (idx, reached) in visited.into_iter().enumerate() {
        assert_eq!(analysis.reachable(BlockId(idx as u32)), reached, "reachability at block {idx}");
    }
    Ok(())
}

#[test]
fn exhaustive_small_width_loops_cover_wrap_borrow_and_signed_extremes() -> Result<(), String> {
    for bits in 2u16..=4 {
        let width = Width::new(bits).expect("nonzero sample width");
        let max = (1 << bits) - 1;
        let f = parse(&format!(
            "fn @loop(%a: {width}, %b: {width}) -> () {{
            entry:
                jump header(0:{width}, %a, %b)
            header(%i: {width}, %x: {width}, %y: {width}):
                %more: bv1 = ult %i, {max}:{width}
                br_if %more, body, done
            body:
                %next: {width} = add %i, 1:{width}
                %previous: {width} = sub %i, 1:{width}
                %inc: {width} = add %x, 1:{width}
                %dec: {width} = sub %y, 1:{width}
                %ascending: bv1 = slt %x, %y
                %word: bv8 = zext[bv8] %ascending
                %not: bv1 = eq 0:bv8, %word
                br_if %not, larger, smaller
            larger:
                %contradiction: bv1 = slt %x, %y
                br_if %contradiction, impossible, left(%inc, %dec)
            smaller:
                %moved: {width} = add %x, 1:{width}
                %same: bv1 = eq %x, %y
                br_if %same, impossible, right(%dec, %moved)
            left(%l: {width}, %r: {width}):
                %ult: bv1 = ult %l, %r
                br_if %ult, mix(%l, %r), mix(%r, %l)
            right(%first: {width}, %second: {width}):
                jump mix(%first, %second)
            mix(%p: {width}, %q: {width}):
                jump header(%next, %q, %p)
            impossible:
                ret
            done:
                ret
            }}"
        ))?;
        let inputs = (0..=max).flat_map(|a| {
            (0..=max).map(move |b| vec![Bits::from_u64(width, a), Bits::from_u64(width, b)])
        });
        check_concrete(&f, inputs, 256)?;
    }
    Ok(())
}

#[test]
fn self_edge_swap_never_preserves_a_relation_between_stale_parameters() -> Result<(), String> {
    let f = parse(
        "fn @swap(%x: bv3, %y: bv3) -> () {
        entry:
            %less: bv1 = ult %x, %y
            br_if %less, header(%x, %y), reject
        header(%a: bv3, %b: bv3):
            %ordered: bv1 = ult %a, %b
            br_if %ordered, header(%b, %a), done
        done:
            ret
        reject:
            ret
        }",
    )?;
    let inputs = (0..8).flat_map(|a| {
        (0..8).map(move |b| vec![Bits::from_u64(Width::B3, a), Bits::from_u64(Width::B3, b)])
    });
    check_concrete(&f, inputs, 16)
}

#[test]
fn phi_literals_use_guarded_live_ins_and_parallel_arguments() -> Result<(), String> {
    for (guard, literal, forward, reverse) in [
        ("ult 1:bv3, %x", 1, &[Ult, Ule][..], &[][..]),
        ("ule 1:bv3, %x", 1, &[Ule], &[]),
        ("ult %x, 6:bv3", 6, &[], &[Ult, Ule]),
        ("ule %x, 6:bv3", 6, &[], &[Ule]),
        ("slt 6:bv3, %x", 6, &[Slt, Sle], &[]),
        ("sle 6:bv3, %x", 6, &[Sle], &[]),
        ("slt %x, 5:bv3", 5, &[], &[Slt, Sle]),
        ("sle %x, 5:bv3", 5, &[], &[Sle]),
        ("ule %x, 1:bv3", 7, &[Slt, Sle], &[Ult, Ule]),
    ] {
        for parallel in [false, true] {
            let args = format!("{literal}:bv3, 5:bv4, 1:bv128, 0x10000000000000001:bv128");
            let (target, pass, params) = if parallel {
                ("pass".into(), format!("pass:\n jump bound({args}, %x)"), ", %copy: bv3")
            } else {
                (format!("bound({args})"), String::new(), "")
            };
            let f = parse(&format!(
                "fn @immediate(%x: bv3) -> () {{
                entry:
                    %check: bv1 = {guard}
                    br_if %check, {target}, reject
                {pass}
                bound(%k: bv3, %wrong_width: bv4, %wide: bv128, %other_wide: bv128{params}):
                    ret
                reject:
                    ret
                }}"
            ))?;
            let index = 1 + usize::from(parallel);
            let block = BlockId(index as u32);
            let params = &f.blocks[index].params;
            let k = params[0].id;
            let x = if parallel { params[4].id } else { f.params[0].id };
            let analysis = analyze(&f)?;
            let signed = guard.starts_with('s');
            let relations = |a, b| {
                [Ult, Ule, Slt, Sle]
                    .into_iter()
                    .filter(|&rel| (literal == 7 || signed == matches!(rel, Slt | Sle)) && analysis.relation(block, a, b, rel))
                    .collect::<Vec<_>>()
            };
            assert_eq!(relations(k, x), forward, "{guard}");
            assert_eq!(relations(x, k), reverse, "{guard}");
            assert!(analysis.relations(block).all(|(a, b, _)| {
                !params[1..4].iter().any(|p| p.id == a || p.id == b)
            }));
            check_concrete(
                &f,
                (0..8).map(|x| vec![Bits::from_u64(Width::B3, x)]),
                16,
            )?;
        }
    }
    Ok(())
}

#[test]
fn a_wrapping_self_edge_compares_a_literal_to_the_old_parameter() -> Result<(), String> {
    let f = parse(
        "fn @wrap_parallel() -> () {
        entry:
            jump header(7:bv3, 0:bv3)
        header(%a: bv3, %b: bv3):
            %inc: bv3 = add %a, 1:bv3
            %wrapped: bv1 = ult %inc, %a
            br_if %wrapped, header(0:bv3, %a), done
        done:
            ret
        }",
    )?;
    let analysis = analyze(&f)?;
    let a = f.blocks[1].params[0].id;
    let b = f.blocks[1].params[1].id;
    // Arrivals are (7, 0) and (0, 7). Reading the newly bound %a
    // when binding %b would instead publish the false relation b <= a.
    assert!(!analysis.relation(BlockId(1), b, a, Ule));
    assert!(!analysis.relation(BlockId(1), a, b, Ule));
    check_concrete(&f, [vec![]], 16)
}

#[test]
fn scalar_widening_keeps_an_inductive_bound_in_dominated_blocks() -> Result<(), String> {
    let f = parse(
        "fn @scan(%limit: bv8) -> () {
        entry:
            %empty: bv1 = ule %limit, 0:bv8
            br_if %empty, done, header(0:bv8, %limit)
        header(%i: bv8, %n: bv8):
            jump first
        first:
            jump second
        second:
            %next: bv8 = add %i, 1:bv8
            %more: bv1 = ult %next, %n
            br_if %more, header(%next, %n), done
        done:
            ret
        }",
    )?;
    let facts = analyze(&f)?;
    let i = f.blocks[1].params[0].id;
    let n = f.blocks[1].params[1].id;
    for block in [1, 2, 3] {
        assert!(facts.relation(BlockId(block), i, n, Ult), "block {block}");
    }
    // Include a bound large enough to trigger widening and the unsigned
    // maximum, where an erroneously wrapping index would not terminate.
    check_concrete(
        &f,
        [0, 1, 9, 255].map(|n| vec![Bits::from_u64(Width::B8, n)]),
        1600,
    )
}

#[test]
fn guarded_branch_bit_can_order_an_immediate_phi() -> Result<(), String> {
    let f = parse(
        "fn @branch_bit(%set: bv1) -> () {
        entry:
            br_if %set, yes(0:bv1), no
        yes(%zero: bv1):
            ret
        no:
            ret
        }",
    )?;
    let set = f.params[0].id;
    let zero = f.blocks[1].params[0].id;
    let facts = analyze(&f)?;
    assert!(facts.relation(BlockId(1), zero, set, Ult));
    assert!(facts.relation(BlockId(1), set, zero, Slt));
    check_concrete(&f, [0, 1].map(|b| vec![Bits::from_u64(Width::B1, b)]), 8)
}
