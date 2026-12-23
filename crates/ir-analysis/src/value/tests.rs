use super::AbsVal;
use super::analysis::{Scratch, ValueAnalysis};
use super::driver::{Budget, analyze_with_budget, narrow};
use super::inputs::{Assumptions, analyze};
use ir_core::ast::{Binary, Bits, BlockId, Op, Operand, ValueId, Width};
use ir_core::verify::verify;

use ir_core::text::parse;
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};

fn at(values: &ValueAnalysis, block: u32, id: ValueId) -> AbsVal {
    values
        .operand(BlockId(block), &Operand::Value(id))
        .expect("reachable operand")
}

#[test]
fn ordered_comparisons_refine_both_arms_against_ranges() -> Result<(), String> {
    // The known operand ranges over [8, 15] unsigned, or [-8, -1] signed.
    for (op, signed, reversed, yes, no) in [
        ("ult", false, false, (0, 14), (8, 255)),
        ("ult", false, true, (9, 255), (0, 15)),
        ("ule", false, false, (0, 15), (9, 255)),
        ("ule", false, true, (8, 255), (0, 14)),
        ("slt", true, false, (-128, -2), (-8, 127)),
        ("slt", true, true, (-7, 127), (-128, -1)),
        ("sle", true, false, (-128, -1), (-7, 127)),
        ("sle", true, true, (-8, 127), (-128, -2)),
    ] {
        let mask = if signed { 248 } else { 8 };
        let args = if reversed { "%known, %x" } else { "%x, %known" };
        let f = parse(&format!(
            "fn @range(%x: bv8, %raw: bv8) -> () {{
                entry:
                    %lo: bv8 = and %raw, 7:bv8
                    %known: bv8 = or %lo, {mask}:bv8
                    %cond: bv1 = {op} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
        ))?;
        let values = analyze(&f)?;
        let cond = f.blocks[0].insts[2].results[0].id;
        for (block, truth, want) in [(1, 1, yes), (2, 0, no)] {
            let value = at(&values, block, f.params[0].id);
            let got = if signed {
                value.signed()
            } else {
                value.unsigned().map(|(lo, hi)| (lo as i64, hi as i64))
            };
            assert_eq!(got, Some(want), "{op} (reversed={reversed}, arm={truth})");
            assert_eq!(at(&values, block, cond).unsigned(), Some((truth, truth)));
        }
    }
    Ok(())
}

#[test]
fn zero_extended_flags_refine_the_original_comparison() -> Result<(), String> {
    for (test, yes, no) in [
        ("eq %word, 0:bv64", (3, 255), (0, 2)),
        ("ne 0:bv64, %word", (0, 2), (3, 255)),
        ("eq %word, 1:bv64", (0, 2), (3, 255)),
        ("ne 1:bv64, %word", (3, 255), (0, 2)),
    ] {
        let f = parse(&format!(
            "fn @guard(%x: bv8) -> () {{
                entry:
                    %flag: bv1 = ult %x, 3:bv8
                    %word: bv64 = zext[bv64] %flag
                    %cond: bv1 = {test}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
        ))?;
        let values = analyze(&f)?;
        assert_eq!(at(&values, 1, f.params[0].id).unsigned(), Some(yes), "{test}");
        assert_eq!(at(&values, 2, f.params[0].id).unsigned(), Some(no), "{test}");
    }

    // The inverse of `zext arbitrary-byte != 0` is not that the byte is 1,
    // only that it is not zero.
    let f = parse(
        "fn @not_a_flag(%x: bv8) -> () {
            entry:
                %word: bv64 = zext[bv64] %x
                %cond: bv1 = ne %word, 0:bv64
                br_if %cond, yes, no
            yes:
                ret
            no:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    assert_eq!(
        at(&values, 1, f.params[0].id).unsigned(),
        Some((1, 255))
    );
    Ok(())
}

/// `(x & 0xfe00) == 0x4000` fixes bits 9..16 of `x` on the equal edge,
/// and a value computed from `x` before the branch follows.
#[test]
fn a_masked_equality_fixes_the_source_bits_and_its_earlier_users() -> Result<(), String> {
    let f = parse(
        "fn @flag(%x: bv32) -> () {
            entry:
                %wide: bv64 = zext[bv64] %x
                %small: bv1 = ult %x, 0x10000:bv32
                br_if %small, test, out
            test:
                %high: bv32 = and %x, 0xfe00:bv32
                %other: bv1 = ne %high, 0x4000:bv32
                br_if %other, out, inside
            inside:
                %off: bv64 = add %wide, 0xffffffffffffc000:bv64
                ret
            out:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    assert_eq!(at(&values, 2, f.params[0].id).unsigned(), Some((0x4000, 0x41ff)));
    let off = f.blocks[2].insts[0].results[0].id;
    assert_eq!(at(&values, 2, off).unsigned(), Some((0, 0x1ff)));
    Ok(())
}

/// A `cmov` lifts as a branch whose edge argument was computed before it:
/// the argument is recomputed under the edge's bound.
#[test]
fn an_edge_argument_computed_before_the_branch_takes_its_bound() -> Result<(), String> {
    let f = parse(
        "fn @select(%x: bv32) -> () {
            entry:
                %w: bv64 = zext[bv64] %x
                %twice: bv64 = shl %w, 1:bv64
                %three: bv64 = add %w, %twice
                %scaled: bv64 = shl %three, 3:bv64
                %address: bv64 = add %scaled, 0x200468:bv64
                %inside: bv1 = ult %x, 16:bv32
                br_if %inside, join(%address), join(0:bv64)
            join(%p: bv64):
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let p = f.blocks[1].params[0].id;
    assert_eq!(at(&values, 1, p).unsigned(), Some((0, 0x200468 + 15 * 24)));
    // Unrefined, the argument spans the whole 32-bit index.
    let address = f.blocks[0].insts[4].results[0].id;
    assert_eq!(at(&values, 0, address).unsigned(), Some((0x200468, 0x200468 + 0xffff_ffff * 24)));
    Ok(())
}

/// Facts that contradict a value computed before the branch prove the edge infeasible.
#[test]
fn derived_facts_that_contradict_the_source_close_the_edge() -> Result<(), String> {
    let f = parse(
        "fn @dead(%x: bv8) -> () {
            entry:
                %low: bv1 = ult %x, 0x10:bv8
                br_if %low, test, out
            test:
                %high: bv8 = and %x, 0xf0:bv8
                %set: bv1 = eq %high, 0x30:bv8
                br_if %set, never, out
            never:
                ret
            out:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    assert!(!values.reachable(BlockId(2)));
    assert!(values.reachable(BlockId(3)));
    Ok(())
}

/// A tested bit field fixes those bits of its source at their offset, and
/// a mask the edge knows as one constant counts as a constant mask.
#[test]
fn bit_fields_and_computed_masks_fix_their_source_bits() -> Result<(), String> {
    let f = parse(
        "fn @fields(%x: bv16, %y: bv8) -> () {
            entry:
                %high: bv8 = extract[8, bv8] %x
                %is: bv1 = eq %high, 0x12:bv8
                br_if %is, field, out
            field:
                %mask: bv8 = shl 0x0f:bv8, 4:bv8
                %masked: bv8 = and %y, %mask
                %three: bv1 = eq %masked, 0x30:bv8
                br_if %three, both, out
            both:
                ret
            out:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    assert_eq!(at(&values, 1, f.params[0].id).unsigned(), Some((0x1200, 0x12ff)));
    assert_eq!(at(&values, 2, f.params[1].id).known_bits().map(|(zero, one)| (zero & 0xf0, one & 0xf0)), Some((0xc0, 0x30)));
    Ok(())
}

#[test]
fn a_join_merges_arm_arguments_and_dominating_facts() -> Result<(), String> {
    let f = parse(
        "fn @join(%x: bv8) -> () {
            entry:
                %valid: bv1 = ult %x, 20:bv8
                br_if %valid, split, reject
            split:
                %small: bv1 = ult %x, 6:bv8
                br_if %small, merge(%x), merge(%x)
            reject:
                ret
            merge(%phi: bv8):
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let x = f.params[0].id;
    let valid = f.blocks[0].insts[0].results[0].id;
    let small = f.blocks[1].insts[0].results[0].id;
    let phi = f.blocks[3].params[0].id;
    assert_eq!(at(&values, 2, x).unsigned(), Some((20, 255)));
    assert_eq!(at(&values, 3, x).unsigned(), Some((0, 19)));
    assert_eq!(at(&values, 3, phi).unsigned(), Some((0, 19)));
    assert_eq!(at(&values, 3, valid).unsigned(), Some((1, 1)));
    assert_eq!(at(&values, 3, small), AbsVal::top(Width::B1));
    assert!(
        !values.exits[3]
            .as_ref()
            .expect("reachable join")
            .values
            .contains_key(&small)
    );
    Ok(())
}

#[test]
fn a_loop_recovers_the_widened_header_and_exit_bounds() -> Result<(), String> {
    let f = parse(
        "fn @loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 10:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let index = f.blocks[1].params[0].id;
    let more = f.blocks[1].insts[0].results[0].id;
    let next = f.blocks[2].insts[0].results[0].id;
    assert_eq!(at(&values, 1, index).unsigned(), Some((0, 10)));
    assert_eq!(at(&values, 2, index).unsigned(), Some((0, 9)));
    assert_eq!(at(&values, 2, next).unsigned(), Some((1, 10)));
    assert_eq!(at(&values, 2, more).unsigned(), Some((1, 1)));
    assert_eq!(at(&values, 3, index).unsigned(), Some((10, 10)));
    assert_eq!(at(&values, 3, more).unsigned(), Some((0, 0)));
    assert_eq!(values.operand(BlockId(1), &Operand::Value(next)), None);
    assert!(
        !values.exits[1]
            .as_ref()
            .expect("reachable header")
            .values
            .contains_key(&next)
    );
    Ok(())
}

struct NoEvents;

impl MachineEnv for NoEvents {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        Err(format!("unexpected event in integer loop: {event:?}"))
    }
}

#[test]
fn narrowed_loop_covers_concrete_wrap_borrow_and_overflow_paths() -> Result<(), String> {
    let f = parse(
        "fn @wrap(%seed: bv4) -> bv4 {
            entry:
                jump header(0:bv4, %seed)
            header(%i: bv4, %x: bv4):
                %more: bv1 = ult %i, 6:bv4
                br_if %more, body, done
            body:
                %next: bv4 = add %i, 1:bv4
                %added: bv4, %carry: bv1, %overflow: bv1 = adc %x, 1:bv4, 0:bv1
                %back: bv4, %borrow: bv1, %underflow: bv1 = sbb %added, 3:bv4, 0:bv1
                br_if %carry, wrap, check_signed
            wrap:
                jump header(%next, %back)
            check_signed:
                br_if %overflow, overflow, check_borrow
            overflow:
                jump header(%next, %back)
            check_borrow:
                br_if %borrow, borrow, ordinary
            borrow:
                jump header(%next, %back)
            ordinary:
                jump header(%next, %back)
            done:
                ret %x
            }",
    )?;
    let values = analyze(&f)?;
    assert_eq!(
        at(&values, 9, f.blocks[1].params[0].id).unsigned(),
        Some((6, 6))
    );
    let executable = Executable::new(&f)?;
    let mut visited = vec![false; f.blocks.len()];
    for seed in 0..16 {
        let mut machine = executable.start(&[Bits::from_u64(f.params[0].width, seed)])?;
        let mut returned = false;
        for _ in 0..80 {
            if let Some(ir_core::provenance::Site::Term(block)) = machine.site() {
                visited[block.0 as usize] = true;
                assert!(values.reachable(block), "seed {seed}, block {block:?}");
                for &id in values.definitions.keys() {
                    if let Some(range) = values.operand(block, &Operand::Value(id)) {
                        let actual = machine.value(id).expect("in-scope value").low_u64();
                        assert!(
                            range.contains(actual),
                            "seed {seed}, block {block:?}, value {id:?}: {range:?} misses {actual}"
                        );
                    }
                }
            }
            if let Step::Exit(Exit::Return(_)) = machine.step(&mut NoEvents)? {
                returned = true;
                break;
            }
        }
        assert!(returned, "seed {seed} should terminate");
    }
    assert!(visited.into_iter().all(|block| block));
    Ok(())
}

#[test]
fn thumb_rotated_halfword_table_index_does_not_assume_a_valid_id() -> Result<(), String> {
    use arch_common::{Lifter, Window};
    use arch_common::registers::gba::THUMB;
    use arch_gba::Gba;
    use ir_core::provenance::Address;
    use std::collections::BTreeMap;

    // LDRH r0,[r0]; LSLS r0,r0,#3; ADD r0,r10; LDRH r1,[r0,#4].
    let bytes = [0x00, 0x88, 0xc0, 0x00, 0x50, 0x44, 0x81, 0x88];
    let entry = Address {
        context: THUMB,
        pc: 0x0815_2f02,
    };
    let mut units = BTreeMap::new();
    for (index, bytes) in bytes.as_chunks::<2>().0.iter().enumerate() {
        let address = Address {
            pc: entry.pc + 2 * index as u64,
            ..entry
        };
        units.insert(address, Gba.lift(Window { address, bytes })?);
    }
    let f = ir_passes::canonical_body(&ir_passes::cfg::link(entry, &units)?, &ir_passes::CANONICAL)?;
    let values = analyze(&f)?;
    let insts = &f.blocks[0].insts;
    let rotations: Vec<_> = insts
        .iter()
        .filter(|inst| inst.op == Op::Binary(Binary::Ror))
        .collect();
    let [id, _len] = rotations.as_slice() else {
        return Err("expected two rotated Thumb halfword reads".into());
    };
    let id = id.results[0].id;
    let scaled = insts
        .iter()
        .find(|inst| inst.op == Op::Binary(Binary::Shl) && inst.args[0] == Operand::Value(id))
        .expect("halfword ID scaled by eight")
        .results[0]
        .id;
    let raw = at(&values, 0, id);
    assert_eq!(raw.unsigned(), Some((0, 0xff00_00ff)));
    assert_eq!(raw.known_bits(), Some((0x00ff_0000, 0)));
    let scaled = at(&values, 0, scaled);
    // 0xffff on an odd address attains the upper raw bound. On an even
    // address it can still exceed the bounds of a fourteen-entry table.
    assert!(scaled.contains(0xff00_00ffu32.wrapping_shl(3).into()));
    assert!(scaled.contains(0xffff << 3));
    Ok(())
}

#[test]
fn small_loop_converges_before_widening() -> Result<(), String> {
    let f = parse(
        "fn @small_loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 2:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let index = f.blocks[1].params[0].id;
    assert_eq!(at(&values, 3, index).unsigned(), Some((2, 2)));
    Ok(())
}

#[test]
fn a_self_edge_swaps_parameters_simultaneously() -> Result<(), String> {
    let f = parse(
        "fn @swap() -> () {
            entry:
                jump header(1:bv8, 2:bv8)
            header(%a: bv8, %b: bv8):
                %more: bv1 = ult %a, 2:bv8
                br_if %more, header(%b, %a), done
            done:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let b = f.blocks[1].params[1].id;
    let (lo, hi) = at(&values, 2, b).unsigned().expect("bv8 bounds");
    assert!(lo <= 1 && hi >= 1, "the concrete loop exits with %b == 1");
    Ok(())
}

#[test]
fn equality_refines_ranges_and_bits_and_excludes_endpoint_constants() -> Result<(), String> {
    let f = parse(
        "fn @equals(%x: bv8, %raw: bv8) -> () {
            entry:
                %even: bv8 = and %raw, 14:bv8
                %same: bv1 = eq %x, %even
                jump branch
            branch:
                br_if %same, same, other
            same:
                %nonzero: bv1 = ne %x, 0:bv8
                br_if %nonzero, nonzero, zero
            other:
                ret
            nonzero:
                %odd: bv8 = or %raw, 1:bv8
                %impossible: bv1 = eq %x, %odd
                br_if %impossible, unreachable, exit
            zero:
                ret
            unreachable:
                ret
            exit:
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let x = f.params[0].id;
    assert_eq!(at(&values, 2, x).unsigned(), Some((0, 14)));
    assert_eq!(at(&values, 2, x).known_bits(), Some((241, 0)));
    assert_eq!(at(&values, 3, x), AbsVal::top(Width::B8));
    assert_eq!(at(&values, 4, x).unsigned(), Some((2, 14)));
    assert_eq!(at(&values, 5, x).unsigned(), Some((0, 0)));
    assert_eq!(values.operand(BlockId(6), &Operand::Value(x)), None);
    assert_eq!(at(&values, 7, x).unsigned(), Some((2, 14)));
    Ok(())
}

#[test]
fn comparisons_at_word_limits_prune_the_impossible_arm() -> Result<(), String> {
    for (cmp, args, truth) in [
        ("ult", "%x, 0:bv64", false),
        ("ult", "18446744073709551615:bv64, %x", false),
        ("ule", "%x, 18446744073709551615:bv64", true),
        ("slt", "%x, 9223372036854775808:bv64", false),
        ("slt", "9223372036854775807:bv64, %x", false),
        ("sle", "%x, 9223372036854775807:bv64", true),
        ("ne", "%x, %x", false),
    ] {
        let f = parse(&format!(
            "fn @limits(%x: bv64) -> () {{
                entry:
                    %cond: bv1 = {cmp} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
        ))?;
        let values = analyze(&f)?;
        let x = Operand::Value(f.params[0].id);
        assert_eq!(
            values.operand(BlockId(1), &x).is_some(),
            truth,
            "{cmp} {args}"
        );
        assert_eq!(
            values.operand(BlockId(2), &x).is_some(),
            !truth,
            "{cmp} {args}"
        );
    }
    Ok(())
}

#[test]
fn infeasible_arms_do_not_contribute_values_to_a_join() -> Result<(), String> {
    let f = parse(
        "fn @one_arm(%x: bv8) -> () {
            entry:
                %cond: bv1 = ne %x, %x
                br_if %cond, join(1:bv8), join(3:bv8)
            join(%arg: bv8):
                ret
            }",
    )?;
    let values = analyze(&f)?;
    let arg = f.blocks[1].params[0].id;
    assert_eq!(at(&values, 1, arg).unsigned(), Some((3, 3)));
    Ok(())
}

#[test]
fn exhaustion_returns_an_error_instead_of_partial_facts() -> Result<(), String> {
    let f = parse(
        "fn @budget(%x: bv8) -> (bv8) {
            entry:
                %more: bv8 = add %x, 1:bv8
                ret %more
            }",
    )?;
    verify(&f)?;
    assert_eq!(
        analyze_with_budget(&f, Budget(5), Assumptions::default()).expect_err("insufficient work budget"),
        "value analysis exceeds work budget",
    );
    Ok(())
}

#[test]
fn dominance_and_final_guards_share_the_value_budget() -> Result<(), String> {
    let f = parse("fn @guard(%x: bv8) -> bv32 {
        entry:
            %small: bv1 = ult %x, 8:bv8
            %wide: bv32 = zext[bv32] %x
            br_if %small, yes, no
        yes: ret %wide
        no: ret 0:bv32
    }")?;
    // Enough to rank the CFG, but not enough for its first predecessor sweep.
    let mut budget = Budget(f.blocks.len());
    let err = super::driver::analyze_metered(&f, &mut budget, Assumptions::default(), &[]).expect_err("dominance exceeds budget");
    assert_eq!(err, "value analysis exceeds work budget");
    assert_eq!(budget.0, 0, "ranking must be charged before solving dominators");

    let verified = ir_core::verified::VerifiedFunction::verify(&f).map_err(|e| e.to_string())?;
    let mut values = analyze(&f)?;
    let cast = f.blocks[0].insts[1].results[0].id;
    assert_eq!(values.local_guard_upper(BlockId(1), cast), Some(7));
    assert_eq!(values.local_guard_upper(BlockId(2), cast), None);
    // Both arms fit, but the refinements also visit users of the compared value.
    values.edges.clear();
    values.guards.clear();
    assert_eq!(values.bind_edges(&f, verified.cfg(), &mut Budget(2)).expect_err("guard work exceeds budget"),
        super::ValueError::WorkBudgetExhausted);
    Ok(())
}

#[test]
fn narrowing_uses_the_same_work_budget() -> Result<(), String> {
    let f = parse(
        "fn @budget() -> () {
            entry:
                jump done
            done:
                ret
            }",
    )?;
    let mut values = analyze(&f)?;
    let order = values.order.clone();
    let mut entries = vec![None; f.blocks.len()];
    assert_eq!(
        narrow(
            &f,
            &mut values,
            &order,
            &mut entries,
            &mut Scratch::default(),
            &mut Budget(2 * f.blocks.len()),
            Assumptions::default(),
        )
        .expect_err("no budget remains for narrowing the edge"),
        super::ValueError::WorkBudgetExhausted,
    );
    Ok(())
}
