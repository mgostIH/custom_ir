//! Callee return-register summaries and their use on call continuations.
use std::collections::BTreeMap;

use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use ir_analysis::{Analysis, analyze, effects::summarize};
use ir_core::{
    ast::{BlockId, Operand, RegId, ValueId},
    provenance::{Address, Site},
    text::parse,
};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

const CALLER: u64 = 4096;
const CALLEE: u64 = 8192;

/// A caller that scales the callee's `r0` into a read-only table index.
const INDEXING_CALLER: &str = "fn @caller() -> () {
    entry:
        call 0:bv32, 8192:bv32, next
    next:
        %i: bv32 = read_reg[0, bv32]
        %scaled: bv32 = shl %i, 2:bv32
        %addr: bv32 = add 0x08100000:bv32, %scaled
        %word: bv32 = read_mem[bv32, le, align=4] %addr
        write_reg[1, bv32] %word
        ret
}";

fn run(callee: &str) -> Result<Analysis, String> {
    analyze(&BTreeMap::from([(at(CALLER), parse(INDEXING_CALLER)?), (at(CALLEE), parse(callee)?)]), &AAPCS)
}

fn returned(analysis: &Analysis, pc: u64, reg: u16) -> Option<(u64, u64)> {
    analysis.return_values.get(&at(pc))?.get(RegId(reg))?.unsigned()
}

/// The unsigned bounds the caller's continuation has for the value it read from `r0`.
fn continuation_index(analysis: &Analysis) -> Option<(u64, u64)> {
    let ranges = &analysis.ranges[&at(CALLER)];
    // `%i` is the first definition of the caller's continuation block.
    ranges.operand(BlockId(1), &Operand::Value(ValueId(0)))?.unsigned()
}

fn table_bound(analysis: &Analysis) -> Option<(u64, u64)> {
    analysis.strided.get(&(at(CALLER), Site::Inst(BlockId(1), 3)))?.count_bound
}

#[test]
fn bounded_return_bounds_the_callers_table_index() -> Result<(), String> {
    let clamp = "fn @clamp() -> () {
        entry:
            %x: bv32 = read_reg[0, bv32]
            %low: bv32 = and %x, 7:bv32
            write_reg[0, bv32] %low
            ret
    }";
    let analysis = run(clamp)?;
    assert_eq!(returned(&analysis, CALLEE, 0), Some((0, 7)));
    assert_eq!(continuation_index(&analysis), Some((0, 7)));
    assert_eq!(table_bound(&analysis), Some((0, 7)));
    // The effect summary carries the same proved index bound.
    let functions = BTreeMap::from([(at(CALLER), parse(INDEXING_CALLER)?), (at(CALLEE), parse(clamp)?)]);
    let effects = summarize(&functions, &analysis, &AAPCS)?;
    let read = effects[&at(CALLER)].memory_reads.iter().next().ok_or("caller table read")?;
    assert_eq!(read.stride.and_then(|stride| stride.index_bounds), Some((0, 7)));
    assert!(!effects[&at(CALLER)].unknown_memory_read);
    Ok(())
}

#[test]
fn returns_join_every_exit_and_ignore_trap_paths() -> Result<(), String> {
    let analysis = run("fn @flag(%which: bv1, %bad: bv1) -> () {
        entry:
            br_if %bad, fault, live
        fault:
            write_reg[0, bv32] 99:bv32
            trap_exit[1]
        live:
            br_if %which, yes, no
        yes:
            write_reg[0, bv32] 1:bv32
            ret
        no:
            write_reg[0, bv32] 0:bv32
            ret
    }")?;
    // The trapping path writes 99 but never reaches a continuation.
    assert_eq!(returned(&analysis, CALLEE, 0), Some((0, 1)));
    assert_eq!(table_bound(&analysis), Some((0, 1)));
    Ok(())
}

#[test]
fn an_open_exit_exports_nothing() -> Result<(), String> {
    // The unclassified transfer may reach the caller's continuation with any r0.
    let analysis = run("fn @open(%which: bv1) -> () {
        entry:
            br_if %which, known, elsewhere
        known:
            write_reg[0, bv32] 1:bv32
            ret
        elsewhere:
            %target: bv32 = read_reg[2, bv32]
            indirect_jump 0:bv32, %target
    }")?;
    assert!(!analysis.return_values.contains_key(&at(CALLEE)));
    assert_eq!(continuation_index(&analysis), Some((0, u64::from(u32::MAX))));
    assert_eq!(table_bound(&analysis), None);
    Ok(())
}

#[test]
fn a_register_unwritten_on_one_return_stays_unconstrained() -> Result<(), String> {
    let analysis = run("fn @partial(%which: bv1) -> () {
        entry:
            br_if %which, set, keep
        set:
            write_reg[0, bv32] 2:bv32
            ret
        keep:
            ret
    }")?;
    assert_eq!(returned(&analysis, CALLEE, 0), None);
    assert_eq!(table_bound(&analysis), None);
    Ok(())
}

#[test]
fn an_opaque_nested_call_blocks_the_export() -> Result<(), String> {
    // The computed callee has no closed returning-path proof; neither has its caller.
    let analysis = run("fn @wrapper() -> () {
        entry:
            %target: bv32 = read_reg[3, bv32]
            call 0:bv32, %target, after
        after:
            write_reg[0, bv32] 1:bv32
            ret
    }")?;
    assert!(!analysis.closed_writes.contains_key(&at(CALLEE)));
    assert!(!analysis.return_values.contains_key(&at(CALLEE)));
    assert_eq!(table_bound(&analysis), None);
    Ok(())
}

#[test]
fn recursion_never_assumes_an_unfinished_summary() -> Result<(), String> {
    // `a` returns 1 directly or whatever `b` returns; `b` returns `a() + 1`.
    // Every positive value is a possible result of either function.
    let (a, b, user) = (at(0x1000), at(0x2000), at(0x3000));
    let functions = BTreeMap::from([
        (a, parse("fn @a() -> () {
            entry:
                %n: bv32 = read_reg[1, bv32]
                %done: bv1 = eq %n, 0:bv32
                br_if %done, base, step
            base:
                write_reg[0, bv32] 1:bv32
                ret
            step:
                %next: bv32 = sub %n, 1:bv32
                write_reg[1, bv32] %next
                call 0:bv32, 0x2000:bv32, back
            back:
                ret
        }")?),
        (b, parse("fn @b() -> () {
            entry:
                call 0:bv32, 0x1000:bv32, back
            back:
                %r: bv32 = read_reg[0, bv32]
                %more: bv32 = add %r, 1:bv32
                write_reg[0, bv32] %more
                ret
        }")?),
        (user, parse("fn @user() -> () {
            entry:
                call 0:bv32, 0x1000:bv32, next
            next:
                %r: bv32 = read_reg[0, bv32]
                ret
        }")?),
    ]);
    let analysis = analyze(&functions, &AAPCS)?;
    for function in [a, b] {
        let claimed = analysis.return_values.get(&function).and_then(|values| values.get(RegId(0)));
        assert!(claimed.is_none_or(|value| [1, 2, 3, 1000].into_iter().all(|n| value.contains(n))), "{claimed:?}");
    }
    let seen = analysis.ranges[&user].operand(BlockId(1), &Operand::Value(ValueId(0))).ok_or("continuation value")?;
    assert!(seen.contains(1) && seen.contains(2) && seen.contains(77));
    Ok(())
}

#[test]
fn a_mode_fixed_summary_needs_the_matching_link_token() -> Result<(), String> {
    let thumb = |pc| Address { context: THUMB, pc };
    let (leaf, wrapper) = (thumb(0x1000), thumb(0x2000));
    // The leaf returns through the saved link word in Thumb state only.
    let leaf_body = parse("fn @leaf() -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %lr: bv32 = read_reg[14, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            write_mem[bv32, le, align=4] %slot, %lr
            write_reg[0, bv32] 3:bv32
            %saved: bv32 = read_mem[bv32, le, align=4] %slot
            %target: bv32 = and %saved, 0xfffffffe:bv32
            indirect_jump 1:bv32, %target
    }")?;
    for (token_write, applies) in [("write_reg[14, bv32] 0x2005:bv32", true), ("", false)] {
        let middle = parse(&format!("fn @wrapper() -> () {{
            entry:
                {token_write}
                call 1:bv32, 4096:bv32, done
            done:
                %r: bv32 = read_reg[0, bv32]
                ret
        }}"))?;
        let functions = BTreeMap::from([(leaf, leaf_body.clone()), (wrapper, middle)]);
        let analysis = analyze(&functions, &AAPCS)?;
        let summary = analysis.return_values.get(&leaf).ok_or("leaf summary")?;
        assert_eq!(summary.mode(), Some(true));
        assert_eq!(summary.get(RegId(0)).and_then(|value| value.unsigned()), Some((3, 3)));
        assert_eq!(analysis.returns_at(wrapper, BlockId(0)).is_some(), applies, "{token_write}");
        let seen = analysis.ranges[&wrapper].operand(BlockId(1), &Operand::Value(ValueId(0))).ok_or("continuation value")?;
        assert_eq!(seen.unsigned() == Some((3, 3)), applies, "{token_write}");
    }
    Ok(())
}

#[test]
fn an_unmodeled_instruction_exports_nothing_up_the_call_chain() -> Result<(), String> {
    // The placeholder ends the IR path, but the machine runs on past the
    // instruction and may return with any register state.
    let inner = at(0x3000);
    let helper = parse("fn @helper(%which: bv1) -> () {
        entry:
            br_if %which, modeled, unmodeled
        modeled:
            write_reg[0, bv32] 1:bv32
            ret
        unmodeled:
            trap_exit[unimplemented]
    }")?;
    let wrapper = parse("fn @wrapper() -> () {
        entry:
            call 0:bv32, 12288:bv32, back
        back:
            write_reg[0, bv32] 2:bv32
            ret
    }")?;
    let analysis = analyze(&BTreeMap::from([(at(CALLER), parse(INDEXING_CALLER)?), (at(CALLEE), wrapper), (inner, helper)]), &AAPCS)?;
    assert!(!analysis.return_values.contains_key(&inner));
    // The wrapper's own return is a constant, yet it stands on the helper's.
    assert!(!analysis.return_values.contains_key(&at(CALLEE)));
    assert_eq!(continuation_index(&analysis), Some((0, u64::from(u32::MAX))));
    assert_eq!(table_bound(&analysis), None);

    // A body that is nothing but the placeholder, as a host-call wrapper is: the
    // machine comes back from it, with registers the model never saw written.
    let setter = parse(&INDEXING_CALLER.replace("        call 0:bv32", "        write_reg[0, bv32] 1:bv32\n        write_reg[4, bv32] 2:bv32\n        call 0:bv32"))?;
    let wrapper = parse("fn @host_call() -> () { entry: trap_exit[unimplemented] }")?;
    let analysis = analyze(&BTreeMap::from([(at(CALLER), setter), (at(CALLEE), wrapper)]), &AAPCS)?;
    assert!(analysis.unmodeled.contains(&at(CALLEE)) && analysis.unmodeled.contains(&at(CALLER)));
    assert!(!analysis.closed_writes.contains_key(&at(CALLEE)), "an unmodeled body has no closed write set");
    assert_eq!(continuation_index(&analysis), Some((0, u64::from(u32::MAX))), "r0 is not proved kept across the host call");
    let kept = analysis.ranges[&at(CALLER)].register(BlockId(1), RegId(4)).and_then(|value| value.unsigned());
    assert!(matches!(kept, None | Some((0, 0xffff_ffff))), "nor is a callee-saved register: {kept:?}");
    assert_eq!(table_bound(&analysis), None);

    // The same helper with an architectural trap in that arm keeps its bound.
    let analysis = run("fn @helper(%which: bv1) -> () {
        entry:
            br_if %which, modeled, trapped
        modeled:
            write_reg[0, bv32] 1:bv32
            ret
        trapped:
            trap_exit[7]
    }")?;
    assert_eq!(returned(&analysis, CALLEE, 0), Some((1, 1)));
    Ok(())
}

#[test]
fn a_kept_register_also_takes_what_the_callee_proves_at_its_returns() -> Result<(), String> {
    // The callee never writes r0 and returns only when it is below four.
    let analysis = run("fn @checked() -> () {
        entry:
            %x: bv32 = read_reg[0, bv32]
            %small: bv1 = ult %x, 4:bv32
            br_if %small, fine, bad
        fine:
            ret
        bad:
            trap_exit[1]
    }")?;
    assert_eq!(returned(&analysis, CALLEE, 0), Some((0, 3)));
    assert_eq!(continuation_index(&analysis), Some((0, 3)));
    assert_eq!(table_bound(&analysis), Some((0, 3)));
    Ok(())
}

#[test]
fn an_unmodeled_callee_still_passes_registers_on_its_modeled_paths() -> Result<(), String> {
    // The helper returns without writing r0 on one arm; the other arm is not
    // modeled. The caller's entry r0 may reach its own read after the call,
    // so r0 stays one of its inputs, though no value is proved kept.
    let helper = parse("fn @helper() -> () {
        entry:
            %which: bv32 = read_reg[1, bv32]
            %plain: bv1 = eq %which, 0:bv32
            br_if %plain, modeled, unmodeled
        modeled:
            ret
        unmodeled:
            trap_exit[unimplemented]
    }")?;
    let caller = parse("fn @caller() -> () {
        entry:
            call 0:bv32, 8192:bv32, next
        next:
            %kept: bv32 = read_reg[0, bv32]
            write_mem[bv32, le, align=4] 0x03000000:bv32, %kept
            ret
    }")?;
    let analysis = analyze(&BTreeMap::from([(at(CALLER), caller), (at(CALLEE), helper)]), &AAPCS)?;
    assert!(analysis.unmodeled.contains(&at(CALLER)) && analysis.unmodeled.contains(&at(CALLEE)));
    assert!(analysis.signatures[&at(CALLER)].inputs.contains_key(&RegId(0)), "{:?}", analysis.signatures[&at(CALLER)].inputs.keys());
    assert!(analysis.return_values.is_empty() && analysis.closed_writes.is_empty() && analysis.returning_preserved.is_empty());
    let after = analysis.ranges[&at(CALLER)].operand(BlockId(1), &Operand::Value(ValueId(0))).and_then(|value| value.unsigned());
    assert_eq!(after, Some((0, u64::from(u32::MAX))));
    Ok(())
}

#[test]
fn a_frame_slot_past_an_unmodeled_call_has_no_place() -> Result<(), String> {
    // The caller stores into a slot before the call and, through the stack
    // pointer it reads back, into another after it. An instruction the lifter
    // does not model may have moved that pointer: only the first store keeps
    // its distance from the entry stack pointer.
    use ir_analysis::effects::RegionBase;
    let caller = parse("fn @caller() -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %frame: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %frame
            write_mem[bv32, le, align=4] %frame, 1:bv32
            call 0:bv32, 8192:bv32, next
        next:
            %now: bv32 = read_reg[13, bv32]
            %slot: bv32 = add %now, 4:bv32
            write_mem[bv32, le, align=4] %slot, 2:bv32
            %up: bv32 = add %now, 16:bv32
            write_reg[13, bv32] %up
            ret
    }")?;
    let frame_writes = |callee: &str| -> Result<(Vec<i64>, bool), String> {
        let functions = BTreeMap::from([(at(CALLER), caller.clone()), (at(CALLEE), parse(callee)?)]);
        let analysis = analyze(&functions, &AAPCS)?;
        let effects = &summarize(&functions, &analysis, &AAPCS)?[&at(CALLER)];
        let offsets = effects.memory_writes.iter().filter(|region| region.base == RegionBase::Stack).map(|region| region.offset).collect();
        Ok((offsets, effects.unknown_memory_write))
    };
    assert_eq!(frame_writes("fn @helper() -> () { entry: ret }")?, (vec![-16, -12], false));
    assert_eq!(frame_writes("fn @helper() -> () { entry: trap_exit[unimplemented] }")?, (vec![-16], true));
    Ok(())
}

#[test]
fn a_remainder_by_an_entry_register_bounds_the_result_where_the_divisor_is_not_zero() -> Result<(), String> {
    let umod = REMAINDER;
    use ir_analysis::value::{Relation, RemainderTransport, RemainderTrust};
    // A divisor of zero leaves the dividend (`urem x, 0 = x`), so only a
    // caller whose divisor is never zero learns a bound.
    for (divisor, bound) in [("10:bv32", (0, 9)), ("%small", (0, 15)), ("%maybe", (0, u64::from(u32::MAX)))] {
        let caller = parse(&format!("fn @caller() -> () {{
            entry:
                %any: bv32 = read_reg[2, bv32]
                %low: bv32 = and %any, 15:bv32
                %small: bv32 = add %low, 1:bv32
                %maybe: bv32 = and %any, 7:bv32
                write_reg[1, bv32] {divisor}
                call 0:bv32, 8192:bv32, next
            next:
                %result: bv32 = read_reg[0, bv32]
                write_reg[3, bv32] %result
                ret
        }}"))?;
        let analysis = analyze(&BTreeMap::from([(at(CALLER), caller), (at(CALLEE), parse(umod)?)]), &AAPCS)?;
        let claim = analysis.return_values[&at(CALLEE)].remainder_claims().next().ok_or("remainder claim")?;
        assert_eq!((claim.register, claim.divisor, claim.scoped.bits), (0, 1, 32));
        assert_eq!(claim.scoped.basis.trust, RemainderTrust::DerivedFromBody);
        assert_eq!(claim.scoped.basis.transport, RemainderTransport::Local);
        let ranges = &analysis.ranges[&at(CALLER)];
        assert_eq!(ranges.relation(BlockId(1), ValueId(4), ValueId(2), Relation::Ult), divisor == "%small");
        // `%result` is the fifth definition of the caller.
        let result = analysis.ranges[&at(CALLER)].operand(BlockId(1), &Operand::Value(ValueId(4))).and_then(|value| value.unsigned());
        assert_eq!(result, Some(bound), "{divisor}");
    }
    // A divisor register written before it is read is not the entry value.
    let rewritten = umod.replace("%d: bv32 = read_reg[1, bv32]", "write_reg[1, bv32] 3:bv32\n            %d: bv32 = read_reg[1, bv32]");
    let analysis = analyze(&BTreeMap::from([(at(CALLEE), parse(&rewritten)?)]), &AAPCS)?;
    assert_eq!(analysis.return_values.get(&at(CALLEE)).map_or(0, |values| values.remainder_claims().len()), 0);
    Ok(())
}

const REMAINDER: &str = "fn @remainder() -> () {
    entry:
        %x: bv32 = read_reg[0, bv32]
        %d: bv32 = read_reg[1, bv32]
        %r: bv32 = urem %x, %d
        write_reg[0, bv32] %r
        ret
}";

#[test]
fn symbolic_call_remainder_eliminates_only_the_discharged_out_of_bounds_edge() -> Result<(), String> {
    use ir_analysis::value::Relation;
    for (guard, divisor, width, proves) in [
        ("%d", 1, 32, true),
        ("%d", 2, 32, false), // wrong entry register
        ("%other", 1, 32, false), // no guard on d
        ("%d", 1, 64, false), // caller and callee use different register widths
    ] {
        let caller = parse(&format!("fn @caller() -> () {{
            entry:
                %d: bv{width} = read_reg[1, bv{width}]
                %other: bv{width} = read_reg[2, bv{width}]
                %zero: bv{width} = const 0:bv{width}
                %safe: bv1 = ne {guard}, %zero
                br_if %safe, invoke, skip
            invoke:
                call 0:bv32, 8192:bv32, next
            next:
                %result: bv{width} = read_reg[0, bv{width}]
                %inside: bv1 = ult %result, %d
                br_if %inside, ok, too_far
            ok:
                ret
            too_far:
                trap_exit[1]
            skip:
                ret
        }}"))?;
        let callee = REMAINDER.replace("read_reg[1, bv32]", &format!("read_reg[{divisor}, bv32]"))
            .replace("        ret", "        write_reg[1, bv32] 0:bv32\n        ret");
        let f = BTreeMap::from([(at(CALLER), caller), (at(CALLEE), parse(&callee)?)]);
        let a = analyze(&f, &AAPCS)?;
        let ranges = &a.ranges[&at(CALLER)];
        let result = f[&at(CALLER)].blocks[2].insts[0].results[0].id;
        assert_eq!(ranges.remainder_uses().len(), usize::from(proves));
        assert_eq!(ranges.relation(BlockId(2), result, ValueId(0), Relation::Ult), proves);
        assert_eq!(ranges.reachable_edge(&f[&at(CALLER)], BlockId(2), 1), !proves);
        assert!(ranges.reachable_edge(&f[&at(CALLER)], BlockId(2), 0));
    }
    Ok(())
}

#[test]
fn relational_disequality_can_discharge_the_entry_divisor() -> Result<(), String> {
    use ir_analysis::value::Relation;
    let caller = parse("fn @caller() -> () {
    entry:
        %d: bv32 = read_reg[1, bv32]
        %zero: bv32 = const 0:bv32
        jump guard(%d)
    guard(%copy: bv32):
        %ok: bv1 = ne %copy, %zero
        br_if %ok, invoke, skip
    invoke:
        call 0:bv32, 8192:bv32, next
    next:
        %ret: bv32 = read_reg[0, bv32]
        ret
    skip:
        ret
    }")?;
    let returned = caller.blocks[3].insts[0].results[0].id;
    let a = analyze(&BTreeMap::from([(at(CALLER), caller), (at(CALLEE), parse(REMAINDER)?)]), &AAPCS)?;
    let ranges = &a.ranges[&at(CALLER)];
    assert!(ranges.operand(BlockId(2), &Operand::Value(ValueId(0))).ok_or("entry divisor")?.contains(0));
    assert!(ranges.relation(BlockId(2), ValueId(0), ValueId(1), Relation::Ne));
    assert!(ranges.relation(BlockId(3), returned, ValueId(0), Relation::Ult));
    Ok(())
}

#[test]
fn symbolic_call_remainder_requires_the_callees_fixed_link_mode() -> Result<(), String> {
    use ir_analysis::value::Relation;
    let thumb = |pc| Address { context: THUMB, pc };
    let leaf = parse(&REMAINDER.replace("        ret", "
        %lr: bv32 = read_reg[14, bv32]
        %target: bv32 = and %lr, 0xfffffffe:bv32
        indirect_jump 1:bv32, %target"))?;
    for (link, proves) in [(0x2005, true), (0x2004, false)] {
        let caller = parse(&format!("fn @caller() -> () {{
            entry:
                %raw: bv32 = read_reg[1, bv32]
                %d: bv32 = or %raw, 1:bv32
                write_reg[1, bv32] %d
                write_reg[14, bv32] {link}:bv32
                call 1:bv32, 4096:bv32, next
            next:
                %r: bv32 = read_reg[0, bv32]
                ret
        }}"))?;
        let a = analyze(&BTreeMap::from([(thumb(4096), leaf.clone()), (thumb(8192), caller)]), &AAPCS)?;
        let claim = a.return_values[&thumb(4096)].remainder_claims().next().ok_or("mode-fixed claim")?;
        assert_eq!(claim.scoped.scope.link_mode, Some(true));
        let ranges = &a.ranges[&thumb(8192)];
        assert_eq!(ranges.remainder_uses().len(), usize::from(proves));
        assert_eq!(ranges.relation(BlockId(1), ValueId(2), ValueId(1), Relation::Ult), proves);
    }
    Ok(())
}
