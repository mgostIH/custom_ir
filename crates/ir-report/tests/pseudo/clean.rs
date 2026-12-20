use super::*;

#[test]
fn borrow_mask_uses_only_the_borrow_lane_and_keeps_nonzero_inputs() {
    for (width, dest) in [(8, 8), (64, 32), (32, 64), (64, 1)] {
        let source = format!("fn @mask(%y: bv{width}, %x: bv{dest}) -> bv1 {{
entry:
    %d: bv{width}, %borrow: bv1, %overflow: bv1 = sbb 0:bv{width}, %y, 0:bv1
    %r: bv{dest}, %cf: bv1, %of: bv1 = sbb %x, %x, %borrow
    %cond: bv1 = eq %r, 0:bv{dest}
    br_if %cond, yes, no
yes: ret 1:bv1
no: ret 0:bv1
}}");
        let fixture = Fixture::new(&source);
        let text = fixture.show(false);
        let mask = u64::MAX >> (64 - dest);
        assert!(text.contains(&format!("select<bv{dest}>(%0 != 0, {mask:#x}:bv{dest}, 0x0:bv{dest})"))
            && !text.contains("sbb<"), "{text}");
        assert_eq!(fixture.show(true).matches(" = sbb ").count(), 2);
        for y in [0, 1, 1 << (width - 1), (1 << (width - 1)) - 1, u64::MAX >> (64 - width)] {
            for x in [0, 1, mask >> 1, mask] {
                assert_eq!(execute(&fixture.functions[&ENTRY], dest, y, x), y == 0);
            }
        }
        for variant in [source.replace("%y, 0:bv1", "%y, 1:bv1"), source.replace("%x, %x, %borrow", "%x, %x, %overflow")] {
            let text = Fixture::new(&variant).show(false);
            assert!(text.contains("sbb<") && text.contains("select<") && !text.contains("%0 != 0"), "{text}");
        }
        for flag in ["%cf", "%of"] {
            let text = Fixture::new(&source.replace("br_if %cond", &format!("br_if {flag}"))).show(false);
            assert!(text.contains("sbb<") && !text.contains("select<"), "{text}");
        }
    }
}

#[test]
fn signed_zero_requires_matching_sign_bit_and_zero_test() {
    for width in [8, 16, 32, 64] {
        let sign = 1u64 << (width - 1);
        let max = u64::MAX >> (64 - width);
        let calc = format!("%s: bv1 = extract[{}, bv1] %0\n%z: bv1 = eq 0:bv{width}, %0", width - 1);
        for (expr, op) in [("or %s, %z", "<="), ("or %z, %s", "<="), ("not %s", ">="),
                           ("not %both", ">"), ("extract[SIGN, bv1] %0", "<")] {
            let condition = format!("%both: bv1 = or %s, %z\n%cond: bv1 = {expr}").replace("SIGN", &(width - 1).to_string());
            let fixture = integer_cmp(width, &condition, &calc);
            let text = fixture.show(false);
            assert!(text.contains(&format!("s{width}(%0) {op} 0")) && !text.contains("extract<"), "{text}");
            for x in [0, 1, sign - 1, sign, max] {
                let expected = match op { "<=" => x == 0 || x >= sign, ">=" => x < sign, ">" => x > 0 && x < sign, _ => x >= sign };
                assert_eq!(execute(&fixture.functions[&ENTRY], width, x, 0), expected);
            }
        }
        for bad in [calc.replace(", %0", ", %1"), calc.replace("0:bv", "1:bv"),
                    calc.replace(&format!("[{},", width - 1), "[0,")] {
            let text = integer_cmp(width, "%cond: bv1 = or %z, %s", &bad).show(false);
            assert!(text.contains(" | ") && !text.contains(" <= 0"), "{text}");
        }
    }
}

#[test]
fn shift_masks_require_exact_counts_and_preserve_shared_shift() {
    for (width, kept) in [(16, 8), (32, 8), (32, 16), (64, 32), (128, 16)] {
        let n = width - kept;
        for (op, ext) in [("ashr", "sext"), ("lshr", "zext")] {
            let source = format!("fn @shift(%x: bv{width}) -> (bv{width}, bv{width}) {{
entry:
    %left: bv{width} = shl %x, {n}:bv{width}
    %right: bv{width} = {op} %left, {n}:bv{width}
    ret %left, %right
}}");
            let text = Fixture::new(&source).show(false);
            assert!(text.contains(&format!("{ext}{width}(trunc{kept}(%0))")) && text.contains(" << "), "{text}");
            for bad in [0, width, width + 1, n - 1] {
                let text = Fixture::new(&source.replace(&format!("%left, {n}:"), &format!("%left, {bad}:"))).show(false);
                assert!(text.contains(" >>") && !text.contains("trunc"), "{text}");
            }
            if width == 128 {
                let text = Fixture::new(&source.replace("112:bv128", "0x10000000000000070:bv128")).show(false);
                assert!(text.contains(" >>"), "{text}");
            }
        }
    }
}

#[test]
fn invariant_parameters_and_split_latches_preserve_parallel_updates() {
    let source = "fn @walk(%x: bv64, %y: bv64, %addr: bv64) -> (bv64, bv64) {
entry:
    jump head(%x, %y, %addr, 42:bv64)
head(%a: bv64, %b: bv64, %ptr: bv64, %k: bv64):
    write_mem[bv64, le, align=1] %ptr, %k
    %stop: bv1 = eq %a, %b
    br_if %stop, exit(%a, %b), latch
latch:
    jump head(%b, %a, %ptr, %k)
exit(%left: bv64, %right: bv64):
    ret %left, %right
}";
    let text = Fixture::new(source).show(false);
    assert!(text.contains("bb1(%3: bv64, %4: bv64):") && text.contains("*(bv64*)(%2) = 0x2a:bv64"), "{text}");
    assert!(text.contains("loop_more_bb1: bv1 = %3 != %4;") && text.contains("bind bb1(%4, %3);")
        && text.contains("} while (loop_more_bb1);") && text.contains("return (%3, %4);") && !text.contains("bb2"), "{text}");
    let effect = Fixture::new(&source.replace("latch:\n", "latch:\n    barrier[2]\n")).show(false);
    assert!(effect.contains("barrier[2]()") && !effect.contains("do {"), "{effect}");
    let varying = Fixture::new(&source.replace("%a, %ptr, %k)", "%a, %ptr, 43:bv64)")).show(false);
    assert!(varying.contains("%6: bv64") && varying.contains("bind bb1(%4, %3, 0x2b:bv64)"), "{varying}");
}

#[test]
fn forwarding_follows_chains_but_not_loop_defined_values_or_different_sources() {
    let source = "fn @paths(%c: bv1, %out: bv64) -> bv64 {
entry:
    br_if %c, through(7:bv64), join(7:bv64)
join(%x: bv64):
    write_mem[bv64, le, align=1] %out, %x
    ret %x
through(%y: bv64):
    jump join(%y)
}";
    let text = Fixture::new(source).show(false);
    assert!(!text.contains("%2") && text.contains("return (0x7:bv64)"), "{text}");
    let text = Fixture::new(&source.replace("through(7", "through(8")).show(false);
    assert!(text.contains("bb1(%2: bv64):") && text.contains("return (%2)"), "{text}");
    let text = Fixture::new("fn @loop(%c: bv1) -> bv64 {
entry: jump head(0:bv64)
head(%i: bv64):
    %next: bv64 = add %i, 1:bv64
    br_if %c, head(%next), exit
exit: ret %i
}").show(false);
    assert!(text.contains("bb1(%1: bv64)") && text.contains("%1 + 0x1:bv64"), "{text}");
}

#[test]
fn reloads_require_ordinary_ram_and_exact_unclobbered_access() {
    let source = "fn @reload(%q: bv64, %data: bv32) -> bv32 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %p: bv64 = add %sp, 8:bv64
    write_mem[bv32, be, align=4] %p, %data
    EXTRA
    %v: bv32 = read_mem[bv32, be, align=4] %p
    ret %v
}";
    let f = Fixture::new(&source.replace("EXTRA", ""));
    let text = f.show(false);
    assert!(text.contains("*(bv32*)") && text.contains("return (%1);") && !text.contains("= *%3"), "{text}");
    assert_eq!(f.show(true).matches("*(bv32*)(%3)").count(), 2);
    for (memory, frame) in [(MemoryContract::PreciseFaults, FrameContract::AbiPrivateLocals),
                           (MemoryContract::Normal, FrameContract::StrictFlatMemory)] {
        let text = f.render_frame(&PseudoOptions::default(), memory, None, None, frame);
        assert!(text.contains("= *%3"), "{text}");
    }
    for extra in ["barrier[2]", "trap[4]", "device_write[0, bv32] %data", "write_mem[bv32, be, align=4] %q, %data",
                  "write_mem[bv8, le, align=1] %p, 1:bv8", "call 0:bv32, 0x2000:bv64, again\nagain:"] {
        let text = Fixture::new(&source.replace("EXTRA", extra)).show(false);
        assert!(text.contains("= *%3"), "{extra}: {text}");
    }
    for load in ["le, align=4] %p", "be, align=8] %p", "be, align=4] %q"] {
        let text = Fixture::new(&source.replace("EXTRA", "").replace("read_mem[bv32, be, align=4] %p", &format!("read_mem[bv32, {load}"))).show(false);
        assert!(text.contains("= *%"), "{text}");
    }
}

#[test]
fn nonadjusting_return_invalidates_home_slot_disjointness() {
    // Recovery assumes an 8-byte return pop. Without it, both addresses
    // are identical despite their nominally disjoint home-space offsets.
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    %pre: bv64 = read_reg[4, bv64]
    %p: bv64 = add %pre, 8:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    %post: bv64 = read_reg[4, bv64]
    %q: bv64 = add %post, 8:bv64
    write_mem[bv64, le, align=1] %p, 1:bv64
    write_mem[bv64, le, align=1] %q, 2:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %p
    ret %v
}");
    for adjust in [0, 8] {
        f.functions.insert(CALLEE, parse(&format!("fn @callee() -> () {{
entry:
    %sp: bv64 = read_reg[4, bv64]
    %delta: bv64 = add %sp, {adjust}:bv64
    write_reg[4, bv64] %delta
    ret
}}")).unwrap());
        let text = f.show(false);
        let caller = text.split("fn callee(").next().unwrap();
        assert_eq!(caller.contains("return (0x1:bv64);"), adjust == 8, "{text}");
        assert_eq!(caller.contains("= *%1;"), adjust == 0, "{text}");
    }
}

#[test]
fn valid_return_pop_does_not_prove_a_saved_stack_base_survives() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %p: bv64 = add %sp, 8:bv64
    %q: bv64 = add %sp, 16:bv64
    write_reg[3, bv64] %q
    call 0:bv32, 0x2000:bv64, next
next:
    %base: bv64 = read_reg[3, bv64]
    write_mem[bv64, le, align=1] %p, 1:bv64
    write_mem[bv64, le, align=1] %base, 2:bv64
    %v: bv64 = read_mem[bv64, le, align=1] %p
    ret %v
}");
    f.functions.insert(CALLEE, parse("fn @callee() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pop: bv64 = add %sp, 8:bv64
    write_reg[4, bv64] %pop
    write_reg[3, bv64] %pop
    ret
}").unwrap());
    let text = f.show(false);
    let caller = text.split("fn callee(").next().unwrap();
    assert!(caller.contains("= *%1;") && !caller.contains("return (0x1:bv64);"), "{text}");
}

#[test]
fn unproved_ram_and_unaligned_stack_reads_are_not_forwarded() {
    for addr in ["%arg", "0xe000000:bv32", "0x2000003:bv32", "%unaligned"] {
        let extra = if addr == "0x2000003:bv32" {
            "%q: bv32 = sub %p, 3:bv32\n    write_mem[bv8, le, align=1] %q, 0:bv8"
        } else { "" };
        let text = Fixture::new(&format!("fn @bus(%arg: bv32) -> bv32 {{
entry:
    %sp: bv32 = read_reg[13, bv32]
    %unaligned: bv32 = sub %sp, 5:bv32
    %p: bv32 = add {addr}, 0:bv32
    write_mem[bv32, le, align=1] %p, 0x11223344:bv32
    {extra}
    %v: bv32 = read_mem[bv32, le, align=1] %p
    ret %v
}}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &arch_common::abi::AAPCS));
        assert!(text.contains("0x11223344:bv32;") && !text.contains("return (0x11223344:bv32)")
            && (text.contains("= *") || text.contains("= local_")), "{addr}: {text}");
    }
}

#[test]
fn guarded_home_reload_keeps_stricter_guard_and_checks_both_interval_ends() {
    for (a, b, forward) in [(24, 28, true), (28, 24, true), (24, 27, false), (24, 21, false),
                            (u32::MAX - 1, 0, false), (40, 24, false), (36, 24, true)] {
        let align = if a % 8 == 4 { 4 } else { 8 };
        let mask = align - 1;
        let text = Fixture::new(&format!("fn @guard(%v: bv32) -> bv32 {{
entry:
    %sp: bv64 = read_reg[29, bv64]
    %word: bv32 = trunc[bv32] %sp
    %offset: bv32 = sub %word, 24:bv32
    %base: bv64 = sext[bv64] %offset
    %p: bv64 = add %base, {a}:bv64
    %q: bv64 = add %base, {b}:bv64
    write_mem[bv32, be, align=4] %p, %v
    write_mem[bv32, be, align=4] %q, 1:bv32
    %low: bv64 = and %p, {mask}:bv64
    %bad: bv1 = ne %low, 0:bv64
    br_if %bad, fault, resume
fault: trap_exit[4]
resume:
    %reload: bv32 = read_mem[bv32, be, align=4] %p
    ret %reload
}}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &arch_common::abi::O32));
        assert!(text.contains("require_aligned(") && text.contains(&format!(", {align})")) && text.contains("trap[4]"), "{text}");
        assert_eq!(text.contains("return (%0);"), forward, "{text}");
    }
}

#[test]
fn only_a_dominating_equal_or_stronger_terminal_guard_discharges_a_reload_guard() {
    for (mask, resume, redundant) in [(3, false, true), (7, false, true), (1, false, false), (3, true, false)] {
        let on_fault = if resume { "trap[5]\n    jump store" } else { "trap_exit[5]" };
        let source = format!("fn @aligned(%p: bv64, %v: bv32) -> bv32 {{
entry:
    %low: bv64 = and %p, {mask}:bv64
    %bad: bv1 = ne %low, 0:bv64
    br_if %bad, store_fault, store
store_fault: {on_fault}
store:
    write_mem[bv32, be, align=1] %p, %v
    %bits: bv64 = and %p, 3:bv64
    %test: bv1 = ne %bits, 0:bv64
    br_if %test, load_fault, load
load_fault: trap_exit[4]
load:
    %reload: bv32 = read_mem[bv32, be, align=1] %p
    ret %reload
}}");
        let text = Fixture::new(&source).show(false);
        assert!(text.contains("*(bv32*)(%0)") && text.contains("= *%0") && !text.contains("return (%1);"), "{text}");
        assert_eq!(text.matches("require_aligned(").count(), if redundant { 1 } else { 2 }, "{text}");
        assert_eq!(text.contains("trap[4] (exits)"), !redundant, "{text}");
    }
}

#[test]
fn aliased_fp_operand_remains_bound_and_effects_stay_ordered() {
    let source = "fn @fp(%num: bv32) -> bv32 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %p: bv64 = sub %sp, 8:bv64
    write_mem[bv32, le, align=1] %p, %num
    %arg: bv32 = read_mem[bv32, le, align=1] %p
    jump math(%arg)
math(%x: bv32):
    %value: bv32, %flags: bv5 = fsqrt[f32, ieee] %x, 0:bv3
    ret %value
}";
    let text = Fixture::new(source).show(false);
    let (store, fp) = text.split_once("fsqrt[f32, ieee]").unwrap();
    assert!(store.contains("bv32 local_0 = %0;") && fp.contains("(%0, 0x0:bv3)")
        && !text.contains("%3") && !text.contains("%4"), "{text}");
}

#[test]
fn scratch_producers_survive_caller_observation_and_opaque_transfers() {
    for observe in ["%v: bv64 = read_reg[10, bv64]\nwrite_reg[0, bv64] %v\nret", "indirect_jump 0:bv32, %target",
                    "barrier[2]\nret"] {
        let mut f = Fixture::new(&format!("fn @parent(%target: bv64) -> () {{
entry: call 0:bv32, 0x2000:bv64, next
next: {observe}
}}"));
        f.functions.insert(CALLEE, parse("fn @child() -> () {
entry: write_reg[10, bv64] 42:bv64
    ret
}").unwrap());
        let text = f.show(false);
        assert!(text.contains("r10:bv64 = 0x2a:bv64;"), "{text}");
    }
}

#[test]
fn equal_width_zext_is_not_a_nonnegative_range_proof() {
    let text = Fixture::new("fn @wrap(%x: bv32) -> bv64 {
entry:
    %z: bv32 = zext[bv32] %x
    %a: bv32 = add %z, 0x80000000:bv32
    %s: bv64 = sext[bv64] %a
    %out: bv64 = add %s, 1:bv64
    ret %out
}").show(false);
    assert!(text.contains("sext64((zext32(%0) + 0x80000000:bv32)) + 0x1:bv64"), "{text}");
    let x = 0x8000_0000u32;
    assert_eq!(i64::from(x.wrapping_add(0x8000_0000) as i32) + 1, 1);
    assert_eq!((i64::from(x as i32) + i64::from(i32::MIN) + 1) as u64, 0xffff_ffff_0000_0001);
}

#[test]
fn sysv_open_direct_call_can_receive_a_static_chain() {
    let abi = Abi { name: "sysv", call_stack_home: 0, ..ABI };
    let text = Fixture::new("fn @outer(%chain: bv64) -> () {
entry:
    write_reg[10, bv64] %chain
    call 0:bv32, 0x2000:bv64, done
done: ret
}").render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        (FrameContract::AbiPrivateLocals, &abi));
    let (setup, _) = text.split_once("sub_2000(").unwrap();
    assert!(setup.contains("r10:bv64 = %0;"), "{text}");
}

#[test]
fn trampoline_scratch_demand_uses_the_whole_source_bundle() {
    let mut f = Fixture::new("fn @caller() -> () {
entry:
    write_reg[11, bv64] 42:bv64
    call 0:bv32, 0x2000:bv64, done
done: ret
}");
    f.provenance.insert(ENTRY, [(term(0), Arc::from([
        SourceInst { address: address(0x1000), bytes: [].into() },
        SourceInst { address: address(0x1010), bytes: [].into() },
    ]))].into());
    let leaf = address(0x2100);
    for source in [0x1010, 0x1020] {
        let index = observer_index(vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_joined().indirect_sites = Some(vec![
                observer_site(source, SiteKind::TrampolineCall, &[leaf]),
            ]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf.into();
                fixture.edit_local().inputs = vec![11];
                fixture.edit_local().direct_inputs = vec![11];
                fixture
            },
        ]);
        let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, Some(&index));
        assert_eq!(text.contains("r11:bv64 = 0x2a:bv64;"), source == 0x1010, "{text}");
        assert!(!text.contains("corroborated ->") && !text.contains("sub_2000(r11"), "{text}");
    }
}

#[test]
fn scratch_reads_propagate_through_resident_and_indexed_wrappers() {
    for indexed in [false, true] {
        for overwrite in [false, true] {
            let mut f = Fixture::new("fn @root() -> () {
entry: write_reg[11, bv64] 42:bv64
    call 0:bv32, 0x2000:bv64, done
done: ret
}");
            let prep = if overwrite { "write_reg[11, bv64] 7:bv64" } else { "" };
            let transfer = if indexed { "call 0:bv32, 0x2100:bv64, done\ndone: ret" }
                else { "indirect_jump 0:bv32, 0x2100:bv64" };
            f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
entry: {prep}
    {transfer}
}}")).unwrap());
            let leaf = address(0x2100);
            let index = if indexed {
                Some(observer_index(vec![{
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = leaf.into();
                    fixture.edit_local().inputs = vec![11];
                    fixture.edit_local().direct_inputs = vec![11];
                    fixture
                }]))
            } else {
                f.functions.insert(leaf, parse("fn @reader() -> bv64 {
entry: %r: bv64 = read_reg[11, bv64]
    ret %r
}").unwrap());
                None
            };
            let text = f.render(&PseudoOptions::default(), MemoryContract::Normal, None, index.as_ref());
            let root = text.split_once("fn root(").unwrap().1.split("\n}").next().unwrap();
            assert_eq!(root.contains("0x2a:bv64"), !overwrite, "{text}");
            if overwrite { assert!(text.contains("0x7:bv64"), "{text}"); }
        }
    }
}

#[test]
fn split_constants_respect_signed_boundaries_and_modular_width() {
    let source = "fn @split(%x: bv32) -> bv64 {
entry:
    %word: bv32 = add %x, 0x80330000:bv32
    %wide: bv64 = sext[bv64] %word
    %addr: bv64 = sub %wide, 0x29d0:bv64
    ret %addr
}";
    let text = Fixture::new(source).show(false);
    assert!(text.contains("sext64((%0 - 0x7fcd0000:bv32)) - 0x29d0:bv64") && !text.contains("8032d630"), "{text}");
    let x = i32::MIN;
    let exact = i64::from(x.wrapping_sub(0x7fcd0000)) - 0x29d0;
    assert_ne!(exact, i64::from(x) - 0x7fcd0000 - 0x29d0);
    let y = i32::MIN;
    assert_ne!(i64::from(y) - 0x29d0, i64::from(y.wrapping_sub(0x29d0)));
    let bounded = source.replace("%x: bv32", "%n: bv8").replace("entry:", "entry:\n    %x: bv32 = zext[bv32] %n");
    let text = Fixture::new(&bounded).show(false);
    assert!(text.contains("0xffffffff8032d630:bv64 + sext64(zext32(%0))"), "{text}");
    let text = Fixture::new(&bounded.replace("0x80330000", "0x7fffffff")).show(false);
    assert!(text.contains("0x7fffffff:bv32") && text.contains(" - 0x29d0:bv64"), "{text}");
    let text = Fixture::new(&source.replace("sext[bv64] %word", "sext[bv64] 0x80330000:bv32")).show(false);
    assert!(text.contains("return (0xffffffff8032d630:bv64)"), "{text}");
    let text = Fixture::new("fn @ring(%n: bv8) -> bv8 {
entry:
    %a: bv8 = sub %n, 255:bv8
    %b: bv8 = add 2:bv8, %a
    ret %b
}").show(false);
    assert!(text.contains("0x3:bv8 + %0"), "{text}");
}

#[test]
fn scratch_writes_require_dead_abi_lanes_without_observers() {
    let source = "fn @caller() -> () {
entry:
    write_reg[10, bv64] 42:bv64
    EXIT
}";
    let f = Fixture::new(&source.replace("EXIT", "ret"));
    assert!(!f.show(false).contains("r10:bv64 ="));
    assert!(f.show(true).contains("write_reg[r10, bv64]"));
    assert!(f.render_frame(&PseudoOptions::default(), MemoryContract::Normal, None, None,
        FrameContract::StrictFlatMemory).contains("r10:bv64 ="));
    for exit in ["trap_exit[3]", "barrier[2]\nret", "indirect_jump 0:bv32, 0x8000:bv64",
                 "call 0:bv32, 0x2000:bv64, done\ndone: %v: bv64 = read_reg[10, bv64]\nwrite_reg[0, bv64] %v\nret"] {
        let text = Fixture::new(&source.replace("EXIT", exit)).show(false);
        assert!(text.contains("r10:bv64 ="), "{text}");
    }
    let mut f = Fixture::new(&source.replace("EXIT", "call 0:bv32, 0x2000:bv64, done\ndone: ret"));
    for (body, keep) in [("ret", false), ("barrier[2]\nret", true),
                         ("%v: bv64 = read_reg[10, bv64]\nwrite_reg[0, bv64] %v\nret", true)] {
        f.functions.insert(CALLEE, parse(&format!("fn @child() -> () {{\nentry: {body}\n}} ")).unwrap());
        let text = f.show(false);
        assert_eq!(text.contains("r10:bv64 = 0x2a:bv64") || text.contains("child(r10 = 0x2a:bv64)"), keep, "{text}");
    }
}

#[test]
fn clobbered_saved_base_keeps_post_call_alignment_trap_and_observer() {
    let mut f = Fixture::new("fn @caller() -> bv64 {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %p: bv64 = add %sp, 16:bv64
    write_reg[3, bv64] %p
    write_reg[10, bv64] 42:bv64
    call 0:bv32, 0x2000:bv64, next
next:
    %base: bv64 = read_reg[3, bv64]
    %lo: bv3 = extract[0, bv3] %base
    %bad: bv1 = ne %lo, 0:bv3
    br_if %bad, trap, ok
trap:
    trap_exit[4]
ok:
    %v: bv64 = read_mem[bv64, le, align=8] %base
    ret %v
}");
    f.functions.insert(CALLEE, parse("fn @callee() -> () {
entry:
    %sp: bv64 = read_reg[4, bv64]
    %pop: bv64 = add %sp, 8:bv64
    %unaligned: bv64 = add %pop, 1:bv64
    write_reg[4, bv64] %pop
    write_reg[3, bv64] %unaligned
    ret
}").unwrap());
    let text = f.show(false);
    let caller = text.split("fn callee(").next().unwrap();
    assert!(caller.contains("guard(") && caller.contains("trap_exit") || caller.contains("misaligned") || caller.contains("trap["),
        "alignment trap must not be proved/omitted after clobbered rbx:\n{caller}");
    assert!(caller.contains("r10:bv64 = 0x2a:bv64") || caller.contains("0x2a:bv64"),
        "surviving trap must preserve observer visibility of prior scratch write:\n{caller}");
}
