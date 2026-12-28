#[test]
fn reachable_mxcsr_guard_remains_inside_the_structured_loop() {
    let text = Fixture::new("fn @walk(%again: bv1) -> () {
entry:
    jump loop
loop:
    %state: bv32 = read_reg[23, bv32]
    %mask: bv32 = and %state, 0xffff9fc0:bv32
    %ok: bv1 = eq %mask, 0x1f80:bv32
    br_if %ok, step, fault
step:
    br_if %again, loop, done
fault:
    trap_exit[fp_control_state]
done:
    ret
}").show(false);
    let (_, body) = text.split_once("do {").unwrap();
    assert!(body.contains("require_default_mxcsr") && body.contains("} while (%0);")
        && !text.contains("goto bb1;"), "{text}");
}

#[test]
fn mxcsr_disclosure_tracks_removed_register_write_even_when_ssa_is_used() {
    let text = Fixture::new("fn @snapshot() -> bv32 {
entry:
    %state: bv32 = read_reg[23, bv32]
    %merged: bv32 = or %state, 1:bv32
    write_reg[23, bv32] %merged
    ret %merged
}").show(false);
    assert!(text.contains("MXCSR sticky writes: 1 elided, 0 retained") && text.contains("| 1)")
        && !text.contains("mxcsr = "), "{text}");
}

#[test]
fn sse_status_and_sse_complete_match_exact_x86_pack_and_reject_bad_shapes() {
    let pack = |bit0: u16, bit1: u16, de_expr: &str, de_setup: &str, second_flags: &str| {
        format!("fn @sse(%m: bv32, %f: bv5, %g: bv5, %a: bv32, %b: bv32, %raw: bv1) -> bv32 {{
entry:
    {de_setup}
    %f0: bv1 = extract[{bit0}, bv1] %f
    %f1: bv1 = extract[{bit1}, bv1] %f
    %f2: bv1 = extract[2, bv1] %f
    %f3: bv1 = extract[3, bv1] %f
    %f4: bv1 = extract[4, bv1] {second_flags}
    %s2: bv2 = concat %f0, %f1
    %s3: bv3 = concat %s2, %f2
    %s4: bv4 = concat %s3, %f3
    %s5: bv5 = concat %s4, {de_expr}
    %s6: bv6 = concat %s5, %f4
    %w: bv32 = zext[bv32] %s6
    %out: bv32 = or %m, %w
    ret %out
}}")
    };
    let plain = Fixture::new(&pack(0, 1, "0:bv1", "", "%f"));
    let text = plain.show(false);
    assert!(text.contains("sse_complete(%0, %1)"), "{text}");
    assert!(text.contains("FP bookkeeping: expand") && !text.contains("sse_status(f):bv6 ="), "{text}");
    assert!(!text.contains("concat<bv6>"), "{text}");
    let strict_text = plain.show(true);
    assert!(strict_text.contains("concat ") && !strict_text.contains("sse_complete(") && !strict_text.contains("sse_status("), "{strict_text}");

    let gated_setup = "%hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %raw, %neither";
    let other_text = Fixture::new(&pack(0, 1, "%de", gated_setup, "%f")).show(false);
    assert!(other_text.contains("sse_complete(%0, %1, de=%5)"), "{other_text}");
    assert!(!other_text.contains("default de=0."), "{other_text}");

    let one_setup = "%mag: bv32 = and %a, 0x7fffffff:bv32\n    %off: bv32 = sub %mag, 1:bv32\n    %sub: bv1 = ule %off, 0x7ffffe:bv32\n    %hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %sub, %neither";
    let one_text = Fixture::new(&pack(0, 1, "%de", one_setup, "%f")).show(false);
    assert!(one_text.contains("sse_complete(%0, %1, de=denormal_f32(%3))"), "{one_text}");
    for (bits, expected) in [("0x3f800000", "sse_complete(%0, %1)"), ("0x80000001", "sse_complete(%0, %1, de=1)")] {
        let setup = one_setup.replace("and %a,", &format!("and {bits}:bv32,"));
        let folded = Fixture::new(&pack(0, 1, "%de", &setup, "%f")).show(false);
        assert!(folded.contains(expected), "{folded}");
    }

    let two_setup = "%rmag: bv32 = and %a, 0x7fffffff:bv32\n    %lmag: bv32 = and %b, 0x7fffffff:bv32\n    %roff: bv32 = sub %rmag, 1:bv32\n    %loff: bv32 = sub %lmag, 1:bv32\n    %rsub: bv1 = ule %roff, 0x7ffffe:bv32\n    %lsub: bv1 = ule %loff, 0x7ffffe:bv32\n    %rnot: bv1 = ule %rmag, 0x7f800000:bv32\n    %lnot: bv1 = ule %lmag, 0x7f800000:bv32\n    %rde: bv1 = and %rsub, %lnot\n    %lde: bv1 = and %lsub, %rnot\n    %den: bv1 = or %rde, %lde\n    %hi: bv2 = extract[3, bv2] %f\n    %neither: bv1 = eq %hi, 0:bv2\n    %de: bv1 = and %den, %neither";
    let two_text = Fixture::new(&pack(0, 1, "%de", two_setup, "%f")).show(false);
    assert!(two_text.contains("sse_complete(%0, %1, de=denormal_f32(%3, %4))"), "{two_text}");
    for (bits, expected) in [("0x3f800000", "sse_complete(%0, %1, de=denormal_f32(%3))"), ("0x7f800001", "sse_complete(%0, %1)")] {
        let setup = two_setup.replace("and %b,", &format!("and {bits}:bv32,"));
        let folded = Fixture::new(&pack(0, 1, "%de", &setup, "%f")).show(false);
        assert!(folded.contains(expected), "{folded}");
    }

    let bad_f64_pack = "fn @sse64(%m: bv32, %f: bv5, %a: bv64) -> bv32 {
entry:
    %mag: bv64 = and %a, 0x7fffffffffffffff:bv64
    %off: bv64 = sub %mag, 1:bv64
    %sub: bv1 = ule %off, 0xffffffffffffe:bv64
    %hi: bv2 = extract[3, bv2] %f
    %neither: bv1 = eq %hi, 0:bv2
    %de: bv1 = and %sub, %neither
    %f0: bv1 = extract[0, bv1] %f
    %f1: bv1 = extract[1, bv1] %f
    %f2: bv1 = extract[2, bv1] %f
    %f3: bv1 = extract[3, bv1] %f
    %f4: bv1 = extract[4, bv1] %f
    %s2: bv2 = concat %f0, %f1
    %s3: bv3 = concat %s2, %f2
    %s4: bv4 = concat %s3, %f3
    %s5: bv5 = concat %s4, %de
    %s6: bv6 = concat %s5, %f4
    %w: bv32 = zext[bv32] %s6
    %out: bv32 = or %m, %w
    ret %out
}";
    let f64_text = Fixture::new(bad_f64_pack).show(false);
    assert!(f64_text.contains("sse_complete(%0, %1, de=denormal_f64(%2))"), "{f64_text}");
    let one = Fixture::new(&bad_f64_pack.replace("and %a,", "and 0x3ff0000000000000:bv64,")).show(false);
    assert!(one.contains("sse_complete(%0, %1)") && !one.contains("denormal_f64("), "{one}");

    for bad in [
        pack(1, 0, "0:bv1", "", "%f"),
        pack(0, 1, "%raw", "", "%f"),
        pack(0, 1, "0:bv1", "", "%g"),
    ] {
        let text = Fixture::new(&bad).show(false);
        assert!(!text.contains("sse_status(") && !text.contains("sse_complete("), "{text}");
    }
}

#[test]
fn insert_low_rewrites_only_exact_preserving_concats() {
    let text = Fixture::new("fn @ins(%old64: bv64, %low8: bv8, %old128: bv128, %low32: bv32) -> (bv64, bv128, bv64) {
entry:
    %hi56: bv56 = extract[8, bv56] %old64
    %out64: bv64 = concat %hi56, %low8
    %hi96: bv96 = extract[32, bv96] %old128
    %out128: bv128 = concat %hi96, %low32
    %zero64: bv64 = zext[bv64] %low32
    ret %out64, %out128, %zero64
}").show(false);
    assert!(text.contains("insert_low8(%0, %1)"), "{text}");
    assert!(text.contains("insert_low32(%2, %3)"), "{text}");
    assert!(text.contains("zext64(%3)"), "{text}");
    assert!(text.contains("insert_low8(x:bv64, v:bv8):bv64 = concat(x[63:8], v)."), "{text}");
    assert!(text.contains("insert_low32(x:bv128, v:bv32):bv128 = concat(x[127:32], v)."), "{text}");

    let wrong = Fixture::new("fn @bad(%old64: bv64, %low16: bv16, %low8: bv8) -> (bv64, bv64) {
entry:
    %hi48: bv48 = extract[16, bv48] %old64
    %out16: bv64 = concat %hi48, %low16
    %lo56: bv56 = extract[0, bv56] %old64
    %out_lo: bv64 = concat %lo56, %low8
    ret %out16, %out_lo
}").show(false);
    assert!(!wrong.contains("insert_low"), "{wrong}");
}

#[test]
fn pseudo_windows_and_slice_projection_keep_flat_blocks_and_mappings() {
    use ir_report::pseudo::PseudoWindow;
    use std::collections::BTreeSet;
    let mut fixture = Fixture::new("fn @win(%x: bv64, %c: bv1) -> bv64 {
entry:
    %a: bv64 = read_mem[bv64, le, align=1] %x
    br_if %c, left, right
left:
    %b: bv64 = add %a, 2:bv64
    jump join(%b)
right:
    %d: bv64 = add %x, 3:bv64
    jump join(%d)
join(%r: bv64):
    %dead: bv64 = add %r, 99:bv64
    %t: bv64 = add %r, 4:bv64
    ret %t
}");
    fixture.provenance.entry(ENTRY).or_default().insert(
        Site::Inst(BlockId(1), 0),
        Arc::from([SourceInst { address: address(0x1010), bytes: Box::from([0x90]) }]),
    );
    let blocks_win = PseudoWindow::Blocks {
        blocks: BTreeSet::from([3]),
        limit_blocks: None,
    };
    let blocks_text = fixture.render(
        &PseudoOptions { window: Some(&blocks_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(blocks_text.contains("Window: shown 1/4 blocks; omitted 3 blocks (window omission, not semantic elision)."), "{blocks_text}");
    assert!(blocks_text.contains("omitted incoming: bb1 @ 0x1010, bb2"), "{blocks_text}");
    assert!(!blocks_text.contains("if ("), "{blocks_text}");

    let around_win = PseudoWindow::AroundPc {
        pc: 0x1010,
        context: Some(ContextId(0)),
        radius_blocks: 0,
        limit_blocks: None,
    };
    let around_text = fixture.render(
        &PseudoOptions { window: Some(&around_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(around_text.contains("around 0x1010/ctx0 (radius=0 blocks)"), "{around_text}");
    assert!(around_text.contains("bb1:") && around_text.contains("omitted incoming: bb0") && around_text.contains("omitted outgoing: bb3"), "{around_text}");
    assert!(around_text.contains("external defs:"), "{around_text}");

    let slice_win = PseudoWindow::Slice {
        direction: "backward",
        seed: "site:bb3:0".into(),
        seed_sites: BTreeSet::from([Site::Inst(BlockId(3), 0), Site::Inst(BlockId(3), 1)]),
        retained_sites: BTreeSet::from([Site::Inst(BlockId(3), 1), Site::Term(BlockId(3))]),
        retained_blocks: BTreeSet::from([0, 3]),
        radius_blocks: Some(0),
        limit_blocks: None,
        header_notes: vec!["view=Canonical".into()],
    };
    let slice_text = fixture.render(
        &PseudoOptions { window: Some(&slice_win), ..PseudoOptions::default() },
        MemoryContract::Normal, None, None,
    );
    assert!(slice_text.contains("May-dependence on normal success at the seed, not executable IR or a reachability proof."), "{slice_text}");
    assert!(slice_text.contains("seed bb3:0 -> raw L1 fallback:"), "{slice_text}");
    assert!(slice_text.contains("seed bb3:1 -> bb3:term (folded"), "{slice_text}");
}

#[test]
fn ssa_join_masked_fp_demand_and_zext_rounding_origin() {
    let make = |tail: &str| format!("fn @join(%cond: bv1) -> bv1 {{
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    br_if %cond, left, right
left:
    jump merge(%s)
right:
    jump merge(%m)
merge(%joined: bv32):
    {tail}
}}");
    let control_only = Fixture::new(&make("%b13: bv1 = extract[13, bv1] %joined\n    %b14: bv1 = extract[14, bv1] %joined\n    %x: bv1 = xor %b13, %b14\n    %rm2: bv2 = concat %x, %b14\n    %rm3: bv3 = zext[bv3] %rm2\n    %bit: bv1 = extract[0, bv1] %rm3\n    ret %bit"));
    let text = control_only.show(false);
    assert!(text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{text}");
    assert!(!text.contains("mxcsr = ") && !text.contains("| 1)"), "{text}");

    let sticky_read = Fixture::new(&make("%bit: bv1 = extract[0, bv1] %joined\n    ret %bit"));
    let kept = sticky_read.show(false);
    // Dead architectural write is elided, while the SSA sticky value stays live for %joined[0].
    assert!(kept.contains("| 1)") && !kept.contains("mxcsr = "), "{kept}");

    let reg_read = Fixture::new(&make("%live: bv32 = read_reg[23, bv32]\n    %bit: bv1 = extract[0, bv1] %live\n    ret %bit"));
    let reg_kept = reg_read.show(false);
    assert!(!reg_kept.contains("MXCSR sticky writes: 1 elided"), "{reg_kept}");
    assert!(reg_kept.contains("mxcsr = "), "{reg_kept}");

    // Direct rounding origin normalization with a real Op::Fp and ZExt(bv3) mode:
    // keep %s independently live (via bit 0) so aliasing cannot hide capture->origin.
    let fp_rounding = Fixture::new("fn @round(%a: bv32, %b: bv32) -> bv32 {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    %b13: bv1 = extract[13, bv1] %s
    %b14: bv1 = extract[14, bv1] %s
    %x: bv1 = xor %b13, %b14
    %rm2: bv2 = concat %x, %b14
    %rm3: bv3 = zext[bv3] %rm2
    %res: bv32, %fl: bv5 = fadd[f32, daz=off, ftz=off, nan=first_negative, tininess=after, trap_subnormal=off] %a, %b, %rm3
    %mix: bv32 = xor %res, %s
    ret %mix
}");
    let fp_text = fp_rounding.show(false);
    assert!(fp_text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{fp_text}");
    let m_var = fp_text.lines()
        .find(|line| line.contains("read_reg<bv32>(mxcsr)"))
        .and_then(|line| line.trim_start().split(':').next())
        .unwrap_or_else(|| panic!("missing mxcsr read:\n{fp_text}"));
    let expected_rm = format!("= rm({m_var});");
    assert!(fp_text.lines().any(|line| line.trim_end().ends_with(&expected_rm)),
        "expected {expected_rm} from control_origin:\n{fp_text}");
    assert!(fp_text.contains(&format!("({m_var} | 1)")),
        "expected un-aliased sticky SSA value:\n{fp_text}");

    // Interprocedural masked SSA-join rounding callee must not retain the caller's sticky write.
    let mut interproc = Fixture::new("fn @caller(%cond: bv1) -> bv1 {
entry:
    %m: bv32 = read_reg[23, bv32]
    %s: bv32 = or %m, 0x1:bv32
    write_reg[23, bv32] %s
    call 0:bv32, 0x2000:bv64, done
done:
    ret %cond
}");
    interproc.functions.insert(CALLEE, parse("fn @callee(%cond: bv1) -> bv1 {
entry:
    %m: bv32 = read_reg[23, bv32]
    br_if %cond, left, right
left:
    jump merge(%m)
right:
    %m2: bv32 = or %m, 0x1:bv32
    jump merge(%m2)
merge(%joined: bv32):
    %b13: bv1 = extract[13, bv1] %joined
    %b14: bv1 = extract[14, bv1] %joined
    %x: bv1 = xor %b13, %b14
    %rm2: bv2 = concat %x, %b14
    %rm3: bv3 = zext[bv3] %rm2
    %bit: bv1 = extract[0, bv1] %rm3
    ret %bit
}").unwrap());
    let interproc_text = interproc.show(false);
    assert!(interproc_text.contains("MXCSR sticky writes: 1 elided, 0 retained"), "{interproc_text}");
    assert!(!interproc_text.contains("mxcsr = "), "{interproc_text}");
}
