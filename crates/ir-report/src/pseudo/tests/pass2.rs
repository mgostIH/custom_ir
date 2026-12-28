use super::*;
use ir_core::ast::ValueId;
use serde_json::Value;

type Test = Result<(), Box<dyn std::error::Error>>;

fn text(source: &str) -> Result<String, Box<dyn std::error::Error>> {
    let f = fixture(source, PseudoOptions::default())?;
    DecompVerifier::verify(&f)?;
    Ok(f.render())
}

#[test]
fn difference_is_exact_modulo_every_small_width() -> Test {
    for bits in 1..=8 {
        let mask = (1u16 << bits) - 1;
        for x in 0..=mask {
            for y in 0..=mask {
                let a = !x & y;
                assert_eq!((y ^ x).wrapping_sub(a + a) & mask, x.wrapping_sub(y) & mask);
            }
        }
    }
    let source = "fn @obf_easy(%x: bv32, %y: bv32) -> bv32 {
        entry: %xy: bv32 = xor %y, %x
            %n: bv32 = not %x
            %a: bv32 = and %n, %y
            %twice: bv32 = add %a, %a
            %d: bv32 = sub %xy, %twice
            ret %d
    }";
    let result = text(source)?;
    assert!(
        result.contains("%0 - %1") && !result.contains(" ^ "),
        "{result}"
    );
    let borrow = source.replace("= sub %xy, %twice", ", %cf: bv1, %of: bv1 = sbb %xy, %twice, 0:bv1");
    assert!(text(&borrow)?.contains("%0 - %1"));
    let with_borrow = text(&borrow.replace("0:bv1", "1:bv1"))?;
    assert!(with_borrow.contains(" ^ ") && with_borrow.contains(" - zext32("), "{with_borrow}");
    let with_flags = borrow.replace("-> bv32", "-> (bv32, bv1)").replace("ret %d", "ret %d, %cf");
    assert!(text(&with_flags)?.contains("sbb<bv32>"));
    let near_miss = text(&source.replace("add %a, %a", "add %a, %x"))?;
    assert!(near_miss.contains(" ^ "), "{near_miss}");
    let strict = fixture(
        source,
        PseudoOptions {
            strict: true,
            ..Default::default()
        },
    )?
    .render();
    assert!(
        strict.contains("xor %1, %0") && strict.contains("sub %2, %5"),
        "{strict}"
    );
    assert_eq!(
        strict.as_bytes(),
        fixture(
            source,
            PseudoOptions {
                strict: true,
                assume_unobserved_immutable_reads: true,
                ..Default::default()
            }
        )?
        .render()
        .as_bytes()
    );
    Ok(())
}

#[test]
fn even_word_offset_requires_a_zero_carry_and_a_spare_shift_bit() -> Test {
    let source = "fn @parity(%x: bv32) -> bv1 {
        entry: %shl: bv32 = shl %x, 16:bv32
            %offset: bv32 = ashr %shl, 15:bv32
            %addr: bv32, %cf: bv1, %of: bv1 = adc %offset, 0x3000:bv32, 0:bv1
            %odd: bv1 = extract[0, bv1] %addr
            ret %odd
    }";
    assert!(!text(source)?.contains("extract<0, bv1>"));
    for nearby in [source.replace("0x3000", "0x3001"), source.replace("0:bv1", "1:bv1"),
        source.replace("15:bv32", "16:bv32")] {
        let listing = text(&nearby)?;
        assert!(listing.contains("extract<0, bv1>"), "{listing}");
    }
    Ok(())
}

#[test]
fn typed_operators_and_canonical_constant_side() -> Test {
    for (op, expected) in [("ult", ">u"), ("ule", ">=u"), ("slt", ">s"), ("sle", ">=s")] {
        let result = text(&format!(
            "fn @cmp(%x: bv32) -> bv1 {{ entry: %c: bv1 = {op} 4:bv32, %x\nret %c\n}}"
        ))?;
        assert!(result.contains(&format!("%0 {expected} 4)")), "{result}");
        assert!(
            !result.contains("u32(") && !result.contains("s32("),
            "{result}"
        );
    }
    for (op, spelling) in [
        ("ashr", ">>s"),
        ("lshr", ">>u"),
        ("and", "&"),
        ("udiv", "udiv"),
        ("sdiv", "sdiv"),
        ("urem", "urem"),
        ("srem", "srem"),
    ] {
        let result = text(&format!(
            "fn @bits(%x: bv32) -> bv32 {{ entry: %d: bv32 = {op} %x, 2:bv32\nret %d\n}}"
        ))?;
        assert!(
            result.contains(spelling) && !result.contains("0x2:bv32"),
            "{result}"
        );
    }
    Ok(())
}

#[test]
fn slices_extensions_and_mask_dag_preserve_effects() -> Test {
    let result = text("fn @avx2_int_lanes(%x: bv64, %z: bv8, %a: bv1, %b: bv1, %c: bv1) -> (bv64, bv32, bv8, bv1, bv1) {
        entry: %hi: bv32 = extract[32, bv32] %x
            %lo: bv32 = trunc[bv32] %x
            %same: bv64 = concat %hi, %lo
            %u: bv16 = zext[bv16] %z
            %w: bv32 = zext[bv32] %u
            %ins: bv64 = concat %hi, %w
            %byte: bv8 = extract[0, bv8] %ins
            %a1: bv1 = or %a, %b
            %c1: bv1 = or %c, %b
            %both: bv1 = or %a1, %c1
            %event: bv1 = device_read[7, bv1]
            %zero: bv1 = and 0:bv1, %event
            ret %same, %w, %byte, %both, %zero
    }")?;
    assert!(
        !result.contains("concat") && !result.contains("zext16") && !result.contains(" & "),
        "{result}"
    );
    assert!(
        result.contains("zext32(%1)") && result.matches(" | ").count() == 2,
        "{result}"
    );
    assert_eq!(result.matches("device_read[7,").count(), 1, "{result}");
    let signed = text(
        "fn @sx(%x: bv8) -> bv64 { entry: %a: bv16 = sext[bv16] %x\n%b: bv64 = sext[bv64] %a\nret %b\n}",
    )?;
    assert!(signed.contains("sext64(%0)"), "{signed}");
    let stack = text(
        "fn @offset(%sp: bv64) -> bv64 { entry: %s: bv64 = sub %sp, 24:bv64\n%a: bv64 = sub %s, 48:bv64\nret %a\n}",
    )?;
    assert!(stack.contains("%0 - 0x48"), "{stack}");
    Ok(())
}

#[test]
fn zero_masks_test_every_limb_of_a_wide_literal() -> Test {
    for op in ["and", "or"] {
        let mask = |k| {
            format!(
                "fn @wide(%x: bv128) -> bv128 {{
            entry: %y: bv128 = {op} {k}:bv128, %x
                ret %y
        }}"
            )
        };
        let zero = text(&mask("0"))?;
        let expected = if op == "and" {
            "return 0x0;"
        } else {
            "return (%0);"
        };
        assert!(zero.contains(expected), "{zero}");
        let high = text(&mask("0x10000000000000000"))?;
        let symbol = if op == "and" { " & " } else { " | " };
        assert!(
            high.contains(symbol) && high.contains("0x10000000000000000"),
            "{high}"
        );
    }
    Ok(())
}

#[test]
fn carry_and_borrow_are_shortened_only_when_the_flags_die() -> Test {
    for op in ["adc", "sbb"] {
        let body = format!("entry: %r: bv32, %c: bv1, %o: bv1 = {op} %x, %y, %in");
        let decl = "fn @carry(%x: bv32, %y: bv32, %in: bv1)";
        let short = text(&format!("{decl} -> bv32 {{ {body}\nret %r\n}}"))?;
        assert!(
            short.contains("zext32(%2)") && !short.contains(op),
            "{short}"
        );
        for flag in ["%c", "%o"] {
            let full = text(&format!(
                "{decl} -> (bv32, bv1) {{ {body}\nret %r, {flag}\n}}"
            ))?;
            assert!(full.contains(op) && full.contains("%5"), "{full}");
        }
    }
    Ok(())
}

#[test]
fn zero_is_scoped_to_the_dominated_edge_not_a_parallel_join() -> Test {
    let src = "fn @sqlite3_strnicmp(%x: bv32) -> bv32 {
        entry: %zero: bv1 = eq %x, 0:bv32
            br_if %zero, yes, no
        yes: %r: bv32 = add %x, 1:bv32
            ret %r
        no: %q: bv32 = add %x, 2:bv32
            ret %q
    }";
    let result = text(src)?;
    assert!(
        result.contains("return 1;") && result.contains("%0 + 2"),
        "{result}"
    );
    let joined = text(
        "fn @parallel(%x: bv32) -> bv32 {
        entry: %z: bv1 = eq %x, 0:bv32
            br_if %z, yes, yes
        yes: %r: bv32 = add %x, 1:bv32
            ret %r
    }",
    )?;
    assert!(
        joined.contains("%0 + 1") && !joined.contains("return 1;"),
        "{joined}"
    );
    Ok(())
}

#[test]
fn vector_masks_require_all_ones_and_exact_high_bit_order() -> Test {
    let src = "fn @avx2_memchr_kernel(%a: bv64, %b: bv64, %needle: bv32) -> (bv64, bv64, bv2) {
        entry: %broadcast: bv64 = concat %needle, %needle
            %a0: bv32 = trunc[bv32] %a
            %a1: bv32 = extract[32, bv32] %a
            %b0: bv32 = trunc[bv32] %b
            %b1: bv32 = extract[32, bv32] %b
            %e0: bv1 = eq %a0, %b0
            %e1: bv1 = eq %a1, %b1
            %m0: bv32 = select %e0, 0xffffffff:bv32, 0:bv32
            %m1: bv32 = sext[bv32] %e1
            %m: bv64 = concat %m1, %m0
            %s0: bv1 = extract[31, bv1] %a
            %s1: bv1 = extract[63, bv1] %a
            %signs: bv2 = concat %s1, %s0
            ret %broadcast, %m, %signs
    }";
    let result = text(src)?;
    for piece in [
        "broadcast<",
        "packed_eq_mask<bv32>(%0, %1)",
        "pack_high_bits<bv32>(%0)",
    ] {
        assert!(result.contains(piece), "{result}");
    }
    let bad = text(
        &src.replace("0xffffffff", "1")
            .replace("%s1, %s0", "%s0, %s1"),
    )?;
    assert!(
        !bad.contains("packed_eq_mask") && !bad.contains("pack_high_bits"),
        "{bad}"
    );
    Ok(())
}

#[test]
fn fp_literals_expand_at_the_single_effect_owner() -> Test {
    let mut f = fixture(
        "fn @fp() -> bv32 {
        entry: %one: bv32, %f: bv5 = fadd[f32, ieee] 0x3f800000:bv32, 0x80000000:bv32, 0:bv3
            %nan: bv32, %g: bv5 = fmul[f32, ieee] %one, 0x7f800123:bv32, 0:bv3
            ret %nan
    }",
        PseudoOptions::default(),
    )?;
    let compact = f.render();
    assert!(
        compact.contains("1.0f, -0.0f") && compact.contains("bits_f32(0x7f800123)"),
        "{compact}"
    );
    let id = f
        .expressions
        .iter()
        .position(|e| e.value() == Some(ValueId(0)))
        .ok_or("fp result")?;
    f.toggle_expansion(ExprId(id))?;
    DecompVerifier::verify(&f)?;
    let expanded = f.render();
    assert!(
        expanded.contains("0x80000000:bv32") && expanded.matches("0x3f800000").count() == 1,
        "{expanded}"
    );
    f.toggle_expansion(ExprId(id))?;
    assert_eq!(f.render(), compact);
    Ok(())
}

#[test]
fn guard_comments_stay_inside_snapshot_and_collapse_never_creates_empty_zoom() -> Test {
    let mut f = fixture(
        "fn @guard(%bad: bv1, %sticky: bv1) -> () {
        entry: br_if %bad, fault, success
        fault: write_reg[17, bv1] %sticky
            trap[2]
            trap_exit[2]
        success: ret
    }",
        PseudoOptions::default(),
    )?;
    let trap = f
        .provenance()
        .statement(Site::Term(BlockId(1)))
        .ok_or("trap")?;
    f.set_node_comment(trap, Some("inside fault snapshot".into()))?;
    let listing = f.render();
    assert_eq!(
        listing.matches("inside fault snapshot").count(),
        1,
        "{listing}"
    );
    let (_, after) = listing
        .split_once("inside fault snapshot")
        .ok_or("comment")?;
    assert!(
        after.find("trap_exit[2]") < after.find('}') && after.contains("trap_exit[2]"),
        "{listing}"
    );
    let fault = f.zoom([BlockId(1)])?.render();
    assert_eq!(fault.matches("inside fault snapshot").count(), 1, "{fault}");
    assert!(
        fault.contains("trap_exit[2]") && !fault.contains("require("),
        "{fault}"
    );
    for i in 0..3 {
        f.toggle_collapse(f.block(BlockId(i)).ok_or("block")?)?;
    }
    assert!(f.zoom([]).is_err());
    assert!(f.render().contains("trap_exit[2]"));
    let doc: Value = serde_json::from_str(&f.to_json()?)?;
    assert!(doc["functions"][0]["zoom"].is_null());
    assert!(f.zoom([BlockId(0)])?.render().contains("bb0"));
    Ok(())
}
