use ir_analysis::value::optimize_with_facts;
use ir_core::{ast::Function, text::parse};
use ir_passes::canonical_body;
use ir_sat::equiv::{ObservationKind, equivalence};

fn canonical(source: &str) -> Result<Function, String> {
    canonical_body(&parse(source)?, &ir_passes::CANONICAL)
}

fn validate(source: &Function) -> Result<Function, String> {
    let optimized = optimize_with_facts(source.clone())?;
    if let Some(witness) = equivalence(source, &optimized)? {
        return Err(format!("{}: fact-guided optimization changed behavior: {witness:?}", source.name));
    }
    Ok(optimized)
}

#[test]
fn boolean_and_widened_guards_remain_exact_through_merges() -> Result<(), String> {
    // Vary guard polarity, comparison reflexivity, and the operand widths independently
    // of the bv1 flags. The two edges of the second branch target the same block but
    // supply arguments in different orders.
    let guard_ops = ["and", "or", "xor"];
    let self_ops = ["eq", "ne", "ule", "ult", "sle", "slt"];
    for (i, width) in (1..=8).enumerate() {
        let boolean = guard_ops[i % guard_ops.len()];
        let self_cmp = self_ops[i % self_ops.len()];
        let (compare, constant) = match i % 4 {
            0 => ("eq", 0),
            1 => ("ne", 0),
            2 => ("eq", 1),
            _ => ("ne", 1),
        };
        let source = canonical(&format!(
            "fn @guards_bv{width}(%x: bv{width}, %y: bv{width}, %p: bv1, %q: bv1) -> (bv{width}, bv1) {{
                entry:
                    %bool: bv1 = {boolean} %p, %q
                    br_if %bool, left, right
                left:
                    %inc: bv{width} = add %x, 1:bv{width}
                    %lt: bv1 = ult %x, %y
                    jump join(%inc, %y, %lt)
                right:
                    %dec: bv{width} = sub %y, 1:bv{width}
                    %sl: bv1 = slt %y, %x
                    jump join(%dec, %x, %sl)
                join(%a: bv{width}, %b: bv{width}, %flag: bv1):
                    %wide: bv8 = zext[bv8] %flag
                    %test: bv1 = {compare} {constant}:bv8, %wide
                    br_if %test, choose(%a, %b), choose(%b, %a)
                choose(%first: bv{width}, %second: bv{width}):
                    %self: bv1 = {self_cmp} %first, %first
                    br_if %self, reflexive, strict
                reflexive:
                    ret %first, %flag
                strict:
                    %combined: bv{width} = xor %first, %second
                    ret %combined, %bool
            }}"
        ))?;
        validate(&source)?;
    }
    Ok(())
}

fn guarded_mask(width: u16, fallback: &str) -> Result<Function, String> {
    // Keep distinct incoming arguments so canonical L1 preserves the guarded
    // parameter rather than substituting the original, unconstrained %raw.
    canonical(&format!(
        "fn @guarded_mask_bv{width}(%x: bv{width}, %y: bv{width}, %zero: bv1) -> bv{width} {{
            entry:
                %raw: bv{width} = add %x, %y
                %small: bv1 = ult %raw, 2:bv{width}
                %widened: bv8 = zext[bv8] %small
                %test: bv1 = ne 0:bv8, %widened
                br_if %test, guarded(%raw), large
            large:
                br_if %zero, guarded(0:bv{width}), unguarded
            guarded(%value: bv{width}):
                %masked: bv{width} = and %value, 1:bv{width}
                ret %masked
            unguarded:
                {fallback}
        }}"
    ))
}

#[test]
fn guarded_known_bits_can_remove_a_mask_but_do_not_escape_the_guard() -> Result<(), String> {
    for width in 2..=8 {
        let source = guarded_mask(width, "ret %raw")?;
        let optimized = validate(&source)?;
        let plain = ir_passes::optimize(&source)?;
        let insts = |f: &Function| f.blocks.iter().map(|block| block.insts.len()).sum::<usize>();
        assert!(
            insts(&optimized) < insts(&plain),
            "bv{width}: guarded mask was not removed"
        );
    }
    Ok(())
}

#[test]
fn sat_rejects_leaking_a_guard_fact_to_the_unguarded_arm() -> Result<(), String> {
    let source = guarded_mask(8, "ret %raw")?;
    let optimized = optimize_with_facts(source)?;
    // The mask is sound in the guarded arm, but applying it to the original SSA
    // value on the other arm silently discards input-dependent bits.
    let wrong = guarded_mask(8, "%leaked: bv8 = and %raw, 1:bv8\nret %leaked")?;
    let witness = equivalence(&optimized, &wrong)?.ok_or("guard leak should be observable")?;
    assert_eq!(witness.left.kind, ObservationKind::Return);
    assert_eq!(witness.right.kind, ObservationKind::Return);
    let original = witness.left.args[0].low_u64();
    assert!(original >= 2, "{witness:?}");
    assert_eq!(witness.right.args[0].low_u64(), original & 1);
    Ok(())
}
