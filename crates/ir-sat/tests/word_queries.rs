use ir_core::text::parse;
use ir_sat::{
    compare::{Contract, Verdict, compare},
    equiv::RamLimits,
};

fn compare_words(left: &str, right: &str) -> Result<Verdict, String> {
    let body = |s| {
        parse(&format!(
            "fn @pair(%x:bv64, %y:bv64) -> bv64 {{\n entry:\n {s}\n}}"
        ))
    };
    let limits = RamLimits {
        max_blocks: 16,
        max_ticks: 250_000,
        ..RamLimits::default()
    };
    Ok(compare(
        &body(left)?,
        &body(right)?,
        &Contract::default(),
        limits,
    ))
}

fn equivalent(left: &str, right: &str) -> Result<(), String> {
    let result = compare_words(left, right)?;
    if !matches!(result, Verdict::Equivalent(_)) {
        return Err(format!("{result:?}"));
    }
    Ok(())
}

#[test]
fn carry_identity() -> Result<(), String> {
    equivalent(
        "%bits:bv64 = xor %x, %y
        %common:bv64 = and %x, %y
        %carry:bv64 = shl %common, 1:bv64
        %sum:bv64 = add %bits, %carry
        ret %sum",
        "%sum:bv64 = add %x, %y\n ret %sum",
    )
}

#[test]
fn complementary_masks() -> Result<(), String> {
    equivalent(
        "%set:bv64 = or %x, 0x5a5a:bv64
        %clear:bv64 = and %x, 0xffffffffffffa5a5:bv64
        %delta:bv64 = sub %set, %clear
        ret %delta",
        "ret 0x5a5a:bv64",
    )
}

#[test]
fn masked_frame_offsets() -> Result<(), String> {
    equivalent(
        "%base:bv64 = and %x, 0xfffffffffffffff0:bv64
        %below:bv64 = sub %base, 48:bv64
        %slot:bv64 = add %below, %y
        %restored:bv64 = add %slot, 64:bv64
        %result:bv64 = sub %restored, %base
        ret %result",
        "%result:bv64 = add %y, 16:bv64\n ret %result",
    )
}

#[test]
fn sparse_difference() -> Result<(), String> {
    let result = compare_words(
        "%hit:bv1 = eq %x, 0x12345678:bv64
        %next:bv64 = add %y, 1:bv64
        %value:bv64 = select %hit, %next, %y
        ret %value",
        "ret %y",
    )?;
    let Verdict::Divergent(d) = result else {
        panic!("{result:?}")
    };
    assert_eq!(d.first, "return[0]");
    Ok(())
}

#[test]
fn wide_product_step() -> Result<(), String> {
    equivalent(
        "%next:bv64 = add %x, 1:bv64
        %value:bv64 = mul %next, %y
        ret %value",
        "%base:bv64 = mul %x, %y
        %value:bv64 = add %base, %y
        ret %value",
    )
}

#[test]
fn rolled_and_unrolled_offsets() -> Result<(), String> {
    equivalent(
        "jump header(0:bv64, %x)
        header(%i:bv64, %p:bv64):
          %done:bv1 = eq %i, 4:bv64
          br_if %done, exit, body
        body:
          %next:bv64 = add %i, 1:bv64
          %ptr:bv64 = add %p, %y
          jump header(%next, %ptr)
        exit: ret %p",
        "%offset:bv64 = mul %y, 4:bv64
          %ptr:bv64 = add %x, %offset
          ret %ptr",
    )
}

#[test]
fn wide_product_distribution() -> Result<(), String> {
    equivalent(
        "%sum:bv64 = add %x, %y
        %value:bv64 = mul %sum, %x
        ret %value",
        "%a:bv64 = mul %x, %x
        %b:bv64 = mul %x, %y
        %value:bv64 = add %a, %b
        ret %value",
    )
}

#[test]
fn guarded_bounds() -> Result<(), String> {
    use ir_analysis::view::PreparedFunction;
    use ir_core::ast::{BlockId, Term};
    use ir_passes::ReadOnlyImage;
    use ir_sat::{
        check::Scope,
        path::Limits,
        symabs::{Status, tighten},
    };
    use std::borrow::Cow;

    let f = parse(
        "fn @guard(%x:bv32, %y:bv32) -> bv32 {
        entry:
          %sum:bv32 = add %x, %y
          %ok:bv1 = ult %sum, 12345:bv32
          br_if %ok, taken, miss
        taken:
          %v:bv32 = add %y, %x
          ret %v
        miss: ret 0:bv32
    }",
    )?;
    let Term::Return(values) = &f.blocks[1].term else {
        panic!("missing return")
    };
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
    let scope = Scope::new(
        &prepared,
        Limits {
            max_calls: 128,
            ..Limits::default()
        },
    );
    let report = tighten(&scope, BlockId(1), &values[0])?;
    assert_eq!(report.status, Status::Complete, "{report:?}");
    let outer = report.outer.expect("reachable");
    assert!(outer.contains(0) && outer.contains(12344) && !outer.contains(12345));
    Ok(())
}
