//! Reachability and assertions at block terminators over the path projection.
use ir_analysis::value::analyze;
use ir_core::{
    ast::{BlockId, Bits, Function, Operand, ValueId, Width},
    text::parse,
};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{Cmp, Scope, Verdict, Witness, assert, reach},
    path::Limits,
};

fn verdicts(f: &Function, image: &ReadOnlyImage<'_>, run: impl FnOnce(&Scope<'_, '_>) -> Result<Vec<Verdict>, String>) -> Result<Vec<Verdict>, String> {
    let facts = analyze(f)?;
    run(&Scope { function: f, facts: &facts, readonly: image, frame: None, limits: Limits::default() })
}

fn value(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

/// `x * x` is 0 or 1 modulo 4, which only bit-level reasoning shows.
const SQUARES: &str = "fn @squares(%x: bv8) -> bv8 {
  entry:
    %square: bv8 = mul %x, %x
    %low: bv8 = and %square, 3:bv8
    %two: bv1 = eq %low, 2:bv8
    br_if %two, impossible, possible
  impossible:
    ret 0:bv8
  possible:
    %big: bv1 = ult 200:bv8, %x
    br_if %big, large, small
  large:
    ret %x
  small:
    ret %low
}";

#[test]
fn reachability_is_proved_or_witnessed() -> Result<(), String> {
    let f = parse(SQUARES)?;
    let image = ReadOnlyImage::new(&[])?;
    let [impossible, large] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(1))?, reach(scope, BlockId(3))?]))?
        .try_into().map_err(|_| "two verdicts")?;
    assert_eq!(impossible, Verdict::Proved);
    let Verdict::Witnessed(Witness { params, .. }) = large else { return Err(format!("{large:?}")) };
    assert!(params[0].low_u64() > 200, "{params:?}");
    Ok(())
}

#[test]
fn wide_witnesses_keep_every_bit() -> Result<(), String> {
    let f = parse("fn @wide(%x: bv128) -> () {
      entry:
        %hit: bv1 = eq %x, 0x10000000000000000:bv128
        br_if %hit, yes, no
      yes:
        ret
      no:
        ret
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let [hit] = verdicts(&f, &image, |scope| Ok(vec![reach(scope, BlockId(1))?]))?.try_into().map_err(|_| "one verdict")?;
    let Verdict::Witnessed(Witness { params, .. }) = hit else { return Err(format!("{hit:?}")) };
    let width = Width::new(128).ok_or("width")?;
    assert_eq!(params, [Bits::parse(width, "0x10000000000000000")?]);
    Ok(())
}

#[test]
fn assertions_are_proved_or_refuted_with_the_value() -> Result<(), String> {
    let f = parse(SQUARES)?;
    let image = ReadOnlyImage::new(&[])?;
    // %low is a square modulo 4 at the `small` return: never 2 or 3.
    let low = value(2);
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(4), &low, Cmp::Ule, 1)?,
        assert(scope, BlockId(4), &low, Cmp::Eq, 0)?,
        assert(scope, BlockId(3), &value(0), Cmp::Ugt, 200)?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved);
    let Verdict::Witnessed(Witness { value: Some(v), params, .. }) = &results[1] else { return Err(format!("{:?}", results[1])) };
    assert_eq!(v.low_u64(), 1);
    assert_eq!(params[0].low_u64() % 2, 1, "odd squares are 1 modulo 4");
    assert_eq!(results[2], Verdict::Proved);
    assert!(verdicts(&f, &image, |scope| Ok(vec![assert(scope, BlockId(4), &low, Cmp::Eq, 256)?])).is_err());
    Ok(())
}

#[test]
fn immutable_table_loads_are_rom_reads() -> Result<(), String> {
    // A 256-entry halfword table indexed by a byte: entry i is 3 * i + 1.
    let table: Vec<u8> = (0..256u16).flat_map(|i| (3 * i + 1).to_le_bytes()).collect();
    let ranges = [(0x1000, table.as_slice())];
    let image = ReadOnlyImage::new(&ranges)?;
    let f = parse("fn @lookup(%i: bv8) -> bv16 {
      entry:
        %index: bv32 = zext[bv32] %i
        %offset: bv32 = shl %index, 1:bv32
        %address: bv32 = add %offset, 0x1000:bv32
        %entry: bv16 = read_mem[bv16, le, align=2] %address
        ret %entry
    }")?;
    let entry = value(4);
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(0), &entry, Cmp::Ule, 766)?,
        assert(scope, BlockId(0), &entry, Cmp::Ne, 3 * 77 + 1)?,
        assert(scope, BlockId(0), &entry, Cmp::Ne, 2)?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved, "the largest entry is 3 * 255 + 1");
    let Verdict::Witnessed(Witness { params, value: Some(v), .. }) = &results[1] else { return Err(format!("{:?}", results[1])) };
    assert_eq!((params[0].low_u64(), v.low_u64()), (77, 232));
    assert_eq!(results[2], Verdict::Proved, "no entry is 2");
    Ok(())
}

#[test]
fn unmodeled_values_never_yield_witnesses() -> Result<(), String> {
    let f = parse("fn @device() -> bv8 {
      entry:
        %d: bv8 = device_read[3, bv8]
        %masked: bv8 = and %d, 15:bv8
        ret %masked
    }")?;
    let image = ReadOnlyImage::new(&[])?;
    let results = verdicts(&f, &image, |scope| Ok(vec![
        assert(scope, BlockId(0), &value(1), Cmp::Ult, 16)?,
        assert(scope, BlockId(0), &value(1), Cmp::Ult, 8)?,
    ]))?;
    assert_eq!(results[0], Verdict::Proved, "a sound bound needs no exact model");
    assert!(matches!(results[1], Verdict::Unknown(_)), "{:?}", results[1]);
    Ok(())
}
