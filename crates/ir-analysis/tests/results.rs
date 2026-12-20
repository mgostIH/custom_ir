use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{AccessKind, Field, Tag, analyze};
use ir_core::{ast::*, provenance::Address, text::parse};
use std::collections::BTreeMap;
const ROOT: Address = Address {
    context: ARM,
    pc: 0x1000,
};
#[test]
fn dead_end_and_clobbered_outputs_do_not_invent_live_ins() -> Result<(), String> {
    let body = [
        "write_reg[0, bv32] 11:bv32\n trap_exit[1]",
        "write_reg[0, bv32] 11:bv32\n barrier[0]\n ret",
        "write_reg[0, bv32] 11:bv32\n call 0:bv32, 8192:bv32, done",
    ];
    for arm in body {
        let f = parse(&format!(
            "fn @f(%pred: bv1) -> () {{\n bb0:\n br_if %pred, one, done\n one:\n {arm}\n done:\n ret\n}}"
        ))?;
        let empty = parse("fn @callee() -> () {\n bb0:\n ret\n}")?;
        let fs = BTreeMap::from([(ROOT, f), (Address { pc: 8192, ..ROOT }, empty)]);
        let a = analyze(&fs, &AAPCS)?;
        let sig = &a.signatures[&ROOT];
        assert!(sig.inputs.is_empty());
        assert_eq!(sig.outputs.contains_key(&RegId(0)), arm.contains("call"),
            "a known empty body does not kill its caller's definition");
    }
    Ok(())
}
#[test]
fn signed_and_unsigned_extensions_reach_abi_results() -> Result<(), String> {
    for (op, want, other) in [
        ("sext", Tag::Signed, Tag::Unsigned),
        ("zext", Tag::Unsigned, Tag::Signed),
    ] {
        let f = parse(&format!(
            "fn @f(%p: bv32) -> () {{\n bb0:\n %byte: bv8 = read_mem[bv8, le, align=1] %p\n %out: bv32 = {op}[bv32] %byte\n write_reg[0, bv32] %out\n ret\n}}"
        ))?;
        let r = analyze(&BTreeMap::from([(ROOT, f)]), &AAPCS)?;
        let out = r.signatures[&ROOT].outputs[&RegId(0)];
        assert!(r.types[out.0].tags.contains(&want));
        assert!(!r.types[out.0].tags.contains(&other));
    }
    Ok(())
}
#[test]
fn field_displacements_wrap_at_address_width() -> Result<(), String> {
    let f = parse(
        "fn @f(%p: bv32) -> bv8 {\n bb0:\n %a: bv32 = add %p, 2147483647:bv32\n %b: bv32 = add %a, 2147483647:bv32\n %v: bv8 = read_mem[bv8, le, align=1] %b\n ret %v\n}",
    )?;
    let r = analyze(&BTreeMap::from([(ROOT, f)]), &AAPCS)?;
    let p = r.signatures[&ROOT].params[0];
    assert!(r.types[p.0].field(&Field {
        access: AccessKind::Load,
        width: Width::B8,
        offset: -2,
        big_endian: false,
    }).is_some());
    Ok(())
}
