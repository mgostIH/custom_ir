use std::collections::BTreeMap;

use arch_gba::{AAPCS, ARM};
use ir_analysis::{AccessKind, Tag, analyze, stride::IndexKind};
use ir_core::{
    ast::{BlockId, Op, Operand, Width},
    provenance::{Address, Site},
    text::parse,
};

const ENTRY: Address = Address {
    context: ARM,
    pc: 4096,
};

#[test]
fn switch_guard_bounds_the_actual_table_load() -> Result<(), String> {
    let f = parse(
        "fn @table(%x: bv32) -> () {
        start:
            %ok: bv1 = ult %x, 8:bv32
            br_if %ok, lookup, fallback
        lookup:
            %scaled: bv32 = shl %x, 2:bv32
            %addr: bv32 = add 8192:bv32, %scaled
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %target
        fallback:
            ret
    }",
    )?;
    let x = f.params[0].id;
    let target = f.blocks[1].insts[2].results[0].id;
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let v = &a.ranges[&ENTRY];
    let bounds = |b| {
        v.operand(BlockId(b), &Operand::Value(x))
            .and_then(|v| v.unsigned())
    };
    assert_eq!(bounds(1), Some((0, 7)));
    assert_eq!(bounds(2), Some((8, u32::MAX.into())));
    let table = a.strided[&(ENTRY, Site::Inst(BlockId(1), 2))];
    assert_eq!(
        (table.constant_base, table.offset, table.stride),
        (Some(8192), 0, 4)
    );
    assert_eq!(
        (table.index_kind, table.index, table.count_bound),
        (IndexKind::Value, x, Some((0, 7)))
    );
    assert_eq!(table.field.width, Width::B32);
    assert_eq!(table.payload, a.values[&(ENTRY, target)]);
    assert!(a.types[table.base.0].tags.contains(&Tag::Pointer));
    Ok(())
}

#[test]
fn variable_table_limit_is_a_site_bound_not_an_array_length() -> Result<(), String> {
    let f = parse(
        "fn @lookup(%i: bv32, %n: bv32, %base: bv32) -> (bv32) {
            entry:
                %ok: bv1 = ult %i, %n
                br_if %ok, lookup, fallback
            lookup:
                %scaled: bv32 = shl %i, 2:bv32
                %addr: bv32 = add %base, %scaled
                %v: bv32 = read_mem[bv32, le, align=4] %addr
                ret %v
            fallback:
                ret 0:bv32
        }")?;
    let n = f.params[1].id;
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let layout = ir_analysis::layout::Layout::build(&a)?;
    let region = &layout.regions()[0];
    let guard = region.accesses[0].symbolic_bound.expect("guarded table index");
    assert_eq!(guard.rhs, n);
    assert_eq!(guard.relation, ir_analysis::value::Relation::Ult);
    assert!(layout.render_region(region).contains(&format!("index <u %{}", n.0)));
    Ok(())
}

#[test]
fn loop_elements_keep_scale_field_offset_and_induction_kind() -> Result<(), String> {
    let f = parse(
        "fn @arrays(%base: bv32) -> () {
        entry:
            jump header(0:bv32, %base)
        header(%i: bv32, %ptr: bv32):
            %more: bv1 = ult %i, 14:bv32
            br_if %more, body, exit
        body:
            %word: bv32 = shl %i, 2:bv32
            %a: bv32 = add %base, %word
            %x: bv32 = read_mem[bv32, le, align=4] %a
            %record: bv32 = mul %i, 12:bv32
            %at: bv32 = add %record, %base
            %field: bv32 = add %at, 4:bv32
            write_mem[bv16, le, align=2] %field, 3:bv16
            %y: bv32 = read_mem[bv32, le, align=4] %ptr
            %next_ptr: bv32 = add %ptr, 4:bv32
            %next_i: bv32 = add %i, 1:bv32
            jump header(%next_i, %next_ptr)
        exit:
            ret
    }",
    )?;
    let [iv, ptr] = f.blocks[1].params[..] else {
        panic!("two IVs")
    };
    let sites: Vec<_> = f.blocks[2]
        .insts
        .iter()
        .enumerate()
        .filter(|(_, i)| matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_)))
        .map(|(i, _)| Site::Inst(BlockId(2), i))
        .collect();
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    let base = a.signatures[&ENTRY].params[0];
    let accesses: Vec<_> = sites.iter().map(|&s| a.strided[&(ENTRY, s)]).collect();
    assert!(accesses.iter().all(|a| a.base == base));
    for (field, (stride, off, width, access)) in accesses.iter().zip([
        (4, 0, Width::B32, AccessKind::Load),
        (12, 4, Width::B16, AccessKind::Store),
        (4, 0, Width::B32, AccessKind::Load),
    ]) {
        assert_eq!(
            (
                field.stride,
                field.offset,
                field.field.width,
                field.field.access
            ),
            (stride, off, width, access)
        );
    }
    for field in &accesses[..2] {
        assert_eq!(
            (field.index_kind, field.index, field.count_bound),
            (IndexKind::Value, iv.id, Some((0, 13)))
        );
    }
    assert_eq!(
        (accesses[2].index_kind, accesses[2].index),
        (IndexKind::Iteration, ptr.id)
    );
    Ok(())
}

#[test]
fn unknown_pointer_step_is_not_a_proven_stride() -> Result<(), String> {
    let f = parse(
        "fn @walk(%base: bv32, %step: bv32, %again: bv1) -> () {
        entry:
            jump header(%base)
        header(%ptr: bv32):
            %x: bv8 = read_mem[bv8, le, align=1] %ptr
            %next: bv32 = add %ptr, %step
            br_if %again, header(%next), exit
        exit:
            ret
    }",
    )?;
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    assert!(a.strided.is_empty());
    Ok(())
}
