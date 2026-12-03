use std::collections::BTreeMap;

use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    AccessKind, Tag, analyze,
    stride::{IndexKind, SymbolicBound},
    value::Relation,
};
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
fn loop_elements_keep_scale_field_offset_and_share_the_ordinal() -> Result<(), String> {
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
    let [iv, _] = f.blocks[1].params[..] else {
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
    for field in accesses {
        assert_eq!(
            (field.index_kind, field.index, field.count_bound),
            (IndexKind::Value, iv.id, Some((0, 13)))
        );
    }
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

#[test]
fn guarded_pointer_or_record_has_the_actual_ssa_bound() -> Result<(), String> {
    // Give i+1 the first SSA ID so choosing the first strict comparison is wrong.
    for (projection, index_max) in [
        ("%next_i: bv32 = and %0, 65535:bv32", 16382),
        ("%left: bv32 = shl %0, 16:bv32
          %next_i: bv32 = lshr %left, 16:bv32", 16382),
        ("%low: bv16 = trunc[bv16] %0
          %next_i: bv32 = zext[bv32] %low", 16382),
        ("%next_i: bv32 = and %0, 255:bv32", 255),
    ] {
        let f = parse(&format!(
            "fn @guarded_walk(%base: bv32, %raw: bv32) -> () {{
            entry:
                %count: bv32 = and %raw, 16383:bv32
                %empty: bv1 = ule %count, 0:bv32
                br_if %empty, exit, loop(%base, 0:bv32, %count)
            loop(%ptr: bv32, %i: bv32, %limit: bv32):
                %0: bv32 = add %i, 1:bv32
                %word: bv32 = read_mem[bv32, le, align=4] %ptr
                %twice: bv32 = shl %i, 1:bv32
                %thrice: bv32 = add %twice, %i
                %scale: bv32 = shl %thrice, 2:bv32
                %addr: bv32 = add %base, %scale
                %record: bv16 = read_mem[bv16, le, align=2] %addr
                %next_ptr: bv32 = add %ptr, 4:bv32
                {projection}
                %more: bv1 = ult %next_i, %limit
                br_if %more, loop(%next_ptr, %next_i, %limit), exit
            exit:
                ret
        }}"
        ))?;
        let [pointer, index, limit] = f.blocks[1].params[..] else {
            panic!("pointer, ordinal and limit");
        };
        let added = f.blocks[1].insts[0].results[0].id;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
        assert_eq!(
            a.ranges[&ENTRY].upper_bounds(BlockId(1), index.id).next(),
            Some((Relation::Ult, added))
        );
        let layout = ir_analysis::layout::Layout::build(&a)?;
        let regions = layout.regions();
        assert_eq!(regions.len(), 2);
        for (region, step) in regions.iter().zip([4, 12]) {
            assert_eq!(region.key.stride, step);
            let [access] = region.accesses.as_slice() else {
                panic!("one access per stride");
            };
            if step == 4 && index_max == 255 {
                assert_eq!(
                    (region.key.index_kind, region.key.index),
                    (IndexKind::Iteration, pointer.id)
                );
                assert_eq!((access.index_bound, access.symbolic_bound), (None, None));
                continue;
            }
            assert_eq!(
                (region.key.index_kind, region.key.index),
                (IndexKind::Value, index.id)
            );
            assert_eq!(access.index_bound, Some((0, index_max)));
            assert_eq!(
                access.symbolic_bound,
                Some(SymbolicBound { relation: Relation::Ult, rhs: limit.id })
            );
        }
    }
    Ok(())
}

#[test]
fn modular_counter_is_not_the_pointer_ordinal() -> Result<(), String> {
    for update in [
        "%next_i: bv32 = add %i, 1:bv32",
        "%added: bv32 = add %i, 1:bv32
         %next_i: bv32 = and %added, 255:bv32",
    ] {
        let f = parse(&format!(
            "fn @wrap(%base: bv32, %limit: bv32, %again: bv1) -> () {{
            entry:
                jump loop(%base, 0:bv32)
            loop(%ptr: bv32, %i: bv32):
                %inside: bv1 = ult %i, %limit
                br_if %inside, body, tick
            body:
                %pointer_order: bv1 = ult %ptr, %limit
                br_if %pointer_order, read, tick
            read:
                %word: bv32 = read_mem[bv32, le, align=4] %ptr
                jump tick
            tick:
                %next_ptr: bv32 = add %ptr, 4:bv32
                {update}
                br_if %again, loop(%next_ptr, %next_i), exit
            exit:
                ret
        }}"
        ))?;
        let [ptr, index] = f.blocks[1].params[..] else {
            panic!("pointer and counter");
        };
        let limit = f.params[1].id;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
        let read = BlockId(3);
        assert!(a.ranges[&ENTRY].relation(read, index.id, limit, Relation::Ult));
        assert!(a.ranges[&ENTRY].relation(read, ptr.id, limit, Relation::Ult));
        let access = a.strided[&(ENTRY, Site::Inst(read, 0))];
        assert_eq!((access.index_kind, access.index), (IndexKind::Iteration, ptr.id));
        assert_eq!((access.count_bound, access.symbolic_bound), (None, None));
    }
    Ok(())
}

#[test]
fn pointer_and_counter_must_advance_together_on_every_backedge() -> Result<(), String> {
    let f = parse(
        "fn @mismatch(%base: bv32, %raw: bv32, %choice: bv1) -> () {
        entry:
            %limit: bv32 = and %raw, 255:bv32
            jump loop(%base, 0:bv32)
        loop(%ptr: bv32, %i: bv32):
            %inside: bv1 = ult %i, %limit
            br_if %inside, body, exit
        body:
            %word: bv32 = read_mem[bv32, le, align=4] %ptr
            %next_ptr: bv32 = add %ptr, 4:bv32
            %one: bv32 = add %i, 1:bv32
            %two: bv32 = add %i, 2:bv32
            br_if %choice, loop(%next_ptr, %one), loop(%next_ptr, %two)
        exit:
            ret
    }",
    )?;
    let [ptr, index] = f.blocks[1].params[..] else {
        panic!("pointer and counter");
    };
    let limit = f.blocks[0].insts[0].results[0].id;
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &AAPCS)?;
    assert!(a.ranges[&ENTRY].relation(BlockId(2), index.id, limit, Relation::Ult));
    let access = a.strided[&(ENTRY, Site::Inst(BlockId(2), 0))];
    assert_eq!((access.index_kind, access.index), (IndexKind::Iteration, ptr.id));
    assert_eq!((access.count_bound, access.symbolic_bound), (None, None));
    Ok(())
}
