use std::collections::BTreeMap;

use arch_gba::{AAPCS, ARM};
use arch_mips::{MIPS, O32};
use ir_analysis::{
    AccessKind, Field, Tag, analyze,
    model::Inferred,
    stride::{AddressArithmetic, IndexKind},
};
use ir_core::{
    ast::{BlockId, Width},
    provenance::{Address, Site},
    text::parse,
};

fn pointer_origins(ty: &Inferred) -> impl Iterator<Item = Site> {
    ty.evidence
        .iter()
        .filter(|(claim, _)| claim.tag == Tag::Pointer)
        .flat_map(|(_, origins)| origins.iter().map(|origin| origin.site))
}

#[test]
fn native_table_store_does_not_project_onto_the_scaled_index() -> Result<(), String> {
    let entry = Address {
        context: ARM,
        pc: 4096,
    };
    let f = parse(
        "fn @table(%index: bv32, %which: bv1) -> () {
        entry:
            %scaled: bv32 = shl %index, 2:bv32
            %identity: bv32 = add %scaled, 0:bv32
            %addr: bv32 = add %identity, 12:bv32
            write_mem[bv32, le, align=4] %addr, 42:bv32
            %other: bv8 = read_mem[bv8, le, align=1] %scaled
            %alias: bv32 = select %which, %addr, %addr
            %member: bv32 = add %alias, 4:bv32
            %shared: bv16 = read_mem[bv16, le, align=2] %member
            ret
        }",
    )?;
    let scaled = f.blocks[0].insts[0].results[0].id;
    let addr = f.blocks[0].insts[2].results[0].id;
    let shared = f.blocks[0].insts[7].results[0].id;
    let a = analyze(&BTreeMap::from([(entry, f)]), &AAPCS)?;
    let table = a.strided[&(entry, Site::Inst(BlockId(0), 3))];
    assert_eq!((table.constant_base, table.stride), (Some(0), 4));
    assert_eq!(
        table.field,
        Field {
            access: AccessKind::Store,
            offset: 12,
            width: Width::B32,
        }
    );
    assert!(a.types[table.base.0].tags.contains(&Tag::Pointer));
    let address_ty = &a.types[a.values[&(entry, addr)].0];
    assert!(address_ty.fields.contains_key(&Field {
        offset: 0,
        ..table.field
    }));
    let through_alias = Field {
        access: AccessKind::Load,
        offset: 4,
        width: Width::B16,
    };
    assert!(address_ty.fields[&through_alias].contains(&a.values[&(entry, shared)]));
    let ty = &a.types[a.values[&(entry, scaled)].0];
    assert_eq!(
        pointer_origins(ty).collect::<Vec<_>>(),
        [Site::Inst(BlockId(0), 4)]
    );
    assert_eq!(
        ty.fields.keys().copied().collect::<Vec<_>>(),
        [Field {
            access: AccessKind::Load,
            offset: 0,
            width: Width::B8,
        }]
    );
    Ok(())
}

#[test]
fn o32_table_load_preserves_an_unrelated_negative_field_of_the_scaled_index() -> Result<(), String> {
    let entry = Address {
        context: MIPS,
        pc: 4096,
    };
    let f = parse(
        "fn @word_table(%index: bv32) -> () {
        entry:
            %ok: bv1 = ult %index, 3:bv32
            br_if %ok, lookup, fallback
        lookup:
            %scaled: bv32 = shl %index, 2:bv32
            %sum: bv32 = add 0x80001234:bv32, %scaled
            %word_address: bv64 = sext[bv64] %sum
            %address: bv64 = add %word_address, 4:bv64
            %table: bv32 = read_mem[bv32, be, align=4] %address
            %as_pointer: bv64 = sext[bv64] %scaled
            %member: bv64 = sub %as_pointer, 4:bv64
            %other: bv8 = read_mem[bv8, be, align=1] %member
            ret
        fallback:
            ret
        }",
    )?;
    let scaled = f.blocks[1].insts[0].results[0].id;
    let word_address = f.blocks[1].insts[1].results[0].id;
    let other = f.blocks[1].insts[7].results[0].id;
    let a = analyze(&BTreeMap::from([(entry, f)]), &O32)?;
    let table = a.strided[&(entry, Site::Inst(BlockId(1), 4))];
    assert_eq!(
        (table.constant_base, table.stride, table.field.offset),
        (Some(0xffff_ffff_8000_1234), 4, 4)
    );
    assert_eq!(
        table.arithmetic,
        AddressArithmetic::SignExtended {
            word: Width::B32,
            outer_offset: 4,
        }
    );
    let word_ty = &a.types[a.values[&(entry, word_address)].0];
    assert!(word_ty.tags.contains(&Tag::Pointer));
    assert!(word_ty.fields[&table.field].contains(&table.payload));
    let ty = &a.types[a.values[&(entry, scaled)].0];
    assert_eq!(
        pointer_origins(ty).collect::<Vec<_>>(),
        [Site::Inst(BlockId(1), 7)]
    );
    let fields = &ty.fields;
    let field = Field {
        access: AccessKind::Load,
        offset: -4,
        width: Width::B8,
    };
    assert_eq!(fields.keys().copied().collect::<Vec<_>>(), [field]);
    assert!(fields[&field].contains(&a.values[&(entry, other)]));
    Ok(())
}

#[test]
fn constant_base_pointer_recurrence_keeps_its_local_field() -> Result<(), String> {
    let entry = Address {
        context: ARM,
        pc: 4096,
    };
    let f = parse(
        "fn @walk(%again: bv1) -> () {
        entry:
            jump loop(4096:bv32)
        loop(%pointer: bv32):
            %value: bv32 = read_mem[bv32, le, align=4] %pointer
            %next: bv32 = add %pointer, 8:bv32
            br_if %again, loop(%next), exit
        exit:
            ret
        }",
    )?;
    let pointer = f.blocks[1].params[0].id;
    let value = f.blocks[1].insts[0].results[0].id;
    let a = analyze(&BTreeMap::from([(entry, f)]), &AAPCS)?;
    let walk = a.strided[&(entry, Site::Inst(BlockId(1), 0))];
    assert_eq!(
        (walk.constant_base, walk.index_kind, walk.index),
        (Some(4096), IndexKind::Iteration, pointer)
    );
    let fields = &a.types[a.values[&(entry, pointer)].0].fields;
    assert!(fields[&walk.field].contains(&a.values[&(entry, value)]));
    Ok(())
}
