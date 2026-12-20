use std::collections::BTreeMap;

use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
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
    assert_eq!((table.constant_base, table.stride), (Some(12), 4));
    assert_eq!(
        table.field,
        Field {
            access: AccessKind::Store,
            offset: 0,
            width: Width::B32,
            big_endian: false,
        }
    );
    assert!(a.types[table.base.0].tags.contains(&Tag::Pointer));
    let address_ty = &a.types[a.values[&(entry, addr)].0];
    assert!(address_ty.field(&Field {
        offset: 0,
        ..table.field
    }).is_some());
    let through_alias = Field {
        access: AccessKind::Load,
        offset: 4,
        width: Width::B16,
        big_endian: false,
    };
    assert!(address_ty[&through_alias].contains(&a.values[&(entry, shared)]));
    let ty = &a.types[a.values[&(entry, scaled)].0];
    assert_eq!(
        pointer_origins(ty).collect::<Vec<_>>(),
        [Site::Inst(BlockId(0), 4)]
    );
    assert_eq!(
        ty.fields().map(|(&field, _)| field).collect::<Vec<_>>(),
        [Field {
            access: AccessKind::Load,
            offset: 0,
            width: Width::B8,
            big_endian: false,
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
    // The table field reaches the sign-extended word through an ABI-word step:
    // a logical object offset, which only the exploratory view projects.
    use ir_analysis::solve::{FieldView, solve_view};
    let word = a.values[&(entry, word_address)].0;
    assert!(word_ty.field(&table.field).is_none());
    assert!(solve_view(&a.constraints, FieldView::Observed)?[word].field(&table.field).is_none());
    let related = solve_view(&a.constraints, FieldView::RelatedCandidate)?;
    assert!(related[word][&table.field].contains(&table.payload));
    let ty = &a.types[a.values[&(entry, scaled)].0];
    assert_eq!(
        pointer_origins(ty).collect::<Vec<_>>(),
        [Site::Inst(BlockId(1), 7)]
    );
    let field = Field {
        access: AccessKind::Load,
        offset: -4,
        width: Width::B8,
        big_endian: false,
    };
    // `sext` of the scaled word is an ABI-word step too: the negative member is a
    // logical offset (exploratory only), and the table field never reaches it.
    let scaled = a.values[&(entry, scaled)].0;
    assert!(ty.fields().next().is_none());
    assert!(solve_view(&a.constraints, FieldView::Observed)?[scaled].fields().next().is_none());
    assert_eq!(related[scaled].fields().map(|(&f, _)| f).collect::<Vec<_>>(), [field]);
    assert!(related[scaled][&field].contains(&a.values[&(entry, other)]));
    Ok(())
}

#[test]
fn zero_table_anchor_folds_only_the_inner_word_offset() -> Result<(), String> {
    let entry = Address { context: MIPS, pc: 4096 };
    for (identity, base_sum) in [
        ("%identity: bv32 = add %scaled, 0:bv32", "add 0x7ffffffc:bv32, %identity"),
        ("%identity: bv32 = add 0:bv32, %scaled", "sub %identity, 0x80000004:bv32"),
        ("%zero: bv32 = and %index, 0:bv32
          %identity: bv32 = add %zero, %scaled", "add %identity, 0x7ffffffc:bv32"),
    ] {
        let f = parse(&format!(
            "fn @word_table(%index: bv32) -> () {{
            entry:
                %ok: bv1 = ult %index, 3:bv32
                br_if %ok, lookup, fallback
            lookup:
                %scaled: bv32 = shl %index, 2:bv32
                {identity}
                %word: bv32 = {base_sum}
                %wide: bv64 = sext[bv64] %word
                %addr: bv64 = add %wide, 4:bv64
                %value: bv32 = read_mem[bv32, be, align=4] %addr
                ret
            fallback:
                ret
            }}"
        ))?;
        let index = f.params[0].id;
        let scaled = f.blocks[1].insts[0].results[0].id;
        let site = (entry, Site::Inst(BlockId(1), f.blocks[1].insts.len() - 1));
        let functions = BTreeMap::from([(entry, f)]);
        let a = analyze(&functions, &O32)?;
        let access = a.strided[&site];
        assert_eq!((access.constant_base, access.offset), (Some(0x7fff_fffc), 0));
        assert_eq!((access.index, access.count_bound), (index, Some((0, 2))));
        assert_eq!(access.field.offset, 4);
        assert_eq!(
            access.arithmetic,
            AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 4 }
        );
        assert!(a.types[a.values[&(entry, scaled)].0].fields().next().is_none());
        let effects = ir_analysis::effects::summarize(&functions, &a, &O32)?;
        let globals = ir_analysis::globals::aggregate(&a, &functions, &effects);
        let key = ir_analysis::globals::StrideKey { base: 0x8000_0000, stride: 4 };
        let fields = &globals.clusters[0].strided[&key];
        assert_eq!(fields[&(0, Width::B32)].reads[&site].byte_envelope, None);
    }
    Ok(())
}

#[test]
fn constant_base_pointer_recurrence_keeps_its_local_field() -> Result<(), String> {
    let entry = Address {
        context: ARM,
        pc: 4096,
    };
    for (initial, delta, base) in [(4096, 0, 4096), (0, 4, 4)] {
        let f = parse(&format!(
            "fn @walk(%again: bv1) -> () {{
            entry:
                jump loop({initial}:bv32)
            loop(%pointer: bv32):
                %addr: bv32 = add %pointer, {delta}:bv32
                %value: bv32 = read_mem[bv32, le, align=4] %addr
                %next: bv32 = add %pointer, 8:bv32
                br_if %again, loop(%next), exit
            exit:
                ret
            }}"
        ))?;
        let pointer = f.blocks[1].params[0].id;
        let value = f.blocks[1].insts[1].results[0].id;
        let a = analyze(&BTreeMap::from([(entry, f)]), &AAPCS)?;
        let walk = a.strided[&(entry, Site::Inst(BlockId(1), 1))];
        assert_eq!(
            (walk.constant_base, walk.offset, walk.index_kind, walk.index, walk.stride),
            (Some(base), 0, IndexKind::Iteration, pointer, 8)
        );
        let pointer_ty = &a.types[a.values[&(entry, pointer)].0];
        let field = Field { offset: delta, ..walk.field };
        assert!(pointer_ty[&field].contains(&a.values[&(entry, value)]));
        let iv = &a.inductions[&entry][0];
        assert!(matches!(&iv.initial, ir_core::ast::Operand::Imm(bits) if bits.low_u64() == initial));
        assert_eq!((iv.variable, iv.offset, iv.step), (pointer, 0, 8));
    }
    Ok(())
}
