use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use ir_analysis::{AccessKind, Field, Tag, analyze};
use ir_core::{
    ast::{BlockId, Endian, ValueId, Width},
    provenance::{Address, Site},
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn gba_word_rotate_reuses_only_the_matching_unextended_bus_load() -> Result<(), String> {
    let address = Address {
        context: ARM,
        pc: 0x1000,
    };
    for (width, extend, base, mask, shift, rotate, expect) in [
        (32, "", "%0", 3, 3, "ror", true),
        (32, "", "%1", 3, 3, "ror", false),
        (32, "", "%0", 7, 3, "ror", false),
        (32, "", "%0", 3, 2, "ror", false),
        (32, "", "%0", 3, 3, "rol", false),
        (16, "%5: bv32 = zext[bv32] %2", "%0", 3, 3, "ror", false),
    ] {
        let source = if extend.is_empty() { "%2" } else { "%5" };
        let f = parse(&format!(
            "fn @rotate(%0: bv32, %1: bv32) -> bv8 {{
                entry:
                    %2: bv{width} = read_mem[bv{width}, le, align=1] %0
                    {extend}
                    %3: bv32 = and {mask}:bv32, {base}
                    %4: bv32 = shl %3, {shift}:bv32
                    %6: bv32 = {rotate} {source}, %4
                    %7: bv8 = read_mem[bv8, le, align=1] %6
                    ret %7
            }}"
        ))?;
        let a = analyze(&BTreeMap::from([(address, f)]), &AAPCS)?;
        let raw = &a.types[a.values[&(address, ValueId(2))].0];
        let byte = Field {
            access: AccessKind::Load,
            offset: 0,
            width: Width::B8,
            big_endian: false,
        };
        assert_eq!(raw.tags.contains(&Tag::Pointer), expect, "{raw:?}");
        assert_eq!(raw.field(&byte).is_some(), expect, "{raw:?}");
    }
    Ok(())
}

#[test]
fn dynamic_data_rotations_do_not_carry_pointer_evidence() -> Result<(), String> {
    let address = Address {
        context: LONG,
        pc: 0x1000,
    };
    for rotate in ["rol", "ror"] {
        let f = parse(&format!(
            "fn @hash(%data: bv64, %amount: bv64) -> bv8 {{
                entry:
                    %mixed: bv64 = {rotate} %data, %amount
                    %result: bv8 = read_mem[bv8, le, align=1] %mixed
                    ret %result
            }}"
        ))?;
        let a = analyze(&BTreeMap::from([(address, f)]), &SYSV)?;
        let [data, amount] = a.signatures[&address].params.as_slice() else {
            panic!("expected data and amount parameters");
        };
        assert!(a.types[data.0].fields().next().is_none());
        assert!(!a.types[data.0].tags.contains(&Tag::Pointer));
        assert!(a.types[amount.0].tags.contains(&Tag::Integer));
    }
    Ok(())
}

#[test]
fn alignment_is_a_local_shape_candidate_without_alias_variance() -> Result<(), String> {
    let address = Address {
        context: ARM,
        pc: 0x1000,
    };
    let f = parse(
        "fn @align(%base: bv32, %value: bv8) -> bv8 {
            entry:
                %offset: bv32 = add %base, 4:bv32
                write_mem[bv8, le, align=1] %offset, %value
                %aligned: bv32 = and %offset, 4294967292:bv32
                %loaded: bv8 = read_mem[bv8, le, align=1] %aligned
                %wide: bv32 = sext[bv32] %loaded
                ret %loaded
        }",
    )?;
    let a = analyze(&BTreeMap::from([(address, f)]), &AAPCS)?;
    let [base, value] = a.signatures[&address].params.as_slice() else {
        panic!("expected base and value parameters");
    };
    let field = Field {
        access: AccessKind::Load,
        offset: 4,
        width: Width::B8,
        big_endian: false,
    };
    use ir_analysis::solve::{FieldView, solve_view};
    assert!(a.types[base.0].field(&field).is_none());
    assert!(solve_view(&a.constraints, FieldView::Observed)?[base.0].field(&field).is_none());
    assert!(solve_view(&a.constraints, FieldView::RelatedCandidate)?[base.0].field(&field).is_some());
    assert!(!a.types[value.0].tags.contains(&Tag::Signed));
    Ok(())
}

#[test]
fn constant_access_evidence_is_site_local_even_at_the_same_address() -> Result<(), String> {
    let first = Address {
        context: ARM,
        pc: 0x0800_0000,
    };
    let second = Address {
        pc: first.pc + 4,
        ..first
    };
    let f = parse(
        "fn @same_addr(%value: bv32) -> bv1 {
            entry:
                %address: bv32 = const 33558528
                %loaded: bv16 = read_mem[bv16, le, align=2] %address
                write_mem[bv32, le, align=4] 33558528:bv32, %value
                %negative: bv1 = slt %loaded, 0:bv16
                ret %negative
        }",
    )?;
    let loaded = f.blocks[0].insts[1].results[0].id;
    let a = analyze(&BTreeMap::from([(first, f.clone()), (second, f)]), &AAPCS)?;
    assert_eq!(a.constant_accesses.len(), 4);
    let mut address_nodes = BTreeSet::new();
    for function in [first, second] {
        let load = &a.constant_accesses[&(function, Site::Inst(BlockId(0), 1))];
        let store = &a.constant_accesses[&(function, Site::Inst(BlockId(0), 2))];
        assert_eq!((load.address, store.address), (0x0200_1000, 0x0200_1000));
        assert_eq!(
            load.field,
            Field {
                offset: 0,
                width: Width::B16,
                access: AccessKind::Load,
                big_endian: false,
            }
        );
        assert_eq!(
            store.field,
            Field {
                offset: 0,
                width: Width::B32,
                access: AccessKind::Store,
                big_endian: false,
            }
        );
        assert_eq!(load.payload, a.values[&(function, loaded)]);
        assert_eq!(store.payload, a.signatures[&function].params[0]);
        for access in [load, store] {
            assert!(address_nodes.insert(access.address_node));
            assert_eq!(
                a.types[access.address_node.0].fields().map(|(&f, t)| (f, t.clone())).collect::<BTreeMap<_, _>>(),
                BTreeMap::from([(access.field, BTreeSet::from([access.payload]))]),
            );
        }
        assert!(a.types[load.payload.0].tags.contains(&Tag::Signed));
        assert!(!a.types[store.payload.0].tags.contains(&Tag::Signed));
    }
    Ok(())
}

#[test]
fn mixed_byte_order_fields_on_one_pointer_do_not_become_scalar_flow() -> Result<(), String> {
    let address = Address {
        context: ARM,
        pc: 0x1000,
    };
    for (store, load, flows) in [("be", "le", false), ("le", "be", false), ("be", "be", true), ("le", "le", true)] {
        // The loaded word is used as an address: only a same-order store-to-load
        // flow carries that pointer requirement back to the stored value %1.
        let f = parse(&format!(
            "fn @mixed(%0: bv32, %1: bv32) -> bv8 {{
                entry:
                    %2: bv32 = add %0, 4:bv32
                    write_mem[bv32, {store}, align=4] %2, %1
                    %3: bv32 = read_mem[bv32, {load}, align=4] %2
                    %4: bv8 = read_mem[bv8, le, align=1] %3
                    ret %4
            }}"
        ))?;
        let a = analyze(&BTreeMap::from([(address, f)]), &AAPCS)?;
        let stored = &a.types[a.values[&(address, ValueId(1))].0];
        assert_eq!(stored.tags.contains(&Tag::Pointer), flows, "{store} store, {load} load: {stored:?}");
        let base = &a.types[a.values[&(address, ValueId(0))].0];
        let field = |access, big_endian| Field { offset: 4, width: Width::B32, access, big_endian };
        assert!(base.field(&field(AccessKind::Store, store == "be")).is_some(), "{base:?}");
        assert!(base.field(&field(AccessKind::Load, load == "be")).is_some(), "{base:?}");
    }
    // One byte has no byte order: both spellings are the same field.
    for access in [AccessKind::Load, AccessKind::Store] {
        assert_eq!(Field::observed(Width::B8, Endian::Big, access), Field::observed(Width::B8, Endian::Little, access));
        assert_ne!(Field::observed(Width::B16, Endian::Big, access), Field::observed(Width::B16, Endian::Little, access));
    }
    Ok(())
}
