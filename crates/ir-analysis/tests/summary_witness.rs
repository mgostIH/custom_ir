use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{
    AccessKind, Analysis, Claim, Direction, Field, Inferred, Node, Origin, Strength, Tag, analyze,
    analyze_with_provenance,
};
use ir_core::{
    ast::{BlockId, RegId, ValueId, Width},
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use std::collections::BTreeMap;

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn site(block: u32, inst: usize) -> Site {
    Site::Inst(BlockId(block), inst)
}

fn origin(pc: u64, block: u32, inst: usize) -> Origin {
    Origin {
        image: None,
        function: at(pc),
        site: site(block, inst),
        address: None,
    }
}

fn input(r: &Analysis, pc: u64, register: u16) -> &Inferred {
    &r.types[r.signatures[&at(pc)].inputs[&RegId(register)].0]
}

fn field_origins(ty: &Inferred, field: Field, target: Node) -> Vec<Origin> {
    ty.field_origins(field, target).expect("witnessed field").iter().copied().collect()
}

#[test]
fn repeated_calls_preserve_field_sites_without_sharing_caller_stores() -> Result<(), String> {
    let caller = parse(
        "fn @repeat() -> () {
         entry:
             %left: bv32 = read_reg[0, bv32]
             %right: bv32 = read_reg[1, bv32]
             %payload: bv32 = read_reg[2, bv32]
             %left_field: bv32 = add %left, 4:bv32
             write_mem[bv32, le, align=4] %left_field, %payload
             call 0:bv32, 8192:bv32, again
         again:
             %right_field: bv32 = add %right, 4:bv32
             write_mem[bv32, le, align=4] %right_field, %payload
             write_reg[0, bv32] %right
             call 0:bv32, 8192:bv32, done
         done:
             ret
         }",
    )?;
    let callee = parse(
        "fn @read_field() -> () {
         entry:
             %base: bv32 = read_reg[0, bv32]
             %field: bv32 = add %base, 4:bv32
             %load: bv32 = read_mem[bv32, le, align=4] %field
             ret
         }",
    )?;
    let source = at(8196);
    let provenance: Provenance = BTreeMap::from([(
        site(0, 2),
        vec![SourceInst {
            address: source,
            bytes: Box::new([0; 4]),
        }]
        .into(),
    )]);
    let r = analyze_with_provenance(
        &BTreeMap::from([(at(4096), caller), (at(8192), callee)]),
        &AAPCS,
        &BTreeMap::from([(at(8192), provenance)]),
    )?;
    let store = Field {
        access: AccessKind::Store,
        offset: 4,
        width: Width::B32,
        big_endian: false,
    };
    let load = Field {
        access: AccessKind::Load,
        ..store
    };
    let original = input(&r, 8192, 0);
    assert!(original.field(&store).is_none());
    let original_load = *original[&load].first().expect("callee load target");
    let expected_load = Origin {
        address: Some(source),
        ..origin(8192, 0, 2)
    };
    assert_eq!(
        field_origins(original, load, original_load),
        [expected_load]
    );

    let shared_payload = r.values[&(at(4096), ValueId(2))];
    let mut loads = Vec::new();
    for (register, store_site) in [(0, origin(4096, 0, 4)), (1, origin(4096, 1, 1))] {
        let ty = input(&r, 4096, register);
        assert_eq!(
            ty[&store].iter().copied().collect::<Vec<_>>(),
            [shared_payload]
        );
        assert_eq!(field_origins(ty, store, shared_payload), [store_site]);
        assert_eq!(ty[&load].len(), 1);
        let loaded = *ty[&load].first().expect("instantiated load target");
        assert_ne!(loaded, original_load);
        assert_eq!(r.widths.get(&loaded), Some(&Width::B32));
        assert_eq!(field_origins(ty, load, loaded), [expected_load]);
        loads.push(loaded);
    }
    assert_ne!(loads[0], loads[1]);
    Ok(())
}

#[test]
fn matching_extension_demands_cross_fresh_summaries_only() -> Result<(), String> {
    let leaf = parse(
        "fn @widen_field() -> () {
         entry:
             %base: bv32 = read_reg[0, bv32]
             %byte: bv8 = read_mem[bv8, le, align=1] %base
             %wide: bv32 = sext[bv32] %byte
             write_reg[0, bv32] %wide
             ret
         }",
    )?;
    let wrapper = parse(
        "fn @wrapper() -> () {
         entry:
             call 0:bv32, 8192:bv32, done
         done:
             ret
         }",
    )?;
    let consumer = |op| {
        parse(&format!(
            "fn @consumer() -> () {{
             entry:
                 call 0:bv32, 12288:bv32, done
             done:
                 %wide: bv32 = read_reg[0, bv32]
                 %use: bv32 = {op} %wide, 3:bv32
                 ret
             }}"
        ))
    };
    let r = analyze(
        &BTreeMap::from([
            (at(4096), consumer("sdiv")?),
            (at(8192), leaf),
            (at(12288), wrapper),
            (at(16384), consumer("udiv")?),
        ]),
        &AAPCS,
    )?;
    let field = Field {
        access: AccessKind::Load,
        offset: 0,
        width: Width::B8,
        big_endian: false,
    };
    let weak = Claim {
        direction: Direction::Requires,
        strength: Strength::Weak,
        tag: Tag::Signed,
    };
    let signed = Claim {
        strength: Strength::Strong,
        ..weak
    };
    let unsigned = Claim {
        tag: Tag::Unsigned,
        ..signed
    };
    for pc in [4096, 8192, 12288, 16384] {
        let base = input(&r, pc, 0);
        assert_eq!(base[&field].len(), 1);
        let byte = *base[&field].first().expect("projected byte target");
        assert_eq!(field_origins(base, field, byte), [origin(8192, 0, 1)]);
        let evidence = &r.types[byte.0].evidence;
        assert_eq!(
            evidence[&weak].iter().copied().collect::<Vec<_>>(),
            [origin(8192, 0, 2)]
        );
        assert!(!evidence.contains_key(&unsigned));
        if pc == 4096 {
            assert_eq!(
                evidence[&signed].iter().copied().collect::<Vec<_>>(),
                [origin(4096, 1, 1)]
            );
        } else {
            assert!(!evidence.contains_key(&signed));
        }
    }
    Ok(())
}
