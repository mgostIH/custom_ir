use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use ir_analysis::{
    AccessKind, Claim, Direction, Field, Inferred, Origin, Strength, Tag, Witnesses, analyze,
    analyze_with_provenance,
};
use ir_core::{
    ast::*,
    provenance::{Address, Site},
    text::parse,
};
use std::collections::BTreeMap;

const FN: Address = Address {
    context: THUMB,
    pc: 0x8001000,
};
fn claim(direction: Direction, strength: Strength, tag: Tag) -> Claim {
    Claim {
        direction,
        strength,
        tag,
    }
}
fn check_sites(ty: &Inferred, c: Claim, expected: &[Origin]) {
    assert_eq!(
        ty.evidence[&c].iter().copied().collect::<Vec<_>>(),
        expected
    );
}

#[test]
fn actual_thumb_ldrh_is_not_a_strong_unsigned_consumer() -> Result<(), String> {
    let unit = Gba.lift(Window {
        address: FN,
        bytes: &[0x08, 0x88],
    })?; // ldrh r0,[r1]
    let mut f = unit.function;
    let p = BTreeMap::from([(FN, unit.provenance)]);
    let mut load = None;
    let mut extension = None;
    for (b, body) in f.blocks.iter().enumerate() {
        for (i, inst) in body.insts.iter().enumerate() {
            if matches!(inst.op,Op::ReadMem(a) if a.width == Width::B16) {
                load = Some((
                    Site::Inst(BlockId(b as u32), i),
                    inst.results[0].id,
                    inst.args[0].clone(),
                ));
            } else if inst.op == Op::ZExt(Width::B32) {
                extension = Some((b, i, inst.results[0].id));
            }
        }
    }
    let (load_site, load_id, Operand::Value(base_id)) = load.expect("ldrh has a halfword load")
    else {
        panic!("register-derived address")
    };
    let (block, ext_index, wide_id) = extension.expect("ldrh zero extends its bus result");
    let weak = claim(Direction::Requires, Strength::Weak, Tag::Unsigned);
    let strong = claim(Direction::Requires, Strength::Strong, Tag::Unsigned);
    for consumes in [false, true] {
        let cmp_site = Site::Inst(BlockId(block as u32), f.blocks[block].insts.len());
        if consumes {
            f.blocks[block].insts.push(Inst {
                op: Op::Binary(Binary::ULt),
                args: vec![
                    Operand::Value(wide_id),
                    Operand::Imm(Bits::from_u64(Width::B32, 15)),
                ],
                results: vec![Binding {
                    id: ValueId(u32::MAX),
                    width: Width::B1,
                }],
            });
        }
        let a = analyze_with_provenance(&BTreeMap::from([(FN, f.clone())]), &AAPCS, &p)?;
        let payload = a.values[&(FN, load_id)];
        let ty = &a.types[payload.0];
        check_sites(
            ty,
            weak,
            &[Origin {
                image: None,
                function: FN,
                site: Site::Inst(BlockId(block as u32), ext_index),
                address: Some(FN),
            }],
        );
        if consumes {
            check_sites(
                ty,
                strong,
                &[Origin {
                    image: None,
                    function: FN,
                    site: cmp_site,
                    address: None,
                }],
            );
        } else {
            assert!(!ty.evidence.contains_key(&strong));
        }
        let field = Field {
            offset: 0,
            width: Width::B16,
            access: AccessKind::Load,
            big_endian: false,
        };
        let base = &a.types[a.values[&(FN, base_id)].0];
        let load_origin = Origin {
            image: None,
            function: FN,
            site: load_site,
            address: Some(FN),
        };
        check_sites(
            base,
            claim(Direction::Requires, Strength::Strong, Tag::Pointer),
            &[load_origin],
        );
        assert_eq!(
            base.field_origins(field, payload).expect("witnessed field")
                .iter()
                .copied()
                .collect::<Vec<_>>(),
            [load_origin]
        );
    }
    Ok(())
}

#[test]
fn repeated_demands_keep_bounded_deterministic_witnesses() -> Result<(), String> {
    let mut text = String::from("fn @many(%x: bv32) -> bv1 { entry:\n");
    for i in 0..10 {
        use std::fmt::Write;
        writeln!(&mut text, "%c{i}: bv1 = slt %x, {i}:bv32").expect("string write");
    }
    text.push_str("ret %c9 }");
    let f = parse(&text)?;
    let a = analyze(&BTreeMap::from([(FN, f)]), &AAPCS)?;
    let ty = &a.types[a.signatures[&FN].params[0].0];
    let origins: Vec<_> = (0..Witnesses::LIMIT)
        .map(|i| Origin {
            image: None,
            function: FN,
            site: Site::Inst(BlockId(0), i),
            address: None,
        })
        .collect();
    check_sites(
        ty,
        claim(Direction::Requires, Strength::Strong, Tag::Signed),
        &origins,
    );
    assert!(
        !ty.evidence
            .contains_key(&claim(Direction::Produces, Strength::Strong, Tag::Signed))
    );
    Ok(())
}
