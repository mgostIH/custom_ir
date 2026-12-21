use std::collections::BTreeMap;

use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{
    AnalyzedModule, BodyError, CanonicalBody, CanonicalMap, analyze_module,
    analyze_with_provenance, frame::FrameContract,
};
use ir_core::{
    ast::{BlockId, RegId, ValueId},
    provenance::{Address, Bundle, Provenance, Site, SourceInst},
    text::parse,
};

const A: Address = Address {
    context: ARM,
    pc: 0x1000,
};
const B: Address = Address {
    context: ARM,
    pc: 0x2000,
};
const ENTRY: BlockId = BlockId(0);
const FIRST: ValueId = ValueId(0);
const SECOND: ValueId = ValueId(1);
const ALIEN: ValueId = ValueId(99);
const IR: &str = "fn @test(%0: bv32) -> bv32 {
    bb0:
        %1: bv32 = add %0, 1:bv32
        ret %1
}";
const OTHER_IR: &str = "fn @test(%0: bv32) -> bv32 {
    bb0:
        %1: bv32 = add %0, 2:bv32
        ret %1
}";

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn bundle(pc: u64) -> Bundle {
    vec![SourceInst {
        address: Address { context: ARM, pc },
        bytes: Box::new([0; 4]),
    }]
    .into()
}

#[test]
fn rejects_invalid_ir_and_provenance_sites() -> TestResult {
    let function = parse(IR)?;
    let mut invalid = function.clone();
    invalid.blocks.clear();
    assert!(matches!(
        CanonicalBody::new(A, invalid, Provenance::new()),
        Err(BodyError::Verify(_))
    ));

    for site in [
        Site::Inst(ENTRY, 1),
        Site::Inst(BlockId(1), 0),
        Site::Term(BlockId(1)),
    ] {
        let error = CanonicalBody::new(
            A,
            function.clone(),
            Provenance::from([(site, bundle(A.pc))]),
        )
        .expect_err("out-of-range provenance site");
        assert_eq!(error, BodyError::InvalidProvenanceSite { address: A, site });
    }
    Ok(())
}

#[test]
fn canonical_map_validates_both_endpoints_and_its_owner() -> TestResult {
    let function = parse(IR)?;
    let body = CanonicalBody::new(A, function.clone(), Provenance::new())?;
    assert_eq!(body.canonical_value(FIRST), Some(FIRST));
    assert_eq!(body.canonical_value(SECOND), Some(SECOND));
    assert_eq!(body.canonical_value(ALIEN), None);

    for (pairs, invalid) in [
        (vec![(ALIEN, SECOND)], ALIEN),
        (vec![(FIRST, ALIEN)], ALIEN),
        (vec![(FIRST, FIRST), (FIRST, SECOND)], FIRST),
        (vec![(FIRST, SECOND), (SECOND, SECOND)], SECOND),
    ] {
        assert_eq!(
            CanonicalMap::new(&body, pairs).expect_err("undefined or duplicate canonical value"),
            BodyError::InvalidCanonicalMap {
                address: A,
                value: invalid
            }
        );
    }

    let map = CanonicalMap::new(&body, [(FIRST, SECOND), (SECOND, FIRST)])?;
    let other_fn = parse(OTHER_IR)?;
    let error = CanonicalBody::with_canonical_map(A, other_fn, Provenance::new(), map.clone())
        .expect_err("canonical map is owned by a different body");
    assert!(matches!(error, BodyError::BodyMismatch { expected, actual }
        if actual == body.id() && expected != actual));

    let remapped = CanonicalBody::with_canonical_map(A, function, Provenance::new(), map)?;
    assert_eq!(remapped.canonical_map().get(FIRST), Some(SECOND));
    assert_eq!(remapped.canonical_map().get(SECOND), Some(FIRST));
    Ok(())
}

#[test]
fn rejects_two_bodies_at_one_address() -> TestResult {
    let a = CanonicalBody::new(A, parse(IR)?, Provenance::new())?;
    let b = CanonicalBody::new(A, parse(OTHER_IR)?, Provenance::new())?;
    let result =
        AnalyzedModule::analyze(vec![a, b], &AAPCS, 100_000, FrameContract::default(), &[]);
    assert_eq!(
        result.expect_err("an address must own exactly one body"),
        BodyError::DuplicateBody { address: A },
    );
    Ok(())
}

#[test]
fn facts_refuse_a_different_body_at_the_same_address() -> TestResult {
    let a = CanonicalBody::new(A, parse(IR)?, Provenance::new())?;
    let same = CanonicalBody::new(A, parse(IR)?, Provenance::new())?;
    let b = CanonicalBody::new(A, parse(OTHER_IR)?, Provenance::new())?;
    let sourced = CanonicalBody::new(
        A,
        parse(IR)?,
        Provenance::from([(Site::Term(ENTRY), bundle(A.pc))]),
    )?;
    let module = analyze_module(vec![a], &AAPCS, 100_000, FrameContract::default(), &[])?;
    let analyzed = module.analyzed_body(A).ok_or("missing analyzed body")?;
    analyzed.verify_owner(&same)?;
    for different in [&b, &sourced] {
        assert_ne!(analyzed.id(), different.id());
        assert_eq!(
            analyzed.verify_owner(different),
            Err(BodyError::BodyMismatch {
                expected: different.id(),
                actual: analyzed.id(),
            })
        );
    }
    assert!(analyzed.value_node(FIRST).is_some());
    assert!(analyzed.value_node(SECOND).is_some());
    assert_eq!(analyzed.value_node(ALIEN), None);
    assert!(module.analyzed_body(B).is_none());
    Ok(())
}

#[test]
fn identity_ignores_symbols_and_independent_source_allocations() -> TestResult {
    let make = |name| {
        let mut f = parse(IR)?;
        f.name = name;
        CanonicalBody::new(A, f, Provenance::from([(Site::Term(ENTRY), bundle(A.pc))]))
            .map_err(Box::<dyn std::error::Error>::from)
    };
    let original = make("one".into())?;
    let renamed = make("two".into())?;
    assert_eq!(original.id(), renamed.id());
    assert_eq!(renamed.function().name, "two");
    let module = analyze_module(vec![original], &AAPCS, 100_000, FrameContract::default(), &[])?;
    module.analyzed_body(A).ok_or("missing analyzed body")?.verify_owner(&renamed)?;
    Ok(())
}

#[test]
fn identity_includes_the_canonical_map() -> TestResult {
    let function = parse(IR)?;
    let provenance = Provenance::from([(Site::Term(ENTRY), bundle(A.pc))]);
    let original = CanonicalBody::new(A, function.clone(), provenance.clone())?;
    let identity = CanonicalMap::new(&original, [(SECOND, SECOND), (FIRST, FIRST)])?;
    let same =
        CanonicalBody::with_canonical_map(A, function.clone(), provenance.clone(), identity)?;
    let empty = CanonicalMap::new(&original, [])?;
    let different = CanonicalBody::with_canonical_map(A, function, provenance, empty)?;
    assert_eq!(original.id(), same.id());
    assert_ne!(original.id(), different.id());

    let module = analyze_module(
        vec![original],
        &AAPCS,
        100_000,
        FrameContract::default(),
        &[],
    )?;
    let analyzed = module.analyzed_body(A).ok_or("missing analyzed body")?;
    analyzed.verify_owner(&same)?;
    assert_eq!(
        analyzed.verify_owner(&different),
        Err(BodyError::BodyMismatch {
            expected: different.id(),
            actual: analyzed.id(),
        })
    );
    Ok(())
}

#[test]
fn bound_module_facts_match_legacy_analysis() -> TestResult {
    let functions = BTreeMap::from([
        (
            A,
            parse(
                "fn @caller(%0: bv32) -> bv32 {
            bb0:
                %1: bv32 = read_mem[bv32, le, align=4] 0x08100000:bv32
                call 0:bv32, 8192:bv32, bb1
            bb1:
                write_reg[0, bv32] 42:bv32
                ret %1
        }",
            )?,
        ),
        (
            B,
            parse(
                "fn @callee(%0: bv32) -> bv32 {
            bb0:
                %1: bv32 = read_mem[bv32, le, align=4] 0x08200000:bv32
                write_reg[0, bv32] 7:bv32
                ret %1
        }",
            )?,
        ),
    ]);
    let load = Site::Inst(ENTRY, 0);
    let provenance = BTreeMap::from([
        (
            A,
            Provenance::from([(load, bundle(A.pc)), (Site::Term(ENTRY), bundle(A.pc + 4))]),
        ),
        (B, Provenance::from([(load, bundle(B.pc))])),
    ]);
    let legacy = analyze_with_provenance(&functions, &AAPCS, &provenance)?;
    let bodies = functions
        .into_iter()
        .rev()
        .map(|(addr, f)| CanonicalBody::new(addr, f, provenance[&addr].clone()))
        .collect::<Result<Vec<_>, _>>()?;
    let module = AnalyzedModule::analyze(bodies, &AAPCS, 100_000, FrameContract::default(), &[])?;
    for (addr, load_addr, returned) in [(A, 0x0810_0000, 42), (B, 0x0820_0000, 7)] {
        let analyzed = module.analyzed_body(addr).ok_or("missing analyzed body")?;
        assert_eq!(
            analyzed.body().lookup_provenance(load),
            provenance[&addr].get(&load)
        );
        let signature = analyzed.signature().ok_or("missing signature")?;
        let expected = &legacy.signatures[&addr];
        assert_eq!(signature.inputs, expected.inputs);
        assert_eq!(signature.outputs, expected.outputs);
        assert_eq!(signature.params, expected.params);
        assert_eq!(signature.returns, expected.returns);
        for value in [FIRST, SECOND] {
            assert_eq!(
                analyzed.value_node(value),
                Some(legacy.values[&(addr, value)])
            );
        }
        let access = analyzed
            .constant_access(load)
            .ok_or("missing constant access")?;
        assert_eq!(access.address, load_addr);
        assert_eq!(*access, legacy.constant_accesses[&(addr, load)]);
        let returns = analyzed.return_values().ok_or("missing return values")?;
        assert_eq!(
            returns.get(RegId(0)).and_then(|v| v.unsigned()),
            Some((returned, returned))
        );
        assert_eq!(returns, &*legacy.return_values[&addr]);
    }
    Ok(())
}
