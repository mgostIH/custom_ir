use super::*;
use ir_core::{
    ast::{Op, Width},
    text::parse,
};

#[test]
fn over_budget_refutation_is_not_a_certificate() {
    let cnf = b"p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n";
    let proof = b"1 0\n0\n";
    obligation::check_drat(cnf, proof, 1 << 34).expect("valid DRAT");
    assert!(obligation::check_drat(cnf, proof, 0).is_err());
}

#[test]
fn entry_guard_is_pure_total_explicit_and_never_uses_exit_state() {
    let check = |f: Function, values: Vec<ValueSource>| {
        let body = OwnedVerifiedFunction::verify(f).expect("verified body");
        Predicate::check(
            Arc::new(body),
            values.into(),
            Moment::Entry,
            &[(RegId(0), Width::B1)].into(),
            &[],
        )
    };
    let f = parse("fn @p(%x:bv1) -> bv1 { entry: ret %x }").expect("predicate IR");
    let reg = |when| {
        vec![ValueSource::Register {
            when,
            reg: RegId(0),
        }]
    };
    check(f.clone(), reg(Moment::Entry)).expect("entry guard");
    assert!(check(f, reg(Moment::Exit)).is_err());
    let mut implicit =
        parse("fn @p() -> bv1 { entry: %x:bv1 = read_reg[0,bv1]\nret %x }").expect("register IR");
    for op in [
        Op::ReadReg(RegId(0), Width::B1),
        Op::Havoc(Width::B1),
        Op::ReadInput(0, Width::B1),
    ] {
        implicit.blocks[0].insts[0].op = op;
        assert!(check(implicit.clone(), vec![]).is_err());
    }
    for src in [
        "entry: jump loop\n loop: jump loop",
        "entry: call 0:bv32, 0:bv64, next\n next: ret 1:bv1",
        "entry: %x:bv8 = read_mem[bv8, le, align=1] 0:bv32\n ret 1:bv1",
    ] {
        let f = parse(&format!("fn @p() -> bv1 {{ {src} }}")).expect("guard candidate");
        assert!(check(f, vec![]).is_err());
    }
}

#[test]
fn snapshot_guard_requires_an_accessible_raw_range() {
    use ir_core::ast::Endian;
    let body = Arc::new(
        OwnedVerifiedFunction::verify(
            parse("fn @p(%x:bv8) -> bv1 { entry: %ok:bv1 = eq %x, 0:bv8\nret %ok }")
                .expect("byte guard"),
        )
        .expect("verified byte guard"),
    );
    let check = |start| {
        Predicate::check_mapped(
            Arc::clone(&body),
            Box::new([ValueSource::Bytes {
                when: Moment::Entry,
                range: ByteSpan::absolute(start, 1).expect("guard span"),
                endian: Endian::Little,
            }]),
            Moment::Entry,
            &BTreeMap::new(),
            &[],
            &[ByteSpan::absolute(42, 2).expect("mapped range")],
        )
    };
    check(43).expect("last mapped byte");
    assert!(check(44).is_err());
}
#[test]
fn normalized_byte_effects_and_host_combinations() {
    let b = ByteSpan::absolute(2, 1).expect("second span");
    let a = ByteSpan::absolute(1, 1).expect("first span");
    assert_eq!(
        ByteFootprint::bounded(vec![b, a, b]).expect("finite footprint"),
        ByteFootprint::Bounded(Box::new([a, b]))
    );
    assert!(ByteSpan::absolute(u64::MAX, 2).is_err());
    let mapping = wire::Domain {
        registers: vec![],
        regions: vec![],
        gba: false,
        target: None,
        requires: None,
    }
    .key();
    let mut host = HostContract {
        address: AddressRule::Flat64,
        immutable_write: ImmutableWrite::IgnoreCoveredBytes,
        fault: FaultPolicy::NormalExecutions,
        stack: StackPolicy::Flat,
        events: EventPolicy::Reject,
        memory: MemoryObservation::None,
        mapping,
        policy_version: VERSION.memory,
    };
    host.validate().expect("supported path host");
    host.fault = FaultPolicy::ObservableFirstAccess;
    assert!(host.validate().is_err());
}
