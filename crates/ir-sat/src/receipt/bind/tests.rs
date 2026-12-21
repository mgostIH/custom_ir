use super::*;
use ir_core::{
    ast::{ContextId, Endian},
    text::parse,
};
use transition::memory::read;

fn at(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
fn fixture() -> Request {
    let original = parse("fn @identity() -> () { entry: ret }").expect("valid symbolic fixture");
    let p = Program::supplied(
        at(0),
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        original.clone(),
    )
    .expect("valid symbolic fixture");
    Request::new(
        p,
        original,
        wire::Domain {
            registers: vec![wire::RegisterDomain {
                reg: RegId(0),
                width: Width::B8,
                init: wire::RegisterInit::Range { lo: vec![0], hi: vec![1] },
            }],
            regions: vec![wire::Region {
                span: ByteSpan::absolute(12, 4).expect("valid span"),
                bytes: vec![(7, 0); 4],
                kind: wire::RegionKind::Ram,
            }],
            gba: false,
            target: None,
            requires: None,
        },
        ExactMethod::ExactExhaustive,
    )
    .expect("valid symbolic fixture")
}
fn resolver() -> OriginalBodies {
    let r = fixture();
    let h = HostContract {
        address: AddressRule::Flat64,
        immutable_write: ImmutableWrite::RejectContractViolation,
        fault: FaultPolicy::RequireCompletion,
        stack: StackPolicy::Flat,
        events: EventPolicy::OrderedStores,
        memory: MemoryObservation::Selected,
        mapping: r.domain.key(),
        policy_version: VERSION.memory,
    };
    OriginalBodies::new(
        at(0),
        [r.program],
        Observation {
            registers: Box::new([RegId(0)]),
            words: Box::new([]),
            returned: Box::new([]),
            exits: ExitObservation::ReturnAndTarget,
            host: h,
        },
        r.domain,
        Precondition::default(),
    )
    .expect("valid symbolic fixture")
}
#[test]
fn a_guard_is_not_a_bearer_token_for_another_plan_solver_or_cut() {
    let rs = [fixture()];
    let dir = std::env::temp_dir().join(format!("receipt-plan-owner-{}", std::process::id()));
    std::fs::create_dir(&dir).expect("valid symbolic fixture");
    publish(&dir, &rs).expect("valid symbolic fixture");
    let a = admit(&dir, &rs).expect("valid symbolic fixture");
    let b = admit(&dir, &rs).expect("valid symbolic fixture");
    std::fs::remove_dir_all(&dir).expect("valid symbolic fixture");
    assert_eq!(a.roots(), b.roots());
    let bodies = a.originals(at(0)).expect("valid symbolic fixture");
    let t = Transition::new(&bodies);
    let mut e = Engine::new(&t).expect("valid symbolic fixture");
    let mut other = Engine::new(&t).expect("valid symbolic fixture");
    let mut entry = e.entry().expect("valid symbolic fixture");
    let second = other.entry().expect("valid symbolic fixture");
    let proof = PlanOwner::new(&a, &e, &entry);
    proof
        .validate(&a, &e, &entry)
        .expect("valid symbolic fixture");
    assert_eq!(proof.validate(&b, &e, &entry), Err(Refusal::BodyMismatch));
    assert_eq!(
        proof.validate(&a, &other, &second),
        Err(Refusal::UnprovedGuard)
    );
    let x = entry.regs[&RegId(0)];
    let selected = eq64(&mut e.s, x, 1);
    entry.path = e.s.and2(entry.path, selected);
    assert_eq!(proof.validate(&a, &e, &entry), Err(Refusal::UnprovedGuard));
}
fn relation() -> ByteFootprint {
    ByteFootprint::bounded(vec![
        ByteSpan::absolute(13, 2).expect("valid symbolic fixture"),
    ])
    .expect("valid symbolic fixture")
}
#[test]
fn m25_dynamic_relation_arrays_are_independent() {
    let b = resolver();
    let t = Transition::new(&b);
    let mut e = Engine::new(&t).expect("valid symbolic fixture");
    let mut x = e.entry().expect("valid symbolic fixture");
    let mut y = x.clone();
    e.may_write(&mut x, &relation())
        .expect("valid symbolic fixture");
    e.may_write(&mut y, &relation())
        .expect("valid symbolic fixture");
    for order in [Endian::Big, Endian::Little] {
        let at = e.s.bv_u64(13, 64);
        let a = read(&mut e.s, x.ram, at, 2, order);
        let b = read(&mut e.s, y.ram, at, 2, order);
        let same = e.s.eq(a, b);
        assert_eq!(
            e.require(x.path, same, Refusal::Overlap),
            Err(Refusal::Overlap)
        );
    }
}
#[test]
fn m26_repeated_unknown_reads_agree_and_neighbours_survive() {
    let b = resolver();
    let t = Transition::new(&b);
    let mut e = Engine::new(&t).expect("valid symbolic fixture");
    let mut st = e.entry().expect("valid symbolic fixture");
    let initial = st.ram;
    e.may_write(&mut st, &relation())
        .expect("valid symbolic fixture");
    for order in [Endian::Big, Endian::Little] {
        let at = e.s.bv_u64(13, 64);
        let a = read(&mut e.s, st.ram, at, 2, order);
        let x = e.s.declare_bv("also_thirteen", 64);
        let guard = e.s.eq(at, x);
        let path = e.s.and2(guard, st.path);
        let b = read(&mut e.s, st.ram, x, 2, order);
        let same = e.s.eq(a, b);
        e.require(path, same, Refusal::Overlap)
            .expect("valid symbolic fixture");
    }
    for addr in [12, 15] {
        let x = e.s.bv_u64(addr, 64);
        let (a, b) = (e.s.select(initial, x), e.s.select(st.ram, x));
        let equal = e.s.eq(a, b);
        e.require(st.path, equal, Refusal::Overlap)
            .expect("valid symbolic fixture");
    }
}
#[test]
fn mutant_09_preserve_an_unread_relation_written_byte() {
    let b = resolver();
    let t = Transition::new(&b);
    let mut e = Engine::new(&t).expect("valid symbolic fixture");
    let mut st = e.entry().expect("valid symbolic fixture");
    let mut mutant = st.clone();
    // The broken transfer only invalidates the previously tracked byte 13.
    e.may_write(
        &mut mutant,
        &ByteFootprint::bounded(vec![
            ByteSpan::absolute(13, 1).expect("valid symbolic fixture"),
        ])
        .expect("valid symbolic fixture"),
    )
    .expect("valid symbolic fixture");
    e.may_write(&mut st, &relation())
        .expect("valid symbolic fixture");
    let p = e.s.bv_u64(14, 64);
    let old = e.s.select(mutant.ram, p);
    let new = e.s.select(st.ram, p);
    let same = e.s.eq(old, new);
    assert_eq!(
        e.require(st.path, same, Refusal::UnavailableProof),
        Err(Refusal::UnavailableProof)
    );
}
