//! v5 publication is scoped to the expected live code, policy and entry contract.
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[path = "verify_support/leaf.rs"]
mod leaf;
use ir_core::{
    ast::{Bits, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    receipt::{Admission, ExactMethod, MachineKind, PremiseId, Termination},
    spec::{self, Contract, ExactLimits, WordInit},
};
use ir_sdk::{
    Elf64, MxcsrPolicy, Program, Register, X86Reg,
    verify::{EntryScope, ProofScope, ReceiptSession},
};
use leaf::{PrivateTempDir, TEXT_BASE, build_elf, leaf_interface};

fn program(addend: u8) -> Program<Elf64> {
    Program::from_elf_bytes(build_elf(&[(
        TEXT_BASE,
        "leaf_add",
        &[0x8d, 0x47, addend, 0xc3],
    )]))
    .expect("verify w1 receipts fixture")
}

#[test]
fn matching_live_subject_readmits_but_mutation_policy_and_domain_changes_do_not() {
    let dir = PrivateTempDir::new("readmission");
    let base = program(7);
    let leaf = base
        .function(TEXT_BASE)
        .expect("verify w1 receipts fixture");
    let (spec, contract) = leaf_interface();
    let admitted = leaf
        .verification(spec.clone(), contract.clone())
        .publish(dir.path())
        .expect("verify w1 receipts fixture");
    assert!(admitted.scope().is_closed_total());
    assert_eq!(admitted.entry(), leaf.address());
    let reopened = program(7)
        .function(TEXT_BASE)
        .expect("verify w1 receipts fixture")
        .verification(spec.clone(), contract.clone())
        .admit(dir.path())
        .expect("verify w1 receipts fixture");
    assert_eq!(admitted.admission().root(), reopened.admission().root());
    let changed = program(8);
    assert!(
        changed
            .function(TEXT_BASE)
            .expect("verify w1 receipts fixture")
            .verification(spec.clone(), contract.clone())
            .admit(dir.path())
            .is_err()
    );
    assert!(ReceiptSession::load_program(dir.path(), &changed, MxcsrPolicy::Checked).is_err());
    assert!(
        leaf.verification(spec.clone(), contract.clone())
            .mxcsr(MxcsrPolicy::DefaultControlsAtOpSites)
            .admit(dir.path())
            .is_err()
    );
    let mut restricted = contract;
    restricted.registers.insert(
        X86Reg::RDI.id(),
        WordInit::Fixed(Bits::from_u64(Width::B64, 3)),
    );
    // The narrower claim is also true. It must not be mistaken for the published claim.
    assert!(
        leaf.verification(spec, restricted)
            .admit(dir.path())
            .is_err()
    );
}

#[test]
fn mxcsr_is_a_checked_operation_site_premise_not_closed_equivalence() {
    let dir = PrivateTempDir::new("conditional");
    let base = program(7);
    let request = || {
        let (spec, contract) = leaf_interface();
        base.function(TEXT_BASE)
            .expect("verify w1 receipts fixture")
            .verification(spec, contract)
            .mxcsr(MxcsrPolicy::DefaultControlsAtOpSites)
    };
    for checked in [
        request()
            .publish(dir.path())
            .expect("verify w1 receipts fixture"),
        request()
            .admit(dir.path())
            .expect("verify w1 receipts fixture"),
    ] {
        assert!(matches!(checked.admission(), Admission::Conditional(_)));
        assert_eq!(
            checked.scope().premises,
            [PremiseId::default_mxcsr()].into()
        );
        assert!(checked.scope().is_total() && !checked.scope().is_closed_total());
    }
    let (spec, contract) = leaf_interface();
    assert!(
        base.function(TEXT_BASE)
            .expect("verify w1 receipts fixture")
            .verification(spec, contract)
            .admit(dir.path())
            .is_err()
    );
}

#[test]
fn inductive_receipt_without_measure_does_not_prove_termination() {
    use ir_workbench::claim::publication::{Callees, Operation, Prepared};
    let dir = PrivateTempDir::new("partial");
    let guest = parse(
        "fn @loop() -> () {entry: jump head(1:bv8)
        head(%n:bv8): %end:bv1 = eq %n, 0:bv8
        br_if %end, done, more
        more: %prev:bv8 = sub %n, 1:bv8
        jump head(%prev)
        done: ret }",
    )
    .expect("verify w1 receipts fixture");
    let entry = Address {
        context: arch_common::registers::gba::THUMB,
        pc: 24,
    };
    let mut contract = Contract {
        registers: [(RegId(0), WordInit::Full(Width::B8))].into(),
        preserved: vec![RegId(0)],
        ..Default::default()
    };
    contract.loops.push(spec::LoopAnnotation {
        header: 1,
        invariant: spec::Predicate {
            function: parse("fn @inv() -> bv1 { entry: ret 1:bv1 }")
                .expect("verify w1 receipts fixture"),
            args: vec![],
        },
        extra: vec![],
        split: None,
        variant: None,
    });
    for op in [Operation::Publish, Operation::Admit] {
        let program = ir_sat::receipt::Program::supplied(
            entry,
            MachineKind::GbaAapcs,
            &arch_common::abi::AAPCS,
            guest.clone(),
        )
        .expect("verify w1 receipts fixture");
        let checked = Prepared::original(program)
            .check(
                op,
                dir.path(),
                parse("fn @nop() -> () { entry: ret }").expect("verify w1 receipts fixture"),
                contract.clone(),
                ExactMethod::ExactInductive,
                Callees::Verified,
            )
            .expect("verify w1 receipts fixture");
        assert_eq!(checked.scope().termination, Termination::Partial);
        assert!(!checked.scope().is_closed_total());
    }
}

#[test]
fn singleton_sp_and_lr_ranges_remain_conditional_on_publish_and_admit() {
    use arch_common::registers::gba::{LR, SP, THUMB};
    use ir_sdk::Gba;

    let dir = PrivateTempDir::new("singleton-frame");
    let start = 0x0800_0100;
    let (elf, rom) = cartridge::cartridge(
        &[0x70, 0x47, 0, 0], // Thumb bx lr
        &[
            ("$t", start, 0, 0),
            ("$d", start + 2, 0, 0),
            ("leaf", start | 1, 2, 0x12),
        ],
    );
    let gba = Program::<Gba>::from_gba_bytes(
        rom,
        Some(elf),
        ir_image::AdmissionPolicy::RequireMatchedCartridge,
    )
    .expect("matched Thumb leaf");
    let leaf = gba.thumb_function(start.into()).expect("Thumb entry");
    let singleton = |value| {
        let lo = Bits::from_u64(Width::B32, value);
        WordInit::Range { hi: lo.clone(), lo }
    };
    let contract = Contract {
        registers: [(SP, singleton(0x0300_7f00)), (LR, singleton(0x0800_0201))].into(),
        preserved: vec![SP, LR],
        binary_bus: spec::Bus::Gba,
        binary_exit: spec::BinaryExit::Indirect(Address {
            context: THUMB,
            pc: 0x0800_0200,
        }),
        ..Default::default()
    };
    let spec = parse("fn @nop() -> () { entry: ret }").expect("specification");
    let verify = || leaf.verification(spec.clone(), contract.clone());
    let published = verify()
        .publish(dir.path())
        .expect("publish singleton ranges");
    let readmitted = verify()
        .admit(dir.path())
        .expect("re-admit singleton ranges");
    assert_eq!(published.admission().root(), readmitted.admission().root());
    for checked in [published, readmitted] {
        let scope = checked.scope();
        assert_eq!(scope.entry, EntryScope::FixedStackAndLink);
        assert!(scope.is_total() && scope.premises.is_empty());
        assert!(scope.is_conditional() && !scope.is_closed_total());
    }
}

#[test]
fn successful_frame_analysis_keeps_fixed_sp_and_same_mode_link_restrictions() {
    use arch_common::registers::gba::{LR, SP, THUMB};
    let entry = Address {
        context: THUMB,
        pc: 0x0800_0100,
    };
    let ret = Address {
        context: THUMB,
        pc: 0x0800_0200,
    };
    let fixed = |v| WordInit::Fixed(Bits::from_u64(Width::B32, v));
    let guest = parse(
        "fn @f() -> () { entry:
        %lr: bv32 = read_reg[14, bv32]
        %to: bv32 = and %lr, 0xfffffffe:bv32
        indirect_jump 1:bv32, %to }",
    )
    .expect("verify w1 receipts fixture");
    let program = ir_sat::receipt::Program::supplied(
        entry,
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        guest.clone(),
    )
    .expect("verify w1 receipts fixture");
    let mut domain = Contract {
        registers: [(SP, fixed(0x0300_7f00)), (LR, fixed(ret.pc | 1))].into(),
        preserved: vec![SP, LR],
        binary_exit: spec::BinaryExit::Indirect(ret),
        ..Default::default()
    };
    let spec = parse("fn @nop() -> () { entry: ret }").expect("verify w1 receipts fixture");
    let limits = ExactLimits::default();
    let spec::Verdict::ProvedEquivalent { certificate } =
        spec::exact(&guest, &spec, &domain, limits).expect("verify w1 receipts fixture")
    else {
        panic!("expected a fixed-domain proof")
    };
    let frame = spec::parametric::check_frame(&program, &domain, limits)
        .expect("verify w1 receipts fixture");
    assert!(frame.contains("same-mode"));
    let scope = ProofScope::proved(&domain, &certificate, Termination::Total);
    assert_eq!(scope.entry, EntryScope::FixedStackAndLink);
    assert!(scope.is_conditional() && !scope.is_closed_total());
    let (lo, hi) = domain.registers[&SP].bounds();
    domain.registers.insert(SP, WordInit::Range { lo, hi });
    assert_eq!(
        ProofScope::proved(&domain, &certificate, Termination::Total),
        scope
    );
    assert_eq!(
        spec::parametric::check_frame(&program, &domain, limits).expect("singleton SP"),
        frame
    );
    domain.registers.insert(LR, fixed(ret.pc));
    assert!(spec::parametric::check_frame(&program, &domain, limits).is_err());
    domain.registers.insert(LR, fixed(ret.pc | 1));
    domain.registers.insert(SP, fixed(0x0300_7f01));
    assert!(spec::parametric::check_frame(&program, &domain, limits).is_err());
}
