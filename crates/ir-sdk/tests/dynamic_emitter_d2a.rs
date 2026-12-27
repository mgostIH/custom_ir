//! Dynamic bytes are evidence for one conditional execution, not an image index.
use ir_core::{ast::Function, text::parse};
use ir_sdk::emit::{
    EmittedLeaf, EmitterCheck, EmitterOutcome, MAX_EMITTED_BYTES, MAX_EMITTER_CASES, MachineTarget,
};
use ir_workbench::claim::snapshot::SnapshotOrigin;

const BASE: u64 = 0x50_0000;
const SYSV: MachineTarget = MachineTarget::X86_SYSV;
const ADD: &[u8] = &[0x48, 0x8d, 0x47, 7, 0xc3]; // lea rax, [rdi + 7]; ret

fn spec() -> Result<Function, String> {
    parse("fn @add(%x:bv64) -> bv64 {entry: %y:bv64 = add %x, 7:bv64\n ret %y }")
}

#[test]
fn matching_leaf_is_conditional_on_the_original_fetch_window() -> Result<(), String> {
    let leaf = EmittedLeaf::new(BASE, ADD, SYSV)?;
    let result = leaf.exact(&spec()?)?;
    assert!(matches!(
        result.outcome(),
        EmitterOutcome::Conditional { .. }
    ));
    assert_eq!(result.check(), EmitterCheck::Exact);
    assert_eq!(result.argument_count(), 1);
    assert_eq!(result.snapshot().bytes(), ADD);
    assert_eq!(result.premise().digest(), result.snapshot().key());
    assert_eq!(result.premise().base(), BASE);
    assert_eq!(result.premise().len(), ADD.len());
    assert!(result.origin().is_detached());
    assert!(result.snapshot().readonly_spans().is_empty());
    assert_eq!(
        result.premise().to_premise_summary().kind,
        "assumes_frozen_fetch_window"
    );
    assert!(leaf.replay(&spec()?, &result).is_err());
    Ok(())
}

#[test]
fn changed_byte_replays_original_observations_and_rejects_transplants() -> Result<(), String> {
    let mut bytes = ADD.to_vec();
    bytes[3] = 8;
    let bad = EmittedLeaf::new(BASE, &bytes, SYSV)?;
    let original = EmittedLeaf::new(BASE, ADD, SYSV)?;
    let relocated = EmittedLeaf::new(BASE + 8, &bytes, SYSV)?;
    let spec = spec()?;
    let other = parse("fn @identity(%x:bv64) -> bv64 {entry: ret %x}")?;
    for result in [bad.exact(&spec)?, bad.differential(&spec, 16)?] {
        let EmitterOutcome::Counterexample(witness) = result.outcome() else {
            panic!("lost the mutated displacement: {result:?}");
        };
        let input = witness.inputs.registers[&arch_common::abi::SYSV.args[0]].low_u64();
        let (actual, expected) = bad.replay(&spec, &result)?;
        assert_eq!(actual.outputs[0].low_u64(), input.wrapping_add(8));
        assert_eq!(expected.outputs[0].low_u64(), input.wrapping_add(7));
        assert!(original.replay(&spec, &result).is_err());
        assert!(relocated.replay(&spec, &result).is_err());
        assert!(bad.replay(&other, &result).is_err());
    }
    Ok(())
}

#[test]
fn a_passing_sample_cannot_promote_a_wrong_leaf_to_equivalence() -> Result<(), String> {
    let leaf = EmittedLeaf::new(BASE, &[0x31, 0xc0, 0xc3], SYSV)?; // xor eax,eax; ret
    let identity = parse("fn @identity(%x:bv64) -> bv64 {entry: ret %x}")?;
    // The first deterministic probe is zero. Matching it proves nothing else.
    let sample = leaf.differential(&identity, 1)?;
    assert!(matches!(
        sample.outcome(),
        EmitterOutcome::DifferentialPassed { cases: 1 }
    ));
    let exact = leaf.exact(&identity)?;
    assert_eq!(sample.premise(), exact.premise());
    let (actual, expected) = leaf.replay(&identity, &exact)?;
    assert_eq!(actual.outputs[0].low_u64(), 0);
    assert_ne!(expected.outputs[0].low_u64(), 0);
    let two = leaf.differential(&identity, 2)?;
    let EmitterOutcome::Counterexample(witness) = two.outcome() else {
        panic!("second sample must distinguish zero from identity");
    };
    assert_eq!(witness.case, Some(1));
    assert!(
        !witness.undef_flags.is_empty(),
        "XOR samples must retain their AF choice"
    );
    assert_eq!(
        leaf.replay(&identity, &two)?.1.outputs[0].low_u64(),
        u64::MAX
    );
    assert!(leaf.differential(&identity, 0).is_err());
    assert!(leaf.differential(&identity, MAX_EMITTER_CASES + 1).is_err());
    Ok(())
}

#[test]
fn matching_rax_does_not_hide_a_nonvolatile_clobber() -> Result<(), String> {
    let mut bytes = vec![0x31, 0xdb]; // xor ebx,ebx
    bytes.extend_from_slice(ADD);
    let leaf = EmittedLeaf::new(BASE, &bytes, SYSV)?;
    let spec = spec()?;
    let (actual, expected) = leaf.replay(&spec, &leaf.exact(&spec)?)?;
    assert_eq!(actual.outputs, expected.outputs);
    assert_ne!(actual.preserved, expected.preserved);
    Ok(())
}

#[test]
fn sysv_direction_flag_must_be_zero_on_exit() -> Result<(), String> {
    let spec = spec()?;
    let mut leaves_df_set = vec![0xfd]; // std
    leaves_df_set.extend_from_slice(ADD);
    let bad = EmittedLeaf::new(BASE, &leaves_df_set, SYSV)?;
    let (actual, expected) = bad.replay(&spec, &bad.exact(&spec)?)?;
    assert_eq!(actual.outputs, expected.outputs);
    assert_ne!(actual.preserved, expected.preserved);

    let mut restores_df = vec![0xfd, 0xfc]; // std; cld
    restores_df.extend_from_slice(ADD);
    let ok = EmittedLeaf::new(BASE, &restores_df, SYSV)?;
    assert_eq!(
        ok.exact(&spec)?.premise().to_premise_summary().kind,
        "assumes_frozen_fetch_window"
    );
    Ok(())
}

#[test]
fn sandbox_binding_cannot_move_to_identical_code_at_a_different_address() -> Result<(), String> {
    let first = EmittedLeaf::new(BASE, ADD, SYSV)?.exact(&spec()?)?;
    let moved = EmittedLeaf::new(BASE + 16, ADD, SYSV)?.exact(&spec()?)?;
    let origin = SnapshotOrigin::from_trusted_sandbox_evaluation(
        first.snapshot(),
        "a".repeat(64),
        first.snapshot().placement().start_address(),
        "returned",
    )?;
    let bound = EmittedLeaf::from_snapshot(first.snapshot(), origin.clone())?.exact(&spec()?)?;
    assert_eq!(bound.origin(), &origin);
    assert_eq!(first.premise(), bound.premise());
    assert_ne!(moved.premise(), bound.premise());
    assert!(EmittedLeaf::from_snapshot(moved.snapshot(), origin).is_err());
    Ok(())
}

#[test]
fn rejects_escaped_fetch_indirect_transfer_nonleaf_and_self_modification() {
    for (name, bytes) in [
        ("direct jump outside window", &[0xeb, 0x01, 0xc3][..]),
        ("indirect jump instead of return", &[0xff, 0xe0]),
        ("truncated instruction", &[0x48, 0x8d, 0x47]),
        ("in-window call", &[0xe8, 1, 0, 0, 0, 0xc3, 0xc3]),
        ("RET imm16", &[0xc2, 0, 0]),
        (
            "overwrite next jump",
            &[0xc6, 0x05, 0, 0, 0, 0, 0x90, 0xeb, 0, 0xc3],
        ),
        (
            "read from frozen code as data",
            &[0x8b, 0x05, 0xfa, 0xff, 0xff, 0xff, 0xc3],
        ),
    ] {
        assert!(EmittedLeaf::new(BASE, bytes, SYSV).is_err(), "{name}");
    }
}

#[test]
fn rejects_wrong_abi_oversized_windows_and_invalid_specs() -> Result<(), String> {
    assert!(EmittedLeaf::new(BASE, ADD, MachineTarget::X86_WIN64).is_err());
    assert!(EmittedLeaf::new(BASE, &[], SYSV).is_err());
    assert!(EmittedLeaf::new(u64::MAX - 2, ADD, SYSV).is_err());
    let mut padded = [0x90; MAX_EMITTED_BYTES + 1];
    padded[..ADD.len()].copy_from_slice(ADD);
    assert!(EmittedLeaf::new(BASE, &padded, SYSV).is_err());
    let leaf = EmittedLeaf::new(BASE, &padded[..MAX_EMITTED_BYTES], SYSV)?;
    assert!(matches!(
        leaf.exact(&spec()?)?.outcome(),
        EmitterOutcome::Conditional { .. }
    ));
    for text in [
        "fn @bad(%x:bv32) -> bv32 {entry: ret %x}",
        "fn @bad() -> bv64 {entry: %x:bv64 = read_reg[0,bv64]\n ret %x}",
        "fn @bad(%a:bv64,%b:bv64,%c:bv64,%d:bv64,%e:bv64,%f:bv64,%g:bv64) -> bv64 {entry: ret %a}",
    ] {
        assert!(leaf.exact(&parse(text)?).is_err(), "{text}");
    }
    Ok(())
}
