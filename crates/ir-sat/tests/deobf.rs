use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, RegId, Width},
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use ir_eval::sandbox::{MemoryRegion, NoCallees, SandboxConfig};
use ir_passes::ReadOnlyImage;
use ir_sat::deobf::*;
use std::{collections::BTreeMap, sync::Arc};

const X: RegId = RegId(2);
const OUT: RegId = RegId(3);
const ENTRY: Address = Address {
    context: ContextId(3),
    pc: 0x1000,
};

fn abi(width: u16) -> SandboxConfig {
    SandboxConfig {
        addr_bits: width,
        stack_size: 256,
        sp_reg: RegId(10),
        link_reg: (width == 32).then_some(RegId(14)),
        ..SandboxConfig::default()
    }
}

fn bits(w: u16, value: u64) -> Bits {
    Bits::from_u64(Width::new(w).expect("test width"), value)
}

fn predicate(w: u16, opaque: bool, unexpected: &str) -> Result<Function, String> {
    let (guard, good) = if opaque {
        (
            format!(
                "    %next: bv{w} = add %x, 1:bv{w}\n    %prod: bv{w} = mul %x, %next\n    %bit: bv{w} = and %prod, 1:bv{w}"
            ),
            0x1337,
        )
    } else {
        (format!("    %bit: bv{w} = and %x, 1:bv{w}"), 1)
    };
    let ret = if w == 64 {
        "    %s: bv64 = read_reg[10, bv64]
    %ra: bv64 = read_mem[bv64, le, align=8] %s
    %nextsp: bv64 = add %s, 8:bv64
    write_reg[10, bv64] %nextsp
    indirect_jump 3:bv32, %ra"
    } else {
        "    %ra: bv32 = read_reg[14, bv32]
    indirect_jump 3:bv32, %ra"
    };
    parse(&format!(
        "fn @predicate() -> () {{
entry:
    %x: bv{w} = read_reg[2, bv{w}]
{guard}
    %even: bv1 = eq %bit, 0:bv{w}
    br_if %even, good, other
good:
    jump exit({good}:bv{w})
other:
{unexpected}
exit(%out: bv{w}):
    write_reg[3, bv{w}] %out
{ret}
}}"
    ))
}

#[test]
fn proves_opaque_constant_and_replays_both_witnesses_for_ambiguous_value() -> Result<(), String> {
    for w in [64, 32] {
        let p = Provenance::new();
        let sandbox = abi(w);
        let config = ConcretizeConfig {
            output_reg: OUT,
            abi: Some((&sandbox, ENTRY)),
            ..ConcretizeConfig::default()
        };
        let opaque = predicate(w, true, &format!("    jump exit(0xdead:bv{w})"))?;
        let verdict = concretize_output(&opaque, &p, &config);
        let ConcretizeVerdict::Unique {
            value,
            witness_inputs,
            solver_calls: 2,
        } = verdict
        else {
            return Err(format!("expected a proof: {verdict:?}"));
        };
        assert_eq!(value, bits(w, 0x1337));
        verify_witness(
            &opaque,
            &p,
            ENTRY,
            sandbox.clone(),
            &mut NoCallees,
            &config,
            (&witness_inputs, &value),
        )?;

        let input_dependent = predicate(w, false, &format!("    jump exit(2:bv{w})"))?;
        let verdict = concretize_output(&input_dependent, &p, &config);
        let ConcretizeVerdict::Ambiguous {
            witness_a,
            witness_b,
            solver_calls: 2,
        } = verdict
        else {
            return Err(format!("expected two witnesses: {verdict:?}"));
        };
        assert_ne!(witness_a.1, witness_b.1);
        for (inputs, value) in [&witness_a, &witness_b] {
            assert_eq!(value.low_u64(), 1 + (inputs[&X].low_u64() & 1));
            verify_witness(
                &input_dependent,
                &p,
                ENTRY,
                sandbox.clone(),
                &mut NoCallees,
                &config,
                (inputs, value),
            )?;
        }
        let fixed = ConcretizeConfig {
            fixed_regs: BTreeMap::from([(X, bits(w, 41))]),
            ..config
        };
        let ConcretizeVerdict::Unique {
            value,
            witness_inputs,
            solver_calls: 2,
        } = concretize_output(&input_dependent, &p, &fixed)
        else {
            return Err("a fixed odd input should force one output".into());
        };
        assert_eq!(value, bits(w, 2));
        assert_eq!(witness_inputs[&X], bits(w, 41));
    }
    Ok(())
}

#[test]
fn observes_register_before_call_and_reports_unreachable_stop() -> Result<(), String> {
    let f = parse(
        "fn @stop() -> () {
entry:
    write_reg[3, bv32] 73:bv32
    call 3:bv32, 0x9000:bv32, after
after:
    write_reg[3, bv32] 74:bv32
    ret
}",
    )?;
    let call = Address {
        pc: 0x1040,
        ..ENTRY
    };
    let p = ir_core::provenance::Provenance::from([(
        Site::Term(BlockId(0)),
        Arc::from([SourceInst {
            address: call,
            bytes: Box::from([0; 4]),
        }]),
    )]);
    let sandbox = SandboxConfig {
        stop_at: Some(call),
        ..abi(32)
    };
    let config = ConcretizeConfig {
        output_reg: OUT,
        stop_at: Some(call),
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    let ConcretizeVerdict::Unique {
        value,
        witness_inputs,
        solver_calls: 2,
    } = concretize_output(&f, &p, &config)
    else {
        return Err("call should not execute when observing its pre-state".into());
    };
    assert_eq!(value, bits(32, 73));
    verify_witness(
        &f,
        &p,
        ENTRY,
        sandbox.clone(),
        &mut NoCallees,
        &config,
        (&witness_inputs, &value),
    )?;

    let no_call = parse("fn @ret() -> () { entry:\n write_reg[3, bv32] 3:bv32\n ret\n }")?;
    assert_eq!(
        concretize_output(&no_call, &Provenance::new(), &config),
        ConcretizeVerdict::Unfeasible { solver_calls: 1 }
    );
    Ok(())
}

#[test]
fn immutable_byte_ranges_constrain_symbolic_loads_and_disallow_unmapped_witnesses()
-> Result<(), String> {
    let f = parse(
        "fn @rom() -> () {
entry:
    %addr: bv8 = read_reg[2, bv8]
    %word: bv16 = read_mem[bv16, be, align=1] %addr
    write_reg[3, bv16] %word
    ret
}",
    )?;
    let bytes = [0x12, 0x34, 0x56];
    let ranges = [(0x21, &bytes[..1]), (0x22, &bytes[1..])];
    let readonly = ReadOnlyImage::new(&ranges)?;
    let p = Provenance::new();
    let config = ConcretizeConfig {
        output_reg: OUT,
        readonly: Some(&readonly),
        addr_bits: 32,
        ..ConcretizeConfig::default()
    };
    let verdict = concretize_output(&f, &p, &config);
    let ConcretizeVerdict::Ambiguous {
        witness_a,
        witness_b,
        solver_calls: 2,
    } = verdict
    else {
        return Err(format!(
            "expected both mapped unaligned values: {verdict:?}"
        ));
    };
    let sandbox = SandboxConfig {
        regions: ranges
            .iter()
            .map(|&(start, bytes)| MemoryRegion {
                start,
                bytes: bytes.to_vec(),
                writable: false,
                name: format!("rom {start:#x}"),
            })
            .collect(),
        ..abi(32)
    };
    for (inputs, value) in [&witness_a, &witness_b] {
        assert!(matches!(
            (inputs[&X].low_u64(), value.low_u64()),
            (0x21, 0x1234) | (0x22, 0x3456)
        ));
        verify_witness(
            &f,
            &p,
            ENTRY,
            sandbox.clone(),
            &mut NoCallees,
            &config,
            (inputs, value),
        )?;
    }
    assert_ne!(witness_a.1, witness_b.1);
    let fixed_crossing = ConcretizeConfig {
        fixed_regs: BTreeMap::from([(X, bits(8, 0x21))]),
        ..config.clone()
    };
    assert!(matches!(concretize_output(&f, &p, &fixed_crossing),
        ConcretizeVerdict::Unique { value, .. } if value == bits(16, 0x1234)));
    let fixed = ConcretizeConfig {
        fixed_regs: BTreeMap::from([(X, bits(8, 0x23))]),
        ..config.clone()
    };
    assert_eq!(
        concretize_output(&f, &p, &fixed),
        ConcretizeVerdict::Unfeasible { solver_calls: 1 }
    );
    let missing = ConcretizeConfig {
        readonly: None,
        ..config
    };
    assert!(matches!(
        concretize_output(&f, &p, &missing),
        ConcretizeVerdict::Unknown { .. }
    ));
    Ok(())
}

#[test]
fn budgets_and_reachable_unsupported_paths_cannot_prove_uniqueness() -> Result<(), String> {
    let sandbox = abi(32);
    let p = Provenance::new();
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    let unsupported = "    %dev: bv32 = device_read[7, bv32]\n    jump exit(%dev)";
    let reachable = predicate(32, false, unsupported)?;
    let opaque = predicate(32, true, unsupported)?;
    assert!(
        matches!(concretize_output(&reachable, &p, &config), ConcretizeVerdict::Unknown { reason, solver_calls: 1 } if reason.contains("DeviceRead"))
    );
    assert!(
        matches!(concretize_output(&opaque, &p, &config), ConcretizeVerdict::Unique { value, solver_calls: 2 | 3, .. } if value == bits(32, 0x1337))
    );
    let single = ConcretizeConfig {
        limits: ConcretizeLimits {
            max_calls: 1,
            ..config.limits
        },
        ..config.clone()
    };
    let plain = predicate(32, false, "    jump exit(2:bv32)")?;
    assert!(matches!(
        concretize_output(&plain, &p, &single),
        ConcretizeVerdict::Unknown {
            solver_calls: 1,
            ..
        }
    ));
    let spinning = parse("fn @spin() -> () { entry:\n write_reg[3, bv32] 3:bv32\n jump entry\n }")?;
    let steps = ConcretizeConfig {
        limits: ConcretizeLimits {
            max_steps: 10,
            ..config.limits
        },
        ..config
    };
    assert!(
        matches!(concretize_output(&spinning, &p, &steps), ConcretizeVerdict::Unknown { reason, solver_calls: 0 } if reason.contains("step budget"))
    );
    Ok(())
}

#[test]
fn mismatched_link_register_is_not_an_infeasible_return() -> Result<(), String> {
    let f = parse(
        "fn @mismatch() -> () {
entry:
    %clobber: bv1 = read_reg[2, bv1]
    br_if %clobber, bad, good
bad:
    write_reg[14, bv32] 0x2000:bv32
    write_reg[3, bv32] 2:bv32
    ret
good:
    write_reg[3, bv32] 1:bv32
    ret
}",
    )?;
    let sandbox = abi(32);
    let config = ConcretizeConfig {
        abi: Some((&sandbox, ENTRY)),
        output_reg: OUT,
        ..ConcretizeConfig::default()
    };
    assert!(matches!(concretize_output(&f, &Provenance::new(), &config),
        ConcretizeVerdict::Unknown { reason, .. } if reason.contains("does not match the sentinel")));
    Ok(())
}

#[test]
fn witness_cannot_replace_fixed_registers_or_prepared_abi_bindings() -> Result<(), String> {
    let f = parse("fn @witness() -> () { entry:\n write_reg[3, bv32] 1:bv32\n ret\n }")?;
    let mut sandbox = abi(32);
    sandbox.initial_regs.insert(X, bits(32, 7));
    sandbox.assume_default_mxcsr = true;
    sandbox.mxcsr_reg = Some(RegId(23));
    sandbox.buffers.push((
        RegId(5),
        ir_eval::sandbox::ScratchBufferSpec {
            name: "test".into(),
            initial_bytes: Vec::new(),
            size: 8,
            uninitialized: false,
        },
    ));
    let p = Provenance::new();
    let observation = ConcretizeConfig {
        output_reg: OUT,
        ..ConcretizeConfig::default()
    };
    for (reg, incorrect) in [
        (X, 8),
        (RegId(23), 0x1fc0),
        (RegId(10), 0),
        (RegId(14), 0),
        (RegId(5), 0),
    ] {
        let inputs = BTreeMap::from([(reg, bits(32, incorrect))]);
        let err = verify_witness(
            &f,
            &p,
            ENTRY,
            sandbox.clone(),
            &mut NoCallees,
            &observation,
            (&inputs, &bits(32, 1)),
        );
        assert!(
            matches!(err, Err(reason) if reason.contains(&format!("fixed entry register {}", reg.0)))
        );
    }
    let inputs = ir_eval::sandbox::initial_state(&sandbox, ENTRY)?.registers;
    verify_witness(
        &f,
        &p,
        ENTRY,
        sandbox,
        &mut NoCallees,
        &observation,
        (&inputs, &bits(32, 1)),
    )
}

#[test]
fn delay_slot_observation_reports_fetch_pc_without_executing_slot() -> Result<(), String> {
    let f = parse(
        "fn @delay_slot() -> () {
entry:
    write_reg[32, bv64] 0x1000:bv64
    write_reg[3, bv64] 17:bv64
    write_reg[32, bv64] 0x1004:bv64
    write_reg[3, bv64] 18:bv64
    ret
}",
    )?;
    let pc = RegId(32);
    let slot = Address {
        pc: 0x1004,
        ..ENTRY
    };
    let bundle: Arc<[SourceInst]> = Arc::from([SourceInst {
        address: slot,
        bytes: Box::from([0; 4]),
    }]);
    let p = ir_core::provenance::Provenance::from([
        (Site::Inst(BlockId(0), 2), bundle.clone()),
        (Site::Inst(BlockId(0), 3), bundle),
    ]);
    let sandbox = SandboxConfig {
        pc_reg: Some(pc),
        has_delay_slots: true,
        stop_at: Some(slot),
        ..abi(64)
    };
    let result = ir_eval::sandbox::evaluate(&f, &p, ENTRY, &sandbox, &mut NoCallees)?;
    assert_eq!(result.verdict, ir_eval::sandbox::Verdict::StoppedAtPc);
    assert_eq!(result.state.registers[&pc], bits(64, 0x1004));
    assert_eq!(result.state.registers[&OUT], bits(64, 17));
    assert_eq!(result.steps, 2);
    let config = ConcretizeConfig {
        abi: Some((&sandbox, ENTRY)),
        stop_at: Some(slot),
        output_reg: pc,
        ..ConcretizeConfig::default()
    };
    let ConcretizeVerdict::Unique {
        value,
        witness_inputs,
        ..
    } = concretize_output(&f, &p, &config)
    else {
        return Err("expected a unique delay-slot PC".into());
    };
    assert_eq!(value, bits(64, 0x1004));
    verify_witness(
        &f,
        &p,
        ENTRY,
        sandbox.clone(),
        &mut NoCallees,
        &config,
        (&witness_inputs, &value),
    )
}

#[test]
fn replay_rejects_altered_symbolic_fixed_input() -> Result<(), String> {
    let f = parse("fn @fixed() -> () { entry:\n write_reg[3, bv32] 1:bv32\n ret\n }")?;
    let observation = ConcretizeConfig {
        output_reg: OUT,
        fixed_regs: BTreeMap::from([(X, bits(32, 7))]),
        ..ConcretizeConfig::default()
    };
    let p = Provenance::new();
    for (input, valid) in [(7, true), (8, false)] {
        let regs = BTreeMap::from([(X, bits(32, input))]);
        let result = verify_witness(
            &f,
            &p,
            ENTRY,
            abi(32),
            &mut NoCallees,
            &observation,
            (&regs, &bits(32, 1)),
        );
        assert_eq!(result.is_ok(), valid);
    }
    Ok(())
}

fn source(site: Site, at: Address) -> Provenance {
    ir_core::provenance::Provenance::from([(
        site,
        Arc::from([SourceInst {
            address: at,
            bytes: Box::from([0; 4]),
        }]),
    )])
}

#[test]
fn symbolic_sentinel_cannot_name_code_or_readonly_image() -> Result<(), String> {
    let sandbox = abi(32);
    let sentinel = ir_eval::sandbox::initial_state(&sandbox, ENTRY)?.return_to.ok_or("missing guest sentinel")?;
    let f = parse(
        "fn @returned() -> () { entry:\n write_reg[3, bv32] 1:bv32\n %lr: bv32 = read_reg[14, bv32]\n indirect_jump 3:bv32, %lr\n }",
    )?;
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    let p = source(Site::Term(BlockId(0)), sentinel);
    assert!(
        matches!(concretize_output(&f, &p, &config), ConcretizeVerdict::Unknown { reason, .. } if reason.contains("sentinel collides"))
    );
    let bytes = [(sentinel.pc, [1u8].as_slice())];
    let image = ReadOnlyImage::new(&bytes)?;
    let config = ConcretizeConfig {
        readonly: Some(&image),
        ..config
    };
    assert!(
        matches!(concretize_output(&f, &Provenance::new(), &config), ConcretizeVerdict::Unknown { reason, .. } if reason.contains("sentinel overlaps"))
    );
    Ok(())
}

#[test]
fn branch_pc_does_not_observe_state_after_its_delay_slot() -> Result<(), String> {
    let f = parse(
        "fn @jump() -> () { entry:\n write_reg[3, bv64] 18:bv64\n indirect_jump 3:bv32, 0x2000:bv64\n }",
    )?;
    let mut p = source(
        Site::Inst(BlockId(0), 0),
        Address {
            pc: 0x1004,
            ..ENTRY
        },
    );
    p.merge(source(Site::Term(BlockId(0)), ENTRY));
    let sandbox = SandboxConfig {
        stop_at: Some(ENTRY),
        has_delay_slots: true,
        ..abi(64)
    };
    let concrete = ir_eval::sandbox::evaluate(&f, &p, ENTRY, &sandbox, &mut NoCallees)?;
    assert!(
        matches!(concrete.verdict, ir_eval::sandbox::Verdict::UnmodeledEvent { detail, .. } if detail.contains("after its delay slot"))
    );
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        stop_at: Some(ENTRY),
        ..ConcretizeConfig::default()
    };
    assert!(
        matches!(concretize_output(&f, &p, &config), ConcretizeVerdict::Unknown { reason, .. } if reason.contains("after its delay slot"))
    );
    Ok(())
}

#[test]
fn satisfiable_misalignment_cannot_be_pruned_to_prove_uniqueness() -> Result<(), String> {
    let f = parse(
        "fn @align() -> () {
entry:
    %x: bv8 = read_reg[2, bv8]
    %low: bv8 = and %x, 1:bv8
    %ptr: bv8 = add %low, 0x20:bv8
    %loaded: bv16 = read_mem[bv16, le, align=2] %ptr
    write_reg[3, bv16] %loaded
    ret
}",
    )?;
    let ranges = [(0x20, [1u8, 2, 3].as_slice())];
    let image = ReadOnlyImage::new(&ranges)?;
    let config = ConcretizeConfig {
        output_reg: OUT,
        readonly: Some(&image),
        ..ConcretizeConfig::default()
    };
    assert!(
        matches!(concretize_output(&f, &Provenance::new(), &config), ConcretizeVerdict::Unknown { reason, .. } if reason.contains("misaligned"))
    );
    let fixed = ConcretizeConfig {
        fixed_regs: BTreeMap::from([(X, bits(8, 0))]),
        ..config
    };
    assert!(
        matches!(concretize_output(&f, &Provenance::new(), &fixed), ConcretizeVerdict::Unique { value, .. } if value == bits(16, 0x0201))
    );
    Ok(())
}

#[test]
fn replay_requires_symbolic_abi_registers_in_witness_and_prepared_state() -> Result<(), String> {
    let f = parse("fn @fixed() -> () { entry:\n write_reg[3, bv32] 1:bv32\n ret\n }")?;
    let mut sandbox = abi(32);
    sandbox.initial_regs.insert(X, bits(32, 7));
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    let p = Provenance::new();
    let ConcretizeVerdict::Unique {
        value,
        witness_inputs,
        ..
    } = concretize_output(&f, &p, &config)
    else {
        return Err("expected ABI-derived witness".into());
    };
    let replay = |sandbox, inputs: &WitnessInputs| {
        verify_witness(
            &f,
            &p,
            ENTRY,
            sandbox,
            &mut NoCallees,
            &config,
            (inputs, &value),
        )
    };
    replay(sandbox.clone(), &witness_inputs)?;
    for changed in [None, Some(bits(32, 8))] {
        let mut witness = witness_inputs.clone();
        witness.remove(&X);
        witness.extend(changed.map(|bits| (X, bits)));
        assert!(
            matches!(replay(sandbox.clone(), &witness), Err(reason) if reason.contains("symbolic fixed register 2"))
        );
    }
    let mut missing = sandbox.clone();
    missing.initial_regs.remove(&X);
    assert!(
        matches!(replay(missing, &witness_inputs), Err(reason) if reason.contains("preserve ABI register 2"))
    );
    let mut different_stack = sandbox.clone();
    different_stack.stack_size += 16;
    assert!(
        matches!(replay(different_stack, &witness_inputs), Err(reason) if reason.contains("preserve ABI register 10"))
    );
    Ok(())
}

#[test]
fn replay_cannot_replace_fixed_named_input_even_if_output_is_unchanged() -> Result<(), String> {
    let f = parse(
        "fn @input() -> () {
entry:
    %in: bv32 = read_input[4, bv32]
    %even: bv32 = and %in, 1:bv32
    write_reg[3, bv32] %even
    ret
}",
    )?;
    let mut sandbox = abi(32);
    sandbox.inputs.insert(4, bits(32, 2));
    let p = Provenance::new();
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    let ConcretizeVerdict::Unique {
        value,
        witness_inputs,
        ..
    } = concretize_output(&f, &p, &config)
    else {
        return Err("expected a named-input witness".into());
    };
    let mut replay = sandbox.clone();
    replay.inputs.insert(4, bits(32, 6));
    let result = verify_witness(
        &f,
        &p,
        ENTRY,
        replay,
        &mut NoCallees,
        &config,
        (&witness_inputs, &value),
    );
    assert!(matches!(result, Err(reason) if reason.contains("named inputs differ")));
    Ok(())
}

#[test]
fn split_delay_slot_is_tracked_on_the_reaching_path() -> Result<(), String> {
    let f = parse(
        "fn @split_slot() -> () {
entry:
    %take: bv1 = read_reg[2, bv1]
    write_reg[3, bv64] 17:bv64
    br_if %take, slot, branch
slot:
    write_reg[3, bv64] 18:bv64
    jump branch
branch:
    indirect_jump 3:bv32, 0x2000:bv64
}",
    )?;
    let mut p = source(
        Site::Inst(BlockId(1), 0),
        Address {
            pc: 0x1004,
            ..ENTRY
        },
    );
    p.merge(source(Site::Term(BlockId(2)), ENTRY));
    for take in [0, 1] {
        let sandbox = SandboxConfig {
            stop_at: Some(ENTRY),
            has_delay_slots: true,
            initial_regs: BTreeMap::from([(X, bits(1, take))]),
            ..abi(64)
        };
        let concrete = ir_eval::sandbox::evaluate(&f, &p, ENTRY, &sandbox, &mut NoCallees)?;
        let config = ConcretizeConfig {
            output_reg: OUT,
            abi: Some((&sandbox, ENTRY)),
            stop_at: Some(ENTRY),
            ..ConcretizeConfig::default()
        };
        let symbolic = concretize_output(&f, &p, &config);
        if take == 1 {
            assert!(
                matches!(concrete.verdict, ir_eval::sandbox::Verdict::UnmodeledEvent { detail, .. } if detail.contains("after its delay slot"))
            );
            assert!(
                matches!(symbolic, ConcretizeVerdict::Unknown { reason, .. } if reason.contains("after its delay slot"))
            );
        } else {
            assert_eq!(concrete.verdict, ir_eval::sandbox::Verdict::StoppedAtPc);
            assert!(
                matches!(symbolic, ConcretizeVerdict::Unique { value, .. } if value == bits(64, 17))
            );
        }
    }
    Ok(())
}

#[test]
fn stop_detects_delay_slot_wrapping_in_the_address_width() -> Result<(), String> {
    let f = parse(
        "fn @wrap() -> () { entry:\n write_reg[3, bv64] 18:bv64\n indirect_jump 3:bv32, 0x2000:bv64\n }",
    )?;
    for (width, pc) in [(32, 0xffff_fffc), (64, 0xffff_ffff_ffff_fffc)] {
        let jump = Address { pc, ..ENTRY };
        let mut p = source(Site::Inst(BlockId(0), 0), Address { pc: 0, ..ENTRY });
        p.merge(source(Site::Term(BlockId(0)), jump));
        let sandbox = SandboxConfig {
            stop_at: Some(jump),
            has_delay_slots: true,
            ..abi(width)
        };
        let concrete = ir_eval::sandbox::evaluate(&f, &p, jump, &sandbox, &mut NoCallees)?;
        assert!(
            matches!(concrete.verdict, ir_eval::sandbox::Verdict::UnmodeledEvent { detail, .. } if detail.contains("after its delay slot"))
        );
        let config = ConcretizeConfig {
            output_reg: OUT,
            abi: Some((&sandbox, jump)),
            stop_at: Some(jump),
            ..ConcretizeConfig::default()
        };
        assert!(
            matches!(concretize_output(&f, &p, &config), ConcretizeVerdict::Unknown { reason, .. } if reason.contains("after its delay slot"))
        );
    }
    Ok(())
}

#[test]
fn sentinel_is_reserved_against_half_open_instruction_byte_ranges() -> Result<(), String> {
    let sandbox = abi(32);
    let sentinel = ir_eval::sandbox::initial_state(&sandbox, ENTRY)?.return_to.ok_or("missing guest sentinel")?;
    let f = parse(
        "fn @returned() -> () { entry:\n write_reg[3, bv32] 1:bv32\n %lr: bv32 = read_reg[14, bv32]\n indirect_jump 3:bv32, %lr\n }",
    )?;
    let config = ConcretizeConfig {
        output_reg: OUT,
        abi: Some((&sandbox, ENTRY)),
        ..ConcretizeConfig::default()
    };
    for back in [2, 4] {
        let p = source(
            Site::Term(BlockId(0)),
            Address {
                pc: sentinel.pc - back,
                ..sentinel
            },
        );
        let concrete = ir_eval::sandbox::evaluate(&f, &p, ENTRY, &sandbox, &mut NoCallees);
        let symbolic = concretize_output(&f, &p, &config);
        if back == 2 {
            assert!(matches!(concrete, Err(reason) if reason.contains("sentinel collides")));
            assert!(
                matches!(symbolic, ConcretizeVerdict::Unknown { reason, .. } if reason.contains("sentinel collides"))
            );
        } else {
            assert_eq!(concrete?.verdict, ir_eval::sandbox::Verdict::Returned);
            assert!(
                matches!(symbolic, ConcretizeVerdict::Unique { value, .. } if value == bits(32, 1))
            );
        }
    }
    Ok(())
}
