use ir_core::{
    ast::{Bits, ContextId, Endian, Function, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Certificate, Contract, Counterexample, ExactLimits, MemoryWord, Output, Region,
    RegionKind, Source, Verdict, WordInit, exact,
};

/// Proves in both modes: word-level `sat-smt`, and the eager DRAT-certified encoding.
fn prove(binary: &Function, spec: &Function, contract: &Contract, limits: ExactLimits) -> Result<(), String> {
    let Verdict::ProvedEquivalent { certificate } = exact(binary, spec, contract, limits)? else {
        return Err("expected a proof of equivalence".into());
    };
    assert!(matches!(certificate, Certificate::SmtUnsat | Certificate::Exhaustive { .. }), "{certificate:?}");
    let Verdict::ProvedEquivalent { certificate: Certificate::Drat(proof) } =
        exact(binary, spec, contract, ExactLimits { drat: true, ..limits })?
    else {
        return Err("expected a DRAT-certified proof of equivalence".into());
    };
    assert!(proof.dimacs.starts_with(b"p cnf "));
    assert!(proof.drat.ends_with(b"0\n"));
    Ok(())
}

fn mismatch(binary: &Function, spec: &Function, contract: &Contract) -> Result<Counterexample, String> {
    let Verdict::Counterexample(witness) = exact(binary, spec, contract, ExactLimits::default())? else {
        return Err("expected a concretely replayed counterexample".into());
    };
    assert_eq!(witness.case, None);
    contract.validate_case(&witness.inputs)?;
    Ok(*witness)
}

fn range(width: Width, lo: u64, hi: u64) -> WordInit {
    WordInit::Range { width, lo, hi }
}

#[test]
fn one_bit_equivalence_and_model() -> Result<(), String> {
    let spec_text = "fn @spec(%x: bv1, %y: bv1) -> bv1 { entry: ret %y }";
    let spec = parse(spec_text)?;
    let binary = parse("fn @binary(%x: bv1, %y: bv1) -> bv1 {
        entry:
            %not: bv1 = not %x
            %a: bv1 = and %x, %y
            %b: bv1 = and %not, %y
            %out: bv1 = or %a, %b
            ret %out
    }")?;
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B1, 0, 1)), (RegId(1), range(Width::B1, 0, 1))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    prove(&binary, &spec, &contract, ExactLimits::default())?;
    let wrong = parse(&spec_text.replace("ret %y", "ret 0:bv1"))?;
    let witness = mismatch(&binary, &wrong, &contract)?;
    let one = Bits::from_u64(Width::B1, 1);
    assert_eq!(witness.inputs.registers[&RegId(1)], one);
    assert_eq!(witness.binary_outputs.outputs, [one]);
    assert_eq!(witness.spec_outputs.outputs, [Bits::from_u64(Width::B1, 0)]);
    // Gate budgets are errors, not verdicts (in both modes; no exhaustive shortcut).
    let starved = ExactLimits { max_gates: 1, exhaustive_limit: 0, ..ExactLimits::default() };
    assert!(exact(&binary, &spec, &contract, starved).is_err());
    assert!(exact(&binary, &spec, &contract, ExactLimits { drat: true, ..starved }).is_err());
    Ok(())
}

#[test]
fn symbolic_aliases_use_updated_ram_but_parameters_use_initial_bytes() -> Result<(), String> {
    let binary = parse("fn @binary(%ptr: bv32, %value: bv16) -> bv8 {
        entry:
            write_mem[bv16, be, align=1] %ptr, %value
            %next: bv32 = add %ptr, 1:bv32
            %out: bv8 = read_mem[bv8, le, align=1] %next
            ret %out
    }")?;
    let spec = parse("fn @spec(%ptr: bv32, %value: bv16) -> bv8 {
        entry:
            %low: bv8 = trunc[bv8] %value
            %shift: bv16 = lshr %value, 8:bv16
            %high: bv8 = trunc[bv8] %shift
            %next: bv32 = add %ptr, 1:bv32
            write_mem[bv8, le, align=1] %next, %low
            write_mem[bv8, le, align=1] %ptr, %high
            ret %low
    }")?;
    let source = MemoryWord { address: 0x1000, width: Width::B16, endian: Endian::Little };
    let output = Output::Memory(MemoryWord { address: 0x1001, endian: Endian::Big, ..source });
    let args = vec![Source::Register(RegId(0)), Source::Memory(source)];
    let mut contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0x1000, 0x1001))].into(),
        regions: vec![Region {
            base: 0x1000,
            bytes: vec![Byte { value: 0x10, free: 0x0f }, Byte::ANY, Byte::ANY],
            kind: RegionKind::Ram,
        }],
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0)), (output, output)],
        ..Contract::default()
    };
    prove(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(exact(&binary, &spec, &contract, ExactLimits { max_bytes: 2, ..ExactLimits::default() }).is_err());

    contract.regions[0].kind = RegionKind::ObservedRam;
    let witness = mismatch(&binary, &spec, &contract)?;
    assert_eq!(witness.inputs.memory[0][0] & 0xf0, 0x10);
    assert_eq!(witness.binary_outputs.outputs, witness.spec_outputs.outputs);
    assert_eq!(witness.binary_outputs.stores.len(), 1);
    assert_eq!(witness.spec_outputs.stores.len(), 2);
    assert_eq!(witness.binary_outputs.stores[0].access.endian, Endian::Big);
    assert_eq!(witness.binary_outputs.stores[0].value.width(), Width::B16);
    Ok(())
}

#[test]
fn symbolic_mmio_presence_and_order_are_observable() -> Result<(), String> {
    let binary = parse("fn @binary(%ptr: bv32) -> () {
        entry:
            write_mem[bv8, le, align=1] %ptr, 68:bv8
            write_mem[bv8, le, align=1] 0x3001:bv32, 85:bv8
            ret
    }")?;
    let spec_text = "fn @spec(%ptr: bv32) -> () {
        entry:
            %port: bv1 = eq %ptr, 0x3001:bv32
            br_if %port, observed, tail
        observed:
            write_mem[bv8, le, align=1] 0x3001:bv32, 68:bv8
            jump tail
        tail:
            write_mem[bv8, le, align=1] 0x3001:bv32, 85:bv8
            ret
    }";
    let spec = parse(spec_text)?;
    let contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0x3000, 0x3001))].into(),
        regions: vec![
            Region { base: 0x3000, bytes: vec![Byte::ANY], kind: RegionKind::Ram },
            Region { base: 0x3001, bytes: vec![Byte::fixed(0)], kind: RegionKind::MmioWrite },
        ],
        binary_args: vec![Source::Register(RegId(0))],
        spec_args: vec![Source::Register(RegId(0))],
        ..Contract::default()
    };
    prove(&binary, &spec, &contract, ExactLimits::default())?;
    let wrong = parse("fn @wrong(%ptr: bv32) -> () {
        entry:
            %port: bv1 = eq %ptr, 0x3001:bv32
            br_if %port, observed, tail
        observed:
            write_mem[bv8, le, align=1] 0x3001:bv32, 85:bv8
            write_mem[bv8, le, align=1] 0x3001:bv32, 68:bv8
            ret
        tail:
            write_mem[bv8, le, align=1] 0x3001:bv32, 85:bv8
            ret
    }")?;
    let witness = mismatch(&binary, &wrong, &contract)?;
    assert_eq!(witness.inputs.registers[&RegId(0)].low_u64(), 0x3001);
    assert_eq!(witness.binary_outputs.stores.len(), 2);
    assert_eq!(witness.spec_outputs.stores.len(), 2);
    assert_eq!(witness.binary_outputs.stores[0], witness.spec_outputs.stores[1]);
    assert_eq!(witness.binary_outputs.stores[1], witness.spec_outputs.stores[0]);
    Ok(())
}

#[test]
fn gba_stores_record_cpu_address_and_require_declared_alignment() -> Result<(), String> {
    let binary_text = "fn @binary(%ptr: bv32) -> () {
        entry:
            write_mem[bv16, le, align=1] %ptr, 7:bv16
            ret
    }";
    let binary = parse(binary_text)?;
    let spec = parse("fn @spec() -> () { entry:
        write_mem[bv16, le, align=1] 0x4000:bv32, 7:bv16
        ret
    }")?;
    let contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0x4000, 0x4001))].into(),
        regions: vec![Region {
            base: 0x4000, bytes: vec![Byte::ANY; 2], kind: RegionKind::ObservedRam,
        }],
        binary_args: vec![Source::Register(RegId(0))],
        binary_bus: Bus::Gba,
        ..Contract::default()
    };
    let witness = mismatch(&binary, &spec, &contract)?;
    assert_eq!(witness.binary_outputs.stores[0].address, 0x4001);
    assert_eq!(witness.spec_outputs.stores[0].address, 0x4000);
    let aligned = parse(&binary_text.replace("align=1", "align=2"))?;
    let aligned_contract = Contract {
        spec_args: contract.binary_args.clone(),
        spec_bus: Bus::Gba,
        ..contract
    };
    let err = exact(&aligned, &aligned, &aligned_contract, ExactLimits::default())
        .expect_err("an odd input violates the CPU alignment precondition");
    assert!(err.contains("alignment"), "{err}");
    Ok(())
}

#[test]
fn preserved_registers_and_indirect_exit_are_checked() -> Result<(), String> {
    let text = "fn @guest(%new: bv8) -> () { entry:
        %saved: bv8 = read_reg[7, bv8]
        write_reg[8, bv8] %saved
        write_reg[7, bv8] %new
        indirect_jump 3:bv32, 0xff:bv8
    }";
    let binary = parse(text)?;
    let spec = parse("fn @spec(%value: bv8) -> bv8 { entry: ret %value }")?;
    let contract = Contract {
        registers: [(RegId(7), range(Width::B8, 0, 255))].into(),
        binary_args: vec![Source::Register(RegId(7))],
        spec_args: vec![Source::Register(RegId(7))],
        outputs: vec![(Output::Register(RegId(8)), Output::Return(0))],
        preserved: vec![RegId(7)],
        binary_exit: BinaryExit::Indirect(Address { context: ContextId(3), pc: 0xff }),
        ..Contract::default()
    };
    prove(&binary, &spec, &contract, ExactLimits::default())?;
    let clobber = parse(&text.replace("write_reg[7, bv8] %new", "write_reg[7, bv8] 0:bv8"))?;
    let witness = mismatch(&clobber, &spec, &contract)?;
    assert_eq!(witness.spec_outputs.preserved, [witness.inputs.registers[&RegId(7)].clone()]);
    assert_eq!(witness.binary_outputs.outputs, witness.spec_outputs.outputs);
    assert_ne!(witness.binary_outputs.preserved, witness.spec_outputs.preserved);
    for wrong_exit in [text.replace("3:bv32", "2:bv32"), text.replace("0xff:bv8", "0xfe:bv8")] {
        let wrong = parse(&wrong_exit)?;
        assert!(exact(&wrong, &spec, &contract, ExactLimits::default()).is_err());
    }
    Ok(())
}

#[test]
fn bounded_loop_uses_parallel_phis_and_cannot_prove_incomplete_paths() -> Result<(), String> {
    let binary = parse("fn @loop(%n: bv8, %x: bv8, %y: bv8) -> (bv8, bv8) {
        entry:
            jump rotate(%n, %x, %y)
        rotate(%left: bv8, %first: bv8, %second: bv8):
            %done: bv1 = eq %left, 0:bv8
            br_if %done, end(%first, %second), step
        step:
            %next: bv8 = sub %left, 1:bv8
            jump rotate(%next, %second, %first)
        end(%a: bv8, %b: bv8):
            ret %a, %b
    }")?;
    let spec_text = "fn @parity(%n: bv8, %x: bv8, %y: bv8) -> (bv8, bv8) {
        entry:
            %odd: bv1 = trunc[bv1] %n
            %a: bv8 = select %odd, %y, %x
            %b: bv8 = select %odd, %x, %y
            ret %a, %b
    }";
    let spec = parse(spec_text)?;
    let args = vec![
        Source::Register(RegId(0)), Source::Register(RegId(1)),
        Source::Constant(Bits::from_u64(Width::B8, 0x22)),
    ];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B8, 0, 3)), (RegId(1), range(Width::B8, 0, 255))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: (0..2).map(|i| (Output::Return(i), Output::Return(i))).collect(),
        ..Contract::default()
    };
    let limits = ExactLimits { max_blocks: 9, ..ExactLimits::default() };
    prove(&binary, &spec, &contract, limits)?;
    let wrong = parse(&spec_text.replace("ret %a, %b", "ret %a, %a"))?;
    let witness = mismatch(&binary, &wrong, &contract)?;
    assert_ne!(witness.binary_outputs.outputs[1], witness.spec_outputs.outputs[1]);
    for limit in [ExactLimits { max_blocks: 8, ..limits }, ExactLimits { max_states: 1, ..limits }] {
        let err = exact(&binary, &binary, &contract, limit).expect_err("reaching the same cutoff isn't equivalence");
        assert!(err.contains("incomplete"), "{err}");
    }
    Ok(())
}

#[test]
fn unreachable_faults_do_not_prove_over_reachable_faults() -> Result<(), String> {
    let text = "fn @maybe_trap(%n: bv8) -> bv8 {
        entry:
            %bad: bv1 = eq %n, 7:bv8
            br_if %bad, trap, good
        trap:
            trap_exit[7]
        good:
            ret %n
    }";
    let func = parse(text)?;
    let args = vec![Source::Register(RegId(0))];
    let mut contract = Contract {
        registers: [(RegId(0), range(Width::B8, 2, 4))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    prove(&func, &func, &contract, ExactLimits::default())?;
    contract.registers.insert(RegId(0), range(Width::B8, 2, 7));
    assert!(exact(&func, &func, &contract, ExactLimits::default()).is_err());
    Ok(())
}

#[test]
fn rejected_memory_operations_cannot_count_as_successful_returns() -> Result<(), String> {
    let mut contract = Contract {
        regions: vec![
            Region { base: 0x1000, bytes: vec![Byte::fixed(0)], kind: RegionKind::ReadOnly },
            Region { base: 0x1001, bytes: vec![Byte::fixed(0)], kind: RegionKind::MmioWrite },
        ],
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    for (op, reason) in [
        ("write_mem[bv8, le, align=1] 0x1000:bv32, 0:bv8", "read-only"),
        ("%load: bv8 = read_mem[bv8, le, align=1] 0x1001:bv32", "write-only"),
        ("%load: bv16 = read_mem[bv16, le, align=1] 0x1000:bv32", "unmapped"),
    ] {
        let func = parse(&format!("fn @fault() -> bv8 {{ entry:\n{op}\nret 0:bv8\n}}"))?;
        let err = exact(&func, &func, &contract, ExactLimits::default())
            .expect_err("the invalid memory operation stops both sides");
        assert!(err.contains(reason), "{err}");
    }

    let func = parse("fn @load(%ptr: bv32) -> bv8 { entry:
        %value: bv8 = read_mem[bv8, le, align=1] %ptr
        ret %value
    }")?;
    contract.registers.insert(RegId(0), range(Width::B32, 0x0fff, 0x1000));
    contract.binary_args = vec![Source::Register(RegId(0))];
    contract.spec_args = contract.binary_args.clone();
    assert!(exact(&func, &func, &contract, ExactLimits::default()).is_err());
    Ok(())
}
