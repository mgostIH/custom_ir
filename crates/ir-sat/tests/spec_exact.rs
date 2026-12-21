use ir_core::{
    ast::{Bits, BlockId, ContextId, Endian, Function, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Certificate, Contract, Counterexample, ExactLimits, MemoryWord, Output, Proof, Reach, Region,
    RegionKind, Source, Verdict, WordInit, exact, reachable_access, reachable_call,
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
    WordInit::range(Bits::from_u64(width, lo), Bits::from_u64(width, hi)).expect("valid range")
}

#[test]
fn returning_to_block_zero_does_not_restore_the_entry_pointer() -> Result<(), String> {
    use ir_sat::spec::{Base, ByteSpan};
    let binary = parse("fn @twice() -> () {
        entry:
            %p:bv32 = read_reg[0,bv32]
            write_mem[bv8,le,align=1] %p, 42:bv8
            %next:bv32 = add %p,1:bv32
            write_reg[0,bv32] %next
            %again:bv1 = eq %p,0x1000:bv32
            br_if %again,entry,done
        done: ret
    }")?;
    let spec = parse("fn @result() -> bv8 { entry: ret 42:bv8 }")?;
    let span = ByteSpan { base: Base::EntryReg(RegId(0)), displacement: 0, len: 2.try_into().expect("two bytes") };
    let second = MemoryWord { span: ByteSpan { displacement: 1, len: std::num::NonZeroU64::MIN, ..span }, endian: Endian::Little };
    let c = Contract {
        registers: [(RegId(0), WordInit::Fixed(Bits::from_u64(Width::B32, 0x1000)))].into(),
        regions: vec![Region { span, bytes: vec![Byte::fixed(0); 2], kind: RegionKind::Ram }],
        outputs: vec![(Output::Memory(second), Output::Return(0))], ..Default::default()
    };
    prove(&binary, &spec, &c, Default::default())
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
    let source = MemoryWord::absolute(0x1000, Width::B16, Endian::Little).expect("valid word");
    let output = Output::Memory(MemoryWord::absolute(0x1001, source.width()?, Endian::Big)?);
    let args = vec![Source::Register(RegId(0)), Source::Memory(source)];
    let mut contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0x1000, 0x1001))].into(),
        regions: vec![Region::absolute(0x1000, vec![Byte { value: 0x10, free: 0x0f }, Byte::ANY, Byte::ANY], RegionKind::Ram).expect("valid region")],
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
            Region::absolute(0x3000, vec![Byte::ANY], RegionKind::Ram).expect("valid region"),
            Region::absolute(0x3001, vec![Byte::fixed(0)], RegionKind::MmioWrite).expect("valid region"),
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
        write_mem[bv16, le, align=1] 0x02004000:bv32, 7:bv16
        ret
    }")?;
    let contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0x0200_4000, 0x0200_4001))].into(),
        regions: vec![Region::absolute(0x0200_4000, vec![Byte::ANY; 2], RegionKind::ObservedRam).expect("valid region")],
        binary_args: vec![Source::Register(RegId(0))],
        binary_bus: Bus::Gba,
        ..Contract::default()
    };
    let witness = mismatch(&binary, &spec, &contract)?;
    assert_eq!(witness.binary_outputs.stores[0].address, 0x0200_4001);
    assert_eq!(witness.spec_outputs.stores[0].address, 0x0200_4000);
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
            Region::absolute(0x1000, vec![Byte::fixed(0)], RegionKind::ReadOnly).expect("valid region"),
            Region::absolute(0x1001, vec![Byte::fixed(0)], RegionKind::MmioWrite).expect("valid region"),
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

/// One full-range 32-bit register argument and one returned word.
fn word_contract() -> Contract {
    let args = vec![Source::Register(RegId(0))];
    Contract {
        registers: [(RegId(0), range(Width::B32, 0, u64::from(u32::MAX)))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    }
}

/// A bit-serial CRC step with an `if` per iteration: 2^32 paths, unless the arms (one
/// block against two) merge before the back edge.
const CRC_BRANCHING: &str = "fn @crc(%x: bv32) -> bv32 {
    entry:
        jump head(0:bv8, %x)
    head(%i: bv8, %v: bv32):
        %done: bv1 = eq %i, ITER:bv8
        br_if %done, end(%v), body
    body:
        %low: bv1 = trunc[bv1] %v
        %shifted: bv32 = lshr %v, 1:bv32
        br_if %low, odd, even(%shifted)
    odd:
        %mixed: bv32 = xor %shifted, 0xedb88320:bv32
        jump even(%mixed)
    even(%next: bv32):
        %step: bv8 = add %i, 1:bv8
        jump head(%step, %next)
    end(%r: bv32):
        ret %r
}";

const CRC_MASKED: &str = "fn @crc(%x: bv32) -> bv32 {
    entry:
        jump head(0:bv8, %x)
    head(%i: bv8, %v: bv32):
        %done: bv1 = eq %i, ITER:bv8
        br_if %done, end(%v), body
    body:
        %low: bv32 = and %v, 1:bv32
        %mask: bv32 = sub 0:bv32, %low
        %poly: bv32 = and %mask, POLY:bv32
        %shifted: bv32 = lshr %v, 1:bv32
        %next: bv32 = xor %shifted, %poly
        %step: bv8 = add %i, 1:bv8
        jump head(%step, %next)
    end(%r: bv32):
        ret %r
}";

#[test]
fn branching_loops_merge_their_arms_before_the_back_edge() -> Result<(), String> {
    let contract = word_contract();
    for iterations in ["16", "32"] {
        let binary = parse(&CRC_BRANCHING.replace("ITER", iterations))?;
        let spec_text = CRC_MASKED.replace("ITER", iterations);
        let spec = parse(&spec_text.replace("POLY", "0xedb88320"))?;
        prove(&binary, &spec, &contract, ExactLimits::default())?;
        let wrong = parse(&spec_text.replace("POLY", "0xedb88321"))?;
        let witness = mismatch(&binary, &wrong, &contract)?;
        assert_ne!(witness.binary_outputs, witness.spec_outputs);
    }
    // Merged states still respect the block budget: 32 iterations need more than 64.
    let binary = parse(&CRC_BRANCHING.replace("ITER", "32"))?;
    let limits = ExactLimits { max_blocks: 64, ..ExactLimits::default() };
    let err = exact(&binary, &binary, &contract, limits).expect_err("clipped paths are not equivalence");
    assert!(err.contains("incomplete"), "{err}");
    Ok(())
}

#[test]
fn sequential_diamonds_merge_at_each_join() -> Result<(), String> {
    // Twelve diamonds that each add a constant when one bit of x is set (4096 paths).
    let mut binary = String::from("fn @bits(%x: bv32) -> bv32 {\n entry:\n jump d0(0:bv32)\n");
    let mut spec = String::from("fn @bits(%x: bv32) -> bv32 {\n entry:\n");
    let mut acc = "0:bv32".to_string();
    for i in 0..12 {
        let c = 3 * i + 1;
        binary.push_str(&format!(
            " d{i}(%a{i}: bv32):\n %s{i}: bv32 = lshr %x, {i}:bv32\n %t{i}: bv1 = trunc[bv1] %s{i}\n \
             br_if %t{i}, y{i}, d{n}(%a{i})\n y{i}:\n %n{i}: bv32 = add %a{i}, {c}:bv32\n jump d{n}(%n{i})\n",
            n = i + 1
        ));
        spec.push_str(&format!(
            " %s{i}: bv32 = lshr %x, {i}:bv32\n %t{i}: bv1 = trunc[bv1] %s{i}\n \
             %c{i}: bv32 = select %t{i}, {c}:bv32, 0:bv32\n %acc{i}: bv32 = add {acc}, %c{i}\n"
        ));
        acc = format!("%acc{i}");
    }
    binary.push_str(" d12(%a12: bv32):\n ret %a12\n}");
    spec.push_str(&format!(" ret {acc}\n}}"));
    let (binary, spec_fn) = (parse(&binary)?, parse(&spec)?);
    let contract = word_contract();
    // The state budget is far below the path count.
    let limits = ExactLimits { max_states: 64, ..ExactLimits::default() };
    prove(&binary, &spec_fn, &contract, limits)?;
    let wrong = parse(&spec.replace("%c11: bv32 = select %t11, 34:bv32", "%c11: bv32 = select %t11, 35:bv32"))?;
    mismatch(&binary, &wrong, &contract)?;
    Ok(())
}

#[test]
fn restoring_division_loop_matches_udiv_and_urem() -> Result<(), String> {
    // Arms of one and two blocks per iteration; the remainder stays below the divisor,
    // so a divisor below 2^7 keeps 2r + 1 within 8 bits.
    let binary = parse("fn @div(%n: bv8, %d: bv8) -> (bv8, bv8) {
        entry:
            jump head(0:bv8, 0:bv8, 0:bv8)
        head(%i: bv8, %q: bv8, %r: bv8):
            %done: bv1 = eq %i, 8:bv8
            br_if %done, end(%q, %r), body
        body:
            %k: bv8 = sub 7:bv8, %i
            %shifted: bv8 = lshr %n, %k
            %bit: bv8 = and %shifted, 1:bv8
            %r2: bv8 = shl %r, 1:bv8
            %r3: bv8 = or %r2, %bit
            %q2: bv8 = shl %q, 1:bv8
            %fits: bv1 = ule %d, %r3
            br_if %fits, take, next(%q2, %r3)
        take:
            %r4: bv8 = sub %r3, %d
            %q3: bv8 = or %q2, 1:bv8
            jump next(%q3, %r4)
        next(%qn: bv8, %rn: bv8):
            %step: bv8 = add %i, 1:bv8
            jump head(%step, %qn, %rn)
        end(%qq: bv8, %rr: bv8):
            ret %qq, %rr
    }")?;
    let spec_text = "fn @div(%n: bv8, %d: bv8) -> (bv8, bv8) {
        entry:
            %q: bv8 = udiv %n, %d
            %r: bv8 = urem %n, %d
            ret %q, %r
    }";
    let spec = parse(spec_text)?;
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B8, 0, 0xff)), (RegId(1), range(Width::B8, 1, 0x7f))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: (0..2).map(|i| (Output::Return(i), Output::Return(i))).collect(),
        ..Contract::default()
    };
    let limits = ExactLimits { exhaustive_limit: 0, ..ExactLimits::default() };
    prove(&binary, &spec, &contract, limits)?;
    let wrong = parse(&spec_text.replace("%r: bv8 = urem %n, %d", "%r: bv8 = sub %n, %d"))?;
    let witness = mismatch(&binary, &wrong, &contract)?;
    assert_ne!(witness.binary_outputs.outputs[1], witness.spec_outputs.outputs[1]);
    Ok(())
}

#[test]
fn merged_paths_keep_their_own_block_counts() -> Result<(), String> {
    // Both paths enter four blocks, through prefixes of three and two blocks.
    let binary = parse("fn @skip(%x: bv1) -> bv1 {
        entry:
            br_if %x, long, join(0:bv1)
        long:
            jump join(1:bv1)
        join(%skip: bv1):
            br_if %skip, end, extra
        extra:
            jump end
        end:
            ret 0:bv1
    }")?;
    let spec = parse("fn @spec(%x: bv1) -> bv1 { entry: ret 0:bv1 }")?;
    let args = vec![Source::Register(RegId(0))];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B1, 0, 1))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    prove(&binary, &spec, &contract, ExactLimits { max_blocks: 4, ..ExactLimits::default() })?;
    let short = ExactLimits { max_blocks: 3, ..ExactLimits::default() };
    let err = exact(&binary, &spec, &contract, short).expect_err("clipped paths are not equivalence");
    assert!(err.contains("incomplete"), "{err}");
    Ok(())
}

/// Two values per arm whose difference is the same on both paths but not one constant.
fn arms_contract(bits: Width) -> Contract {
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1)), Source::Register(RegId(2))];
    let full = if bits == Width::B64 { u64::MAX } else { (1 << bits.bits()) - 1 };
    Contract {
        registers: [(RegId(0), range(Width::B1, 0, 1)), (RegId(1), range(bits, 0, full)), (RegId(2), range(bits, 0, full))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    }
}

#[test]
fn arms_that_fold_on_each_path_fold_when_merged() -> Result<(), String> {
    // An arm no input reaches does not spend the state budget.
    let binary = parse("fn @arms(%x: bv1, %v: bv8, %w: bv8) -> bv8 {
        entry:
            %v1: bv8 = add %v, 1:bv8
            %w1: bv8 = add %w, 1:bv8
            br_if %x, join(%v, %v1), join(%w, %w1)
        join(%a: bv8, %b: bv8):
            %gap: bv8 = sub %b, %a
            %one: bv1 = eq %gap, 1:bv8
            br_if %one, done, dead0
        done:
            ret 0:bv8
        dead0:
            jump dead1
        dead1:
            jump dead2
        dead2:
            ret 0:bv8
    }")?;
    let spec = parse("fn @spec(%x: bv1, %v: bv8, %w: bv8) -> bv8 { entry: ret 0:bv8 }")?;
    prove(&binary, &spec, &arms_contract(Width::B8), ExactLimits { max_states: 5, max_blocks: 5, ..ExactLimits::default() })?;
    // A table read at an address each path folds to a constant stays within the table
    // (the eager DRAT encoding needs the address range).
    let binary = parse("fn @rom(%x: bv1, %v: bv64, %u: bv64) -> bv8 {
        entry:
            %v2: bv64 = sub %v, 2:bv64
            %v3: bv64 = sub %v, 3:bv64
            br_if %x, join(%v2), join(%v3)
        join(%a: bv64):
            %at: bv64 = sub %a, %v
            %byte: bv8 = read_mem[bv8, le, align=1] %at
            ret %byte
    }")?;
    let spec = parse("fn @spec(%x: bv1, %v: bv64, %u: bv64) -> bv8 { entry: ret 0:bv8 }")?;
    let mut contract = arms_contract(Width::B64);
    contract.regions = vec![Region::absolute(0xffff_ffff_ffff_fffd, vec![Byte { value: 0, free: 0 }, Byte { value: 0, free: 0 }, Byte { value: 1, free: 0 }], RegionKind::ReadOnly).expect("valid region")];
    prove(&binary, &spec, &contract, ExactLimits::default())
}

#[test]
fn merged_arms_only_a_solver_rules_out_still_verify() -> Result<(), String> {
    // `and %a, %b` is zero on each arm, which the merged operands do not fold to.
    let masked = |tail: &str| parse(&format!("fn @masked(%x: bv1, %v: bv64, %w: bv64) -> bv8 {{
        entry:
            %nv: bv64 = not %v
            %nw: bv64 = not %w
            br_if %x, join(%v, %nv), join(%w, %nw)
        join(%a: bv64, %b: bv64):
            %mask: bv64 = and %a, %b
            {tail}
    }}"));
    let spec = |value: u8| parse(&format!("fn @spec(%x: bv1, %v: bv64, %w: bv64) -> bv8 {{ entry: ret {value}:bv8 }}"));
    // An operation without a lowering on the dead arm.
    let wide = masked("%zero: bv1 = eq %mask, 0:bv64
            br_if %zero, done, dead
        done:
            ret 0:bv8
        dead:
            %s: bv65535, %c: bv1, %o: bv1 = adc 0:bv65535, 0:bv65535, 0:bv1
            ret 0:bv8")?;
    prove(&wide, &spec(0)?, &arms_contract(Width::B64), ExactLimits::default())?;
    // A table read at an address with no small domain once merged: the eager DRAT
    // encoding covers the one mapped byte instead of the domain.
    let rom = masked("%at: bv64 = add %mask, 0xffffffffffffffff:bv64
            %byte: bv8 = read_mem[bv8, le, align=1] %at
            ret %byte")?;
    let mut contract = arms_contract(Width::B64);
    contract.regions = vec![Region::absolute(u64::MAX, vec![Byte { value: 1, free: 0 }], RegionKind::ReadOnly).expect("valid region")];
    prove(&rom, &spec(1)?, &contract, ExactLimits::default())
}

/// Floating-point values, flags and traps: `x + x` equals `x * 2` for every encoding
/// and supported rounding mode (NaN payloads and flags included), but not `x * 3`; a
/// rounding mode above 3 traps on both sides, which is no successful return.
#[test]
fn floating_point_results_and_flags_are_compared_exactly() -> Result<(), String> {
    let doubled = parse("fn @doubled(%x: bv32, %rm: bv3) -> (bv32, bv5) {
        entry:
            %r: bv32, %f: bv5 = fadd[f32, ieee] %x, %x, %rm
            ret %r, %f
    }")?;
    let scaled = |factor: u32| {
        parse(&format!("fn @scaled(%x: bv32, %rm: bv3) -> (bv32, bv5) {{
            entry:
                %r: bv32, %f: bv5 = fmul[f32, ieee] %x, {factor:#x}:bv32, %rm
                ret %r, %f
        }}"))
    };
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B32, 0, u64::from(u32::MAX))), (RegId(1), range(Width::B3, 0, 3))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0)), (Output::Return(1), Output::Return(1))],
        ..Contract::default()
    };
    prove(&doubled, &scaled(2.0f32.to_bits())?, &contract, ExactLimits::default())?;
    let witness = mismatch(&doubled, &scaled(3.0f32.to_bits())?, &contract)?;
    assert_ne!(witness.binary_outputs, witness.spec_outputs);
    Ok(())
}

/// FP comparisons cost about their operand width, not an arithmetic circuit: a long
/// run of them fits the default work budget.
#[test]
fn floating_point_comparisons_are_charged_by_width() -> Result<(), String> {
    let compares: String = (0..1100).map(|i| format!("    %c{i}: bv1, %f{i}: bv5 = feq[f64, ieee] 0:bv64, 0:bv64, 0:bv3\n")).collect();
    let binary = parse(&format!("fn @compares() -> bv32 {{\n  entry:\n{compares}    ret 0:bv32\n}}"))?;
    let spec = parse("fn @zero() -> bv32 { entry: ret 0:bv32 }")?;
    let contract = Contract { outputs: vec![(Output::Return(0), Output::Return(0))], ..Contract::default() };
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(matches!(verdict, Verdict::ProvedEquivalent { .. }), "{verdict:?}");
    Ok(())
}

/// An FP operation whose results nothing reads matters only by whether it completes:
/// with IEEE policy its rounding mode decides, so unused divisions cost no divider.
#[test]
fn unused_floating_point_results_cost_only_their_completion() -> Result<(), String> {
    let divisions: String = (0..1000).map(|i| format!("    %q{i}: bv64, %f{i}: bv5 = fdiv[f64, ieee] %x, %y, 0:bv3\n")).collect();
    let binary = parse(&format!("fn @divs(%x: bv64, %y: bv64) -> bv32 {{\n  entry:\n{divisions}    ret 0:bv32\n}}"))?;
    let spec = parse("fn @zero(%x: bv64, %y: bv64) -> bv32 { entry: ret 0:bv32 }")?;
    let args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    let contract = Contract {
        registers: [(RegId(0), range(Width::B64, 0, u64::MAX)), (RegId(1), range(Width::B64, 0, u64::MAX))].into(),
        binary_args: args.clone(),
        spec_args: args,
        outputs: vec![(Output::Return(0), Output::Return(0))],
        ..Contract::default()
    };
    let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
    assert!(matches!(verdict, Verdict::ProvedEquivalent { .. }), "{verdict:?}");
    Ok(())
}

/// Binary-only reachability: a call or an access behind a branch is reported only when
/// an input reaches it; a path cut by an unmodeled barrier, an operation without a
/// symbolic lowering, a call or a block budget stays open, never proof that the call or
/// access is unreachable.
#[test]
fn reachability_queries_witness_calls_and_accesses_and_stay_open_at_cuts() -> Result<(), String> {
    let binary = |middle: &str| parse(&format!("fn @g() -> () {{
        entry:
            %x: bv32 = read_reg[0, bv32]
            %big: bv1 = ult 0x10:bv32, %x
            br_if %big, far, near
        far:
            {middle}
            call 0:bv32, 0x100:bv32, near
        near:
            %v: bv32 = read_mem[bv32, le, align=1] %x
            ret
    }}"));
    let contract = |hi: u64| Contract {
        registers: [(RegId(0), range(Width::B32, 0, hi))].into(),
        regions: vec![Region::absolute(0, vec![Byte::ANY; 0x40], RegionKind::Ram).expect("valid region")],
        ..Contract::default()
    };
    let limits = ExactLimits::default();
    let plain = binary("")?;
    let Reach::Reached((block, case)) = reachable_call(&plain, &contract(0x20), limits)? else {
        return Err("the call is reachable for r0 > 0x10".into());
    };
    assert_eq!(block.0, 1);
    assert!(case.registers[&RegId(0)].low_u64() > 0x10, "{case:?}");
    assert!(matches!(reachable_call(&plain, &contract(0x10), limits)?, Reach::Unreachable { proof: None }));
    let error = reachable_call(&binary("barrier[23]")?, &contract(0x20), limits).expect_err("a barrier cuts the path to the call");
    assert!(error.contains("barrier"), "{error}");
    // The interpreter runs an operation the symbolic lowering rejects (a carry chain past
    // the solver's width limit): the path stays open.
    let wide = "%w: bv65535 = zext[bv65535] %x\n %s: bv65535, %c: bv1, %o: bv1 = adc %w, %w, 0:bv1";
    let error = reachable_call(&binary(wide)?, &contract(0x20), limits).expect_err("an unlowered operation cuts the path");
    assert!(error.contains("cut a path"), "{error}");
    // A register outside the contract leaves the path open, never closed.
    let error = reachable_call(&binary("%u: bv32 = read_reg[5, bv32]")?, &contract(0x20), limits)
        .expect_err("an uninitialized register read cuts the path to the call");
    assert!(error.contains("cut a path"), "{error}");

    let (low, high) = (std::slice::from_ref(&(0x8..0xc)), std::slice::from_ref(&(0x30..0x40)));
    assert!(matches!(reachable_access(&plain, &contract(0x10), limits, None, low)?, Reach::Reached(())));
    assert!(matches!(reachable_access(&plain, &contract(0x10), limits, None, high)?, Reach::Unreachable { proof: None }));
    // The interpreter resumes after a call, so a path reaching one stays open too.
    let error = reachable_access(&plain, &contract(0x20), limits, None, high).expect_err("the call cuts a path");
    assert!(error.contains("a call"), "{error}");
    let clipped = ExactLimits { max_blocks: 1, ..limits };
    let error = reachable_access(&plain, &contract(0x10), clipped, None, high).expect_err("the budget cuts every path");
    assert!(error.contains("budget"), "{error}");
    // Round 6: in DRAT mode an unreachability answer carries a refutation of exactly its
    // CNF, which the independent checker accepts; a reachable call still has a witness.
    let drat = ExactLimits { drat: true, ..limits };
    let refutations = [
        refutation(reachable_call(&plain, &contract(0x10), drat)?),
        refutation(reachable_access(&plain, &contract(0x10), drat, None, high)?),
    ];
    for proof in refutations {
        let proof = proof.ok_or("expected a DRAT refutation")?;
        let cnf = sat_types::dimacs::parse_dimacs(&proof.dimacs, sat_types::dimacs::ParseOptions { relaxed: false })
            .map_err(|error| format!("{error:?}"))?.cnf;
        let text = std::str::from_utf8(&proof.drat).map_err(|error| error.to_string())?;
        sat_testkit::rup::check_drat(&cnf, text)?;
    }
    assert!(matches!(reachable_call(&plain, &contract(0x20), drat)?, Reach::Reached((BlockId(1), _))));
    Ok(())
}

fn refutation<W>(reach: Reach<W>) -> Option<Proof> {
    match reach {
        Reach::Unreachable { proof } => proof,
        Reach::Reached(_) => None,
    }
}

fn below_entry() -> Result<ir_sat::receipt::Predicate,String> {
    use ir_sat::receipt::{Moment,Predicate,ValueSource};
    let body = parse("fn @below(%out:bv8,%in:bv8) -> bv1 { entry: %ok:bv1 = ult %out,%in\n ret %ok }")?;
    Predicate::check(ir_core::verified::OwnedVerifiedFunction::verify(body).map_err(|e| e.to_string())?.into(),
        Box::new([ValueSource::Register { when:Moment::Exit,reg:RegId(0) },ValueSource::Register { when:Moment::Entry,reg:RegId(1) }]),
        Moment::Exit,&[(RegId(0),Width::B8),(RegId(1),Width::B8)].into(),&[])
}

#[test]
fn guarded_return_proof_observes_entry_divisor_and_rejects_mutants() -> Result<(), String> {
    let contract = |lo: u64| Contract {
        registers: [(RegId(1), WordInit::range(Bits::from_u64(Width::B8, lo), Bits::from_u64(Width::B8, 255)).expect("valid range"))].into(),
        postcondition: Some(below_entry().expect("typed snapshot predicate")),
        ..Contract::default()
    };
    let spec = parse("fn @spec() -> bv8 { entry: ret 1:bv8 }")?;
    let run = |value, contract: Contract| {
        let f = parse(&format!("fn @f() -> () {{
            entry:
                write_reg[0, bv8] {value}:bv8
                write_reg[1, bv8] 0:bv8
                ret
        }}"))?;
        exact(&f, &spec, &contract, ExactLimits { drat: true, ..Default::default() })
    };
    let Verdict::ProvedEquivalent { certificate: Certificate::Drat(proof) } = run(3, contract(4))? else {
        return Err("guarded bound did not prove".into());
    };
    let cnf = sat_types::dimacs::parse_dimacs(&proof.dimacs, sat_types::dimacs::ParseOptions { relaxed: false })
        .map_err(|error| format!("{error:?}"))?.cnf;
    let drat = std::str::from_utf8(&proof.drat).map_err(|error| error.to_string())?;
    sat_testkit::rup::check_drat(&cnf, drat)?;
    assert!(sat_testkit::rup::check_drat(&cnf, drat.strip_suffix("0\n").ok_or("missing empty clause")?).is_err());
    assert!(matches!(run(4, contract(4))?, Verdict::Counterexample(_)));
    assert!(matches!(run(3, contract(1))?, Verdict::Counterexample(_)));
    assert!(WordInit::range(Bits::from_u64(Width::B8, 255), Bits::from_u64(Width::B8, 4)).is_err());
    Ok(())
}

#[test]
fn guarded_return_rejects_reentry_after_divisor_changes() -> Result<(), String> {
    let body = parse("fn @reentered() -> () {
        entry:
            %divisor: bv8 = read_reg[1, bv8]
            %first: bv1 = ult %divisor, 8:bv8
            br_if %first, increase, exit
        increase:
            write_reg[1, bv8] 8:bv8
            jump entry
        exit:
            write_reg[0, bv8] 7:bv8
            ret
    }")?;
    let contract = Contract {
        registers: [(RegId(1), WordInit::range(Bits::from_u64(Width::B8, 4), Bits::from_u64(Width::B8, 255))?)].into(),
        postcondition: Some(below_entry().expect("typed snapshot predicate")),
        ..Contract::default()
    };
    let spec = parse("fn @true() -> () { entry: ret }")?;
    let Verdict::Counterexample(item) = exact(&body,&spec,&contract,Default::default())? else { return Err("reentry overwrote entry snapshot".into()); };
    assert!(item.inputs.registers[&RegId(1)].low_u64() < 8);
    Ok(())
}

#[test]
fn x86_dead_undefined_flags_prove_drat_and_smt() -> Result<(), String> {
    // Models GCC's `xor eax, eax; ret` where `AF` receives bit 4 of `read_input[0, bv16]`
    // and is never read by any output or preserved register.
    let binary = parse("fn @zero() -> () {
        entry:
            %u: bv16 = read_input[0, bv16]
            %af: bv1 = extract[4, bv1] %u
            write_reg[19, bv1] %af
            write_reg[0, bv64] 0:bv64
            ret
    }")?;
    let spec = parse("fn @spec() -> bv64 { entry: ret 0:bv64 }")?;
    let contract = Contract {
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        symbolic_undefined_flags: true,
        ..Contract::default()
    };
    for drat in [false, true] {
        let verdict = exact(&binary, &spec, &contract, ExactLimits { drat, ..Default::default() })?;
        assert!(matches!(verdict, Verdict::ProvedEquivalent { .. }), "drat={drat}: {verdict:?}");
    }
    // Supplied IR without explicit x86 undefined-flag policy stays fail-closed.
    let closed = Contract { symbolic_undefined_flags: false, ..contract };
    assert!(exact(&binary, &spec, &closed, ExactLimits::default()).is_err());
    Ok(())
}

#[test]
fn x86_live_undefined_flags_refuted_by_smt_counterexample() -> Result<(), String> {
    // Returning an undefined flag bit must NEVER be proved equal to 0!
    let binary = parse("fn @leak_af() -> () {
        entry:
            %u: bv16 = read_input[0, bv16]
            %af: bv1 = extract[4, bv1] %u
            write_reg[0, bv1] %af
            ret
    }")?;
    let spec = parse("fn @spec() -> bv1 { entry: ret 0:bv1 }")?;
    let contract = Contract {
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        symbolic_undefined_flags: true,
        ..Contract::default()
    };
    for drat in [false, true] {
        let verdict = exact(&binary, &spec, &contract, ExactLimits { drat, ..Default::default() })?;
        let Verdict::Counterexample(item) = verdict else {
            return Err(format!("live undefined flag must be refuted (drat={drat}), got {verdict:?}"));
        };
        assert_ne!(item.binary_outputs, item.spec_outputs);
    }
    Ok(())
}

#[test]
fn x86_pure_and_entropy_site_axioms_enforce_conditional_and_abstract() -> Result<(), String> {
    use ir_sat::{
        receipt::{Axiom, Coupling, EntropySource, EntropyStatus, PremiseId, PureSymbol, SymbolId},
        spec::axioms::{AxiomVerdict, SiteAxiom, SiteAxiomPlan, exact_with_axioms},
    };
    use ir_core::ast::BlockId;
    use ir_core::provenance::Address;
    use std::sync::Arc;

    // Pure opaque function: calling `mix(rdi)` equals `spec`? No, spec returns 0,
    // so an opaque pure call `mix(rdi)` with `ret == mix(rdi)` is refuted as AbstractCountermodel
    // (since no concrete body is provided), while `compare_with_axioms` of identical callers
    // using the same pure UF is proved Conditional!
    let pure_sym = PureSymbol {
        id: SymbolId::new(42, 1),
        arguments: Box::new([Width::B64]),
        results: Box::new([Width::B64]),
    };
    let pure_ax = Axiom::Pure(pure_sym);
    let pure_id = PremiseId::declaration(&pure_ax);
    let caller = parse("fn @caller() -> () {
        entry:
            call 0:bv32, 0x1000:bv64, cont
        cont:
            ret
    }")?;
    let mut plan = SiteAxiomPlan::default();
    plan.premises.insert(pure_id, pure_ax);
    plan.sites.insert(
        (None, BlockId(0)),
        SiteAxiom::Pure {
            premise: pure_id,
            site: Address { context: ir_core::ast::ContextId(0), pc: 0x2000 },
            arg_regs: Box::new([RegId(0)]),
            result_regs: Box::new([RegId(1)]),
            preserved: Box::new([RegId(0)]),
            stack_pointer: None,
            stack_adjust: 0,
        },
    );
    let plan = Arc::new(plan);
    let contract = Contract {
        registers: [
            (RegId(0), WordInit::Full(Width::B64)),
            (RegId(1), WordInit::Full(Width::B64)),
        ].into(),
        outputs: vec![(Output::Register(RegId(1)), Output::Register(RegId(1)))],
        site_axioms: Some(Arc::clone(&plan)),
        ..Contract::default()
    };
    let eq = ir_sat::spec::axioms::compare_with_axioms(&caller, &caller, &contract, Some(Arc::clone(&plan)), Default::default())?;
    match eq {
        AxiomVerdict::ProvedConditional { premises, .. } => assert!(premises.contains(&pure_id)),
        other @ (AxiomVerdict::ReplayedCounterexample(_)
        | AxiomVerdict::AbstractCountermodel { .. }) => {
            return Err(format!("expected ProvedConditional, got {other:?}"));
        }
    }

    // Independent entropy: two draws from the same caller on left vs right must NOT prove equal!
    let ent_src = EntropySource {
        id: SymbolId::new(42, 2),
        width: Width::B64,
        coupling: Coupling::Independent,
        status: EntropyStatus::AlwaysValue,
    };
    let ent_ax = Axiom::Entropy(ent_src);
    let ent_id = PremiseId::declaration(&ent_ax);
    let mut ent_plan = SiteAxiomPlan::default();
    ent_plan.premises.insert(ent_id, ent_ax);
    ent_plan.sites.insert(
        (None, BlockId(0)),
        SiteAxiom::Entropy {
            premise: ent_id,
            site: Address { context: ir_core::ast::ContextId(0), pc: 0x3000 },
            result_reg: RegId(1),
            preserved: Box::new([]),
            stack_pointer: None,
            stack_adjust: 0,
        },
    );
    let ent_plan = Arc::new(ent_plan);
    let ent_contract = Contract {
        registers: [(RegId(1), WordInit::Full(Width::B64))].into(),
        outputs: vec![(Output::Register(RegId(1)), Output::Register(RegId(1)))],
        site_axioms: Some(Arc::clone(&ent_plan)),
        ..Contract::default()
    };
    let paired = |contract: &Contract| ir_sat::spec::axioms::compare_with_axioms(
        &caller, &caller, contract, contract.site_axioms.clone(), Default::default(),
    );
    assert!(matches!(paired(&ent_contract)?, AxiomVerdict::AbstractCountermodel { .. }));
    let mut changed = ent_contract.clone();
    let plan = Arc::make_mut(changed.site_axioms.as_mut().expect("plan"));
    let Axiom::Entropy(e) = plan.premises.get_mut(&ent_id).expect("entropy") else { unreachable!() };
    e.coupling = Coupling::SharedChannel(ir_sat::receipt::ChannelId(7));
    assert!(paired(&changed).is_err(), "changing coupling requires a new premise");
    let plan = Arc::make_mut(changed.site_axioms.as_mut().expect("plan"));
    let shared = plan.premises.remove(&ent_id).expect("entropy");
    let id = PremiseId::declaration(&shared);
    plan.premises.insert(id, shared);
    let SiteAxiom::Entropy { premise, .. } = plan.sites.get_mut(&(None, BlockId(0))).expect("site") else { unreachable!() };
    *premise = id;
    assert!(matches!(paired(&changed)?, AxiomVerdict::ProvedConditional { premises, .. } if premises.contains(&id)));
    let spec_zero = parse("fn @zero() -> () { entry: write_reg[1, bv64] 0:bv64\n ret }")?;
    match exact_with_axioms(&caller, &spec_zero, &ent_contract, Default::default())? {
        AxiomVerdict::AbstractCountermodel { reasons, .. } => {
            assert!(reasons.contains(&ir_sat::receipt::AbstractReason::Entropy));
        }
        other @ (AxiomVerdict::ProvedConditional { .. }
        | AxiomVerdict::ReplayedCounterexample(_)) => {
            return Err(format!("expected AbstractCountermodel(Entropy), got {other:?}"));
        }
    }
    Ok(())
}

#[test]
fn callee_replay_requires_checked_stack_recovery_even_without_undefined_flags() -> Result<(), String> {
    use ir_sat::{receipt::{Axiom, PremiseId, PureSymbol, SymbolId},
        spec::axioms::{AxiomVerdict, SiteAxiom, SiteAxiomPlan, exact_with_axioms}};
    use std::sync::Arc;
    let caller = parse("fn @caller() -> () {
        entry: call 0:bv32, 0x1000:bv64, cont
        cont: ret
    }")?;
    let spec = parse("fn @zero() -> bv64 { entry: ret 0:bv64 }")?;
    let ax = Axiom::Pure(PureSymbol { id: SymbolId::new(1, 2), arguments: Box::new([]), results: Box::new([Width::B64]) });
    let premise = PremiseId::declaration(&ax);
    let target = arch_common::MachineTarget::X86_SYSV;
    let resume = target.pc(ContextId(0), 0x2000).expect("resume");
    let boundary = target.return_boundary(resume).expect("boundary");
    let sp = target.abi().stack_pointer;
    let key = (None, BlockId(0));
    let mut plan = SiteAxiomPlan::default();
    plan.premises.insert(premise, ax);
    plan.sites.insert(key, SiteAxiom::Pure { premise, site: Address { context: ContextId(0), pc: 0x1ffb },
        arg_regs: Box::new([]), result_regs: Box::new([RegId(0)]), preserved: Box::new([]),
        stack_pointer: Some(sp), stack_adjust: 8 });
    plan.call_resumes.insert(key, (resume.address(), boundary));
    for (before, after, witnessed) in [(0x3000, 0x3008, true), (0x3000, 0x3000, false), (u64::MAX - 7, 0, false)] {
        let callee = parse(&format!("fn @callee() -> () {{
            entry: write_reg[0, bv64] 1:bv64
            write_reg[4, bv64] {after}:bv64
            indirect_jump 0:bv32, 0x2000:bv64
        }}"))?;
        plan.callee_bodies.insert(Address { context: ContextId(0), pc: 0x1000 }, Arc::new(callee));
        let contract = Contract { registers: [(RegId(0), WordInit::Fixed(Bits::from_u64(Width::B64, 0))),
            (sp, WordInit::Fixed(Bits::from_u64(Width::B64, before)))].into(),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            site_axioms: Some(Arc::new(plan.clone())), ..Default::default() };
        let verdict = exact_with_axioms(&caller, &spec, &contract, Default::default())?;
        assert_eq!(matches!(verdict, AxiomVerdict::ReplayedCounterexample(_)), witnessed, "{verdict:?}");
    }
    Ok(())
}

#[test]
fn conditional_dispatch_restricts_symbolic_target_and_catches_faulty() -> Result<(), String> {
    use ir_sat::receipt::{Axiom, DispatchRestriction, PremiseId, SymbolId};
    use ir_sat::spec::axioms::{AxiomVerdict, SiteAxiom, SiteAxiomPlan, exact_with_axioms};
    use ir_core::ast::{BlockId, ContextId};
    use ir_core::provenance::Address;
    use std::sync::Arc;

    // Caller invokes an unconstrained indirect target in r0 and returns r1.
    let caller = parse("fn @dispatch() -> () {
        entry:
            %t: bv64 = read_reg[0, bv64]
            call 0:bv32, %t, cont
        cont:
            ret
    }")?;
    let safe_a = Arc::new(parse("fn @safe_a() -> () {
        entry:
            write_reg[1, bv64] 1:bv64
            indirect_jump 0:bv32, 0x2000:bv64
    }")?);
    let safe_b = Arc::new(parse("fn @safe_b() -> () {
        entry:
            write_reg[1, bv64] 1:bv64
            indirect_jump 0:bv32, 0x2000:bv64
    }")?);
    let faulty = Arc::new(parse("fn @faulty() -> () {
        entry:
            write_reg[1, bv64] 9:bv64
            indirect_jump 0:bv32, 0x2000:bv64
    }")?);
    let spec_one = parse("fn @one() -> bv64 { entry: ret 1:bv64 }")?;

    let build_contract = |targets: Vec<(Address, Arc<Function>)>, id_num: u64| {
        let mut target_addrs: Vec<Address> = targets.iter().map(|(a, _)| *a).collect();
        target_addrs.sort_unstable();
        target_addrs.dedup();
        let site = Address { context: ContextId(0), pc: 0x1ff0 };
        let ax = Axiom::ConditionalDispatch(DispatchRestriction {
            id: SymbolId::new(1000, id_num),
            site,
            targets: target_addrs.into_boxed_slice(),
        });
        let premise = PremiseId::declaration(&ax);
        let mut plan = SiteAxiomPlan::default();
        plan.premises.insert(premise, ax);
        plan.sites.insert(
            (None, BlockId(0)),
            SiteAxiom::ConditionalDispatch {
                premise,
                site,
                resume: Address { context: ContextId(0), pc: 0x2000 },
                targets: targets.into_boxed_slice(),
                stack_pointer: None,
                stack_adjust: 0,
            },
        );
        let contract = Contract {
            registers: [
                (RegId(0), WordInit::Full(Width::B64)),
                (RegId(1), WordInit::Full(Width::B64)),
            ].into(),
            outputs: vec![(Output::Register(RegId(1)), Output::Return(0))],
            site_axioms: Some(Arc::new(plan)),
            ..Contract::default()
        };
        (contract, premise)
    };

    let addr_a = Address { context: ContextId(0), pc: 0x3000 };
    let addr_b = Address { context: ContextId(0), pc: 0x3010 };
    let addr_bad = Address { context: ContextId(0), pc: 0x3020 };

    // Restricted to {safe_a, safe_b} over symbolic r0: must prove Conditional!
    let (safe_contract, safe_premise) = build_contract(vec![(addr_a, safe_a.clone()), (addr_b, safe_b)], 1);
    match exact_with_axioms(&caller, &spec_one, &safe_contract, Default::default())? {
        AxiomVerdict::ProvedConditional { premises, .. } => assert!(premises.contains(&safe_premise)),
        other @ (AxiomVerdict::ReplayedCounterexample(_)
        | AxiomVerdict::AbstractCountermodel { .. }) => {
            return Err(format!("expected ProvedConditional for safe dispatch, got {other:?}"));
        }
    }

    // Adding faulty target {safe_a, faulty}: must report witness dispatching to addr_bad!
    let (bad_contract, _) = build_contract(vec![(addr_a, safe_a), (addr_bad, faulty)], 2);
    match exact_with_axioms(&caller, &spec_one, &bad_contract, Default::default())? {
        AxiomVerdict::AbstractCountermodel { dispatched_target, .. } => {
            assert_eq!(dispatched_target, Some(addr_bad));
        }
        other @ (AxiomVerdict::ProvedConditional { .. }
        | AxiomVerdict::ReplayedCounterexample(_)) => {
            return Err(format!("expected AbstractCountermodel dispatching to faulty target, got {other:?}"));
        }
    }
    Ok(())
}

#[test]
fn conditional_dispatch_rejects_mismatched_declaration_site_and_targets() -> Result<(), String> {
    use std::sync::Arc;
    use ir_core::provenance::Address;
    use ir_sat::receipt::{Axiom, DispatchRestriction, PremiseId, SymbolId};
    use ir_sat::spec::{SiteAxiom, SiteAxiomPlan, axioms::exact_with_axioms};

    let caller = parse("fn @caller() -> () {
        entry:
            %t:bv64 = read_reg[0, bv64]
            call 0:bv32, %t, cont
        cont:
            ret
    }")?;
    let callee = Arc::new(parse("fn @c() -> () {
        entry:
            write_reg[1, bv64] 1:bv64
            indirect_jump 0:bv32, 0x2000:bv64
    }")?);
    let spec = parse("fn @one() -> bv64 { entry: ret 1:bv64 }")?;
    let site_a = Address { context: ContextId(0), pc: 0x1ff0 };
    let site_b = Address { context: ContextId(0), pc: 0x1ff4 };
    let target_a = Address { context: ContextId(0), pc: 0x3000 };
    let target_b = Address { context: ContextId(0), pc: 0x3100 };

    let ax = Axiom::ConditionalDispatch(DispatchRestriction {
        id: SymbolId::new(1001, 1),
        site: site_a,
        targets: Box::new([target_a]),
    });
    let premise = PremiseId::declaration(&ax);
    let mut plan = SiteAxiomPlan::default();
    plan.premises.insert(premise, ax);
    plan.sites.insert(
        (None, BlockId(0)),
        SiteAxiom::ConditionalDispatch {
            premise,
            site: site_b,
            resume: Address { context: ContextId(0), pc: 0x2000 },
            targets: Box::new([(target_a, Arc::clone(&callee))]),
            stack_pointer: None,
            stack_adjust: 0,
        },
    );
    let contract = Contract {
        registers: [
            (RegId(0), WordInit::Full(Width::B64)),
            (RegId(1), WordInit::Full(Width::B64)),
        ].into(),
        outputs: vec![(Output::Register(RegId(1)), Output::Return(0))],
        site_axioms: Some(Arc::new(plan)),
        ..Contract::default()
    };
    let err = exact_with_axioms(&caller, &spec, &contract, Default::default()).expect_err("must reject site mismatch");
    assert!(err.contains("site"), "unexpected error: {err}");

    let ax2 = Axiom::ConditionalDispatch(DispatchRestriction {
        id: SymbolId::new(1001, 2),
        site: site_a,
        targets: Box::new([target_a]),
    });
    let premise2 = PremiseId::declaration(&ax2);
    let mut plan2 = SiteAxiomPlan::default();
    plan2.premises.insert(premise2, ax2);
    plan2.sites.insert(
        (None, BlockId(0)),
        SiteAxiom::ConditionalDispatch {
            premise: premise2,
            site: site_a,
            resume: Address { context: ContextId(0), pc: 0x2000 },
            targets: Box::new([(target_b, callee)]),
            stack_pointer: None,
            stack_adjust: 0,
        },
    );
    let contract2 = Contract { site_axioms: Some(Arc::new(plan2)), ..contract };
    let err2 = exact_with_axioms(&caller, &spec, &contract2, Default::default()).expect_err("must reject target mismatch");
    assert!(err2.contains("target"), "unexpected error: {err2}");
    Ok(())
}

/// Mutant #8: GBA unaligned word store at `0x0200_0003` aligns down to
/// `0x0200_0000`, touching the preceding physical byte outside `[0x0200_0003, 0x0200_0007)`.
#[test]
fn mutant_08_gba_unaligned_word_store_touches_preceding_protected_byte() -> Result<(), String> {
    let binary = parse(
        "fn @unaligned() -> () {
            entry:
                write_mem[bv32, le, align=1] 0x02000003:bv32, 0x11223344:bv32
                ret
        }",
    )?;
    let spec = parse("fn @noop() -> () { entry: ret }")?;
    let mut c = Contract {
        binary_bus: Bus::Gba,
        spec_bus: Bus::Flat,
        regions: vec![
            Region::absolute(0x0200_0003, vec![Byte::ANY; 4], RegionKind::Ram)?,
        ],
        outputs: vec![(
            Output::Memory(MemoryWord {
                span: ir_sat::spec::ByteSpan::absolute(0x0200_0003, 1)?,
                endian: Endian::Little,
            }),
            Output::Memory(MemoryWord {
                span: ir_sat::spec::ByteSpan::absolute(0x0200_0003, 1)?,
                endian: Endian::Little,
            }),
        )],
        ..Contract::default()
    };
    // Without the preceding bytes [0x0200_0000..0x0200_0003), the aligned-down
    // store at 0x0200_0000 MUST fail (never prove vacuously green!).
    let unmapped = exact(&binary, &spec, &c, Default::default());
    assert!(
        matches!(unmapped, Err(ref e) if e.contains("unmapped access at 0x2000000")),
        "GBA unaligned store touching unmapped preceding byte must fail at 0x0200_0000, got {unmapped:?}"
    );
    // Even if the preceding byte IS mapped (e.g. a protected byte initialized to 0xaa),
    // the store at 0x0200_0003 corrupts byte 0x0200_0000 with low byte 0x44!
    c.regions = vec![Region::absolute(0x0200_0000, vec![Byte::fixed(0xaa), Byte::ANY, Byte::ANY, Byte::ANY], RegionKind::Ram)?];
    c.outputs = vec![(
        Output::Memory(MemoryWord {
            span: ir_sat::spec::ByteSpan::absolute(0x0200_0000, 1)?,
            endian: Endian::Little,
        }),
        Output::Memory(MemoryWord {
            span: ir_sat::spec::ByteSpan::absolute(0x0200_0000, 1)?,
            endian: Endian::Little,
        }),
    )];
    let verdict = exact(&binary, &spec, &c, Default::default())?;
    let Verdict::Counterexample(w) = verdict else {
        panic!("GBA unaligned store must corrupt aligned-down byte 0x0200_0000, got {verdict:?}");
    };
    assert_eq!(w.binary_outputs.outputs[0].low_u64(), 0x44);
    assert_eq!(w.spec_outputs.outputs[0].low_u64(), 0xaa);
    Ok(())
}
