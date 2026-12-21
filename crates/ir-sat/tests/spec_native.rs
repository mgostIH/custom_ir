use std::collections::BTreeMap;

use ir_core::{
    ast::{Access, Bits, ContextId, Endian, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Case, Contract, Counterexample, DifferentialOptions, MemoryWord,
    Output, Region, RegionKind, Source, Store, Verdict, WordInit, differential, replay,
};

fn options(cases: usize) -> DifferentialOptions {
    DifferentialOptions { cases, seed: 0x1234, block_budget: 128 }
}

fn region(base: u64, bytes: Vec<Byte>, kind: RegionKind) -> Region {
    Region::absolute(base, bytes, kind).expect("valid region")
}

fn returned() -> (Output, Output) {
    (Output::Return(0), Output::Return(0))
}

fn bits(width: Width, value: u64) -> Bits {
    Bits::from_u64(width, value)
}

fn counterexample(verdict: Verdict) -> Box<Counterexample> {
    match verdict {
        Verdict::Counterexample(example) => example,
        other @ (Verdict::DifferentialPassed { .. }
        | Verdict::ProvedEquivalent { .. }
        | Verdict::ProvedPartial { .. }
        | Verdict::InvariantFailed(_)) => {
            panic!("expected a counterexample, got {other:?}")
        }
    }
}

const BINARY_CHECKSUM: &str = "
fn @binary() -> bv16 {
  entry:
    %p: bv32 = read_reg[0, bv32]
    %size: bv16 = read_reg[1, bv16]
    %saved: bv32 = read_reg[4, bv32]
    write_mem[bv32, le, align=1] 0x03000000:bv32, %saved
    write_reg[4, bv32] 0:bv32
    %n: bv16 = lshr %size, 2:bv16
    jump check(%p, %n, 0:bv32)
  check(%ptr: bv32, %left: bv16, %sum: bv32):
    %done: bv1 = eq %left, 0:bv16
    br_if %done, fold, body
  body:
    %word: bv32 = read_mem[bv32, le, align=1] %ptr
    %next: bv32 = add %sum, %word
    %advance: bv32 = add %ptr, 4:bv32
    %dec: bv16 = sub %left, 1:bv16
    jump check(%advance, %dec, %next)
  fold:
    %restore: bv32 = read_mem[bv32, le, align=1] 0x03000000:bv32
    write_reg[4, bv32] %restore
    %hi: bv32 = lshr %sum, 16:bv32
    %fold: bv32 = add %sum, %hi
    %out: bv16 = trunc[bv16] %fold
    ret %out
}";

const SPEC_CHECKSUM: &str = "
fn @spec(%p: bv32, %size: bv16) -> bv16 {
  entry:
    %base: bv32 = and %p, 0xfffffffc:bv32
    %n: bv16 = lshr %size, 2:bv16
    jump loop(%base, %n, 0:bv32)
  loop(%ptr: bv32, %left: bv16, %sum: bv32):
    %done: bv1 = eq %left, 0:bv16
    br_if %done, fold, body
  body:
    %word: bv32 = read_mem[bv32, le, align=1] %ptr
    %next: bv32 = add %sum, %word
    %advance: bv32 = add %ptr, 4:bv32
    %dec: bv16 = sub %left, 1:bv16
    jump loop(%advance, %dec, %next)
  fold:
    %lo: bv16 = trunc[bv16] %sum
    %hi: bv16 = extract[16, bv16] %sum
    %out: bv16 = add %lo, %hi
    ret %out
}";

fn checksum_contract() -> Contract {
    Contract {
        registers: BTreeMap::from([
            (RegId(0), WordInit::range(Bits::from_u64(Width::B32, 0x0200_0000), Bits::from_u64(Width::B32, 0x0200_0001)).expect("valid range")),
            (RegId(1), WordInit::range(Bits::from_u64(Width::B16, 0), Bits::from_u64(Width::B16, 8)).expect("valid range")),
            (RegId(4), WordInit::Full(Width::B32)),
        ]),
        regions: vec![
            region(0x0200_0000, vec![Byte::ANY; 12], RegionKind::Ram),
            region(0x0300_0000, vec![Byte::ANY; 4], RegionKind::Ram),
        ],
        binary_bus: Bus::Gba,
        spec_args: vec![Source::Register(RegId(0)), Source::Register(RegId(1))],
        outputs: vec![returned()],
        preserved: vec![RegId(4)],
        ..Contract::default()
    }
}

#[test]
fn looping_checksum_wraps_and_odd_gba_pointers_replay() -> Result<(), String> {
    let binary = parse(BINARY_CHECKSUM)?;
    let spec = parse(SPEC_CHECKSUM)?;
    let c = checksum_contract();
    assert!(matches!(differential(&binary, &spec, &c, options(96))?, Verdict::DifferentialPassed { cases: 96, .. }));

    let no_wrap = parse(&SPEC_CHECKSUM.replace(
        "%next: bv32 = add %sum, %word",
        "%wrapped: bv32 = add %sum, %word\n    %carry: bv1 = ult %wrapped, %sum\n    %next: bv32 = select %carry, 0xffffffff:bv32, %wrapped",
    ))?;
    let wrapping = counterexample(differential(&binary, &no_wrap, &c, options(96))?);
    assert_eq!(wrapping.case, Some(1));
    assert_eq!(wrapping.binary_outputs.outputs, [bits(Width::B16, 0xfffd)]);
    assert_eq!(wrapping.spec_outputs.outputs, [bits(Width::B16, 0xfffe)]);
    assert_eq!(replay(&binary, &no_wrap, &c, &wrapping.inputs, 128)?, (wrapping.binary_outputs, wrapping.spec_outputs));

    let odd = parse(&SPEC_CHECKSUM.replace("jump loop(%base,", "jump loop(%p,"))?;
    let odd_case = counterexample(differential(&binary, &odd, &c, options(96))?);
    let again = counterexample(differential(&binary, &odd, &c, options(96))?);
    assert_eq!(odd_case.inputs, again.inputs);
    assert_eq!(odd_case.case, again.case);
    assert_eq!(odd_case.inputs.registers[&RegId(0)].low_u64(), 0x0200_0001);
    assert_eq!(replay(&binary, &odd, &c, &odd_case.inputs, 128)?, (odd_case.binary_outputs, odd_case.spec_outputs));
    Ok(())
}

#[test]
fn ordered_stores_keep_logical_address_and_never_hit_a_window() -> Result<(), String> {
    let source = "
fn @touch() -> (bv32, bv16) {
  entry:
    write_mem[bv32, le, align=1] 0x02000100:bv32, 0x44332211:bv32
    %unaligned: bv32 = read_mem[bv32, le, align=1] 0x02000101:bv32
    write_mem[bv16, le, align=1] 0x02000201:bv32, 0x1234:bv16
    write_mem[bv8, le, align=1] 0x04000300:bv32, 7:bv8
    write_mem[bv16, le, align=1] 0x02000200:bv32, 0x5678:bv16
    %observed: bv16 = read_mem[bv16, le, align=1] 0x02000201:bv32
    ret %unaligned, %observed
}";
    let binary = parse(source)?;
    let spec = parse(&source.replace("0x04000300:bv32, 7:bv8", "0x04000300:bv32, 8:bv8"))?;
    let c = Contract {
        regions: vec![
            region(0x0200_0100, vec![Byte::fixed(0); 4], RegionKind::Ram),
            region(0x0200_0200, vec![Byte::fixed(0); 2], RegionKind::ObservedRam),
            region(0x0400_0300, vec![Byte::fixed(0)], RegionKind::MmioWrite),
        ],
        binary_bus: Bus::Gba,
        spec_bus: Bus::Gba,
        outputs: vec![returned(), (Output::Return(1), Output::Return(1))],
        ..Contract::default()
    };
    let witness = counterexample(differential(&binary, &spec, &c, options(1))?);
    let obs = &witness.binary_outputs;
    assert_eq!(obs.outputs, [bits(Width::B32, 0x4433_2211), bits(Width::B16, 0x5678)]);
    assert_eq!(obs.outputs, witness.spec_outputs.outputs);
    let half = Access { width: Width::B16, endian: Endian::Little, align: 1 };
    let byte = Access { width: Width::B8, ..half };
    assert_eq!(obs.stores, [
        Store { address: 0x0200_0201, access: half, value: bits(Width::B16, 0x1234) },
        Store { address: 0x0400_0300, access: byte, value: bits(Width::B8, 7) },
        Store { address: 0x0200_0200, access: half, value: bits(Width::B16, 0x5678) },
    ]);
    assert_eq!(replay(&binary, &spec, &c, &witness.inputs, 1)?, (witness.binary_outputs, witness.spec_outputs));
    Ok(())
}

#[test]
fn flat_byte_order_raw_arguments_and_private_memory_are_independent() -> Result<(), String> {
    let binary = parse("
fn @store(%input: bv16) -> () {
  entry:
    write_mem[bv64, be, align=1] 0x101:bv32, 0x1122334455667788:bv64
    write_reg[2, bv16] %input
    indirect_jump 1:bv32, 42:bv64
}")?;
    let spec = parse("
fn @raw(%input: bv16) -> (bv64, bv16, bv16) {
  entry:
    %before: bv16 = read_mem[bv16, le, align=1] 0x101:bv32
    %saved: bv16 = read_reg[2, bv16]
    ret 0x1122334455667788:bv64, %saved, %before
}")?;
    let c = Contract {
        registers: BTreeMap::from([(RegId(2), WordInit::Fixed(bits(Width::B16, 0x23a1)))]),
        regions: vec![region(0x100, [0, 0xa1, 0x23, 0, 0, 0, 0, 0, 0].map(Byte::fixed).to_vec(), RegionKind::Ram)],
        binary_exit: BinaryExit::Indirect(Address { context: ContextId(1), pc: 42 }),
        binary_args: vec![Source::Memory(MemoryWord::absolute(0x101, Width::B16, Endian::Little).expect("valid word"))],
        spec_args: vec![Source::Constant(bits(Width::B16, 0))],
        outputs: vec![
            (Output::Memory(MemoryWord::absolute(0x101, Width::B64, Endian::Big).expect("valid word")), Output::Return(0)),
            (Output::Register(RegId(2)), Output::Return(1)),
            (Output::Register(RegId(2)), Output::Return(2)),
        ],
        preserved: vec![RegId(2)],
        ..Contract::default()
    };
    assert!(matches!(differential(&binary, &spec, &c, options(4))?, Verdict::DifferentialPassed { cases: 4, .. }));
    let wrong = Contract { binary_exit: BinaryExit::Indirect(Address { context: ContextId(2), pc: 42 }), ..c };
    assert!(differential(&binary, &spec, &wrong, options(1)).is_err_and(|e| e.contains("wrong exit")));
    Ok(())
}

#[test]
fn rejects_unsupported_gba_access_before_inline_and_faults_never_pass() -> Result<(), String> {
    let c = Contract {
        regions: vec![region(0x0200_0100, vec![Byte::fixed(0); 8], RegionKind::Ram)],
        binary_bus: Bus::Gba,
        spec_bus: Bus::Gba,
        outputs: vec![returned()],
        ..Contract::default()
    };
    let case = Case { registers: BTreeMap::new(), memory: vec![vec![0; 8]] };
    for (width, endian, align, addr, message) in [
        (32, "be", 1, 0x0200_0100, "unsupported GBA"),
        (64, "le", 1, 0x0200_0100, "unsupported GBA"),
        (32, "le", 8, 0x0200_0100, "unsupported GBA"),
        (32, "le", 4, 0x0200_0101, "alignment precondition"),
        (32, "le", 1, 0x0200_0108, "unmapped access"),
    ] {
        let f = parse(&format!("fn @bad() -> bv{width} {{ entry:\n %v: bv{width} = read_mem[bv{width}, {endian}, align={align}] {addr}:bv32\n ret %v\n}}"))?;
        assert!(differential(&f, &f, &c, options(8)).is_err_and(|e| e.contains(message)));
        assert!(replay(&f, &f, &c, &case, 1).is_err_and(|e| e.contains(message)));
    }
    let readonly = Contract { regions: vec![region(0x0200_0100, vec![Byte::fixed(0); 8], RegionKind::ReadOnly)], ..c.clone() };
    let write = parse("fn @write() -> bv8 { entry:\n write_mem[bv8, le, align=1] 0x02000100:bv32, 1:bv8\n ret 0:bv8\n}")?;
    assert!(differential(&write, &write, &readonly, options(2)).is_err_and(|e| e.contains("read-only")));
    let mmio = Contract { regions: vec![region(0x0400_0100, vec![Byte::fixed(0); 8], RegionKind::MmioWrite)], ..c.clone() };
    let read = parse("fn @read() -> bv8 { entry:\n %v: bv8 = read_mem[bv8, le, align=1] 0x04000100:bv32\n ret %v\n}")?;
    assert!(differential(&read, &read, &mmio, options(2)).is_err_and(|e| e.contains("write-only MMIO")));

    let register = parse("fn @register() -> bv8 { entry:\n %v: bv8 = read_reg[9, bv8]\n ret %v\n}")?;
    assert!(differential(&register, &register, &c, options(2)).is_err_and(|e| e.contains("undefined")));
    let wrong_width = Contract { registers: BTreeMap::from([(RegId(9), WordInit::Fixed(bits(Width::B16, 0)))]), ..c.clone() };
    assert!(differential(&register, &register, &wrong_width, options(2)).is_err_and(|e| e.contains("inconsistent width")));
    let trap = parse("fn @trap() -> bv8 { entry:\n trap[7]\n ret 0:bv8\n}")?;
    assert!(differential(&trap, &trap, &c, options(2)).is_err_and(|e| e.contains("trap")));
    let spin = parse("fn @spin() -> bv8 { entry:\n jump loop\n loop:\n jump loop\n}")?;
    assert!(differential(&spin, &spin, &c, options(2)).is_err_and(|e| e.contains("budget exhausted")));
    assert!(replay(&spin, &spin, &c, &case, 3).is_err_and(|e| e.contains("budget exhausted")));
    let bad_case = Case { memory: vec![vec![1; 8]], ..case };
    assert!(replay(&read, &read, &c, &bad_case, 1).is_err_and(|e| e.contains("invalid initial bytes")));
    Ok(())
}

#[test]
fn unreachable_unsupported_access_disables_windows_instead_of_failing() -> Result<(), String> {
    let source = "
fn @guarded() -> bv32 {
  entry:
    %mode: bv8 = read_reg[9, bv8]
    %wide: bv1 = eq %mode, 1:bv8
    br_if %wide, bad, good
  bad:
    %v: bv64 = read_mem[bv64, be, align=1] 0x02000100:bv32
    %t: bv32 = trunc[bv32] %v
    ret %t
  good:
    %w: bv32 = read_mem[bv32, le, align=1] 0x02000104:bv32
    ret %w
}";
    let f = parse(source)?;
    let c = Contract {
        registers: BTreeMap::from([(RegId(9), WordInit::Fixed(bits(Width::B8, 0)))]),
        regions: vec![region(0x0200_0100, vec![Byte::ANY; 8], RegionKind::Ram)],
        binary_bus: Bus::Gba,
        spec_bus: Bus::Gba,
        outputs: vec![returned()],
        ..Contract::default()
    };
    assert!(matches!(differential(&f, &f, &c, options(8))?, Verdict::DifferentialPassed { cases: 8, .. }));
    // Reaching the op still fails through the exact slow-path bus.
    let reached = Contract { registers: BTreeMap::from([(RegId(9), WordInit::Fixed(bits(Width::B8, 1)))]), ..c };
    assert!(differential(&f, &f, &reached, options(1)).is_err_and(|e| e.contains("unsupported GBA")));
    Ok(())
}

#[test]
fn register_written_only_by_binary_does_not_initialize_spec() -> Result<(), String> {
    let binary = parse("fn @write() -> bv8 { entry:\n write_reg[9, bv8] 1:bv8\n ret 1:bv8\n}")?;
    let spec = parse("fn @read() -> bv8 { entry:\n %v: bv8 = read_reg[9, bv8]\n ret %v\n}")?;
    let c = Contract { outputs: vec![returned()], ..Contract::default() };
    assert!(differential(&binary, &spec, &c, options(1)).is_err_and(|e| e.contains("spec case 0: undefined")));
    Ok(())
}
