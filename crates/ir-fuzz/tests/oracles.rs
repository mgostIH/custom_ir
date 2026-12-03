//! Cross-check five independent implementations of the IR semantics on the same
//! generated functions and concrete inputs:
//!
//! 1. `ir-eval`, the reference interpreter;
//! 2. the Cranelift JIT, both through host callbacks and with a fast memory window;
//! 3. the SAT bit-blaster (`ir_sat::spec::exact` proves `f(x) == y` for the
//!    interpreter's outputs, final registers and memory);
//! 4. the SMT-LIB2 exporter, solved by Z3 (concretely for event-free acyclic
//!    functions; as `f == canonicalize(f)` translation validation otherwise);
//! 5. the Lean 4 operational semantics (`CustomIR.runFunction`, checked by the
//!    kernel with `decide`).
//!
//! The default test runs oracles 1-3 plus SMT-LIB2 emission offline. The ignored
//! deep test adds Z3 and Lean; configure it with `IR_FUZZ_SEED` and `IR_FUZZ_CASES`.
//! Every mismatch reports the seed, case index and printed IR.

use std::{
    cell::Cell,
    collections::{BTreeMap, HashMap},
    fmt::Write as _,
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
};

use ir_core::{
    ast::{Access, Bits, Block, Endian, Function, Inst, Op, Operand, RegId, Term, Width},
    smt,
};
use ir_cranelift::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Native};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use ir_fuzz::{Case, FAST_BASE, Input, REGION_LEN, REGISTERS, SLOW_BASE, Shape, generate};
use ir_sat::spec::{
    Byte, Contract, ExactLimits, MemoryWord, Output, Region, RegionKind, Source, Verdict, WordInit,
    exact,
};

const OFFLINE_SEED: u64 = 0x5eed_0ff1;
const OFFLINE_CASES: usize = 96;
const DEEP_SEED: u64 = 0xdee9_5eed;
const DEEP_CASES: usize = 128;
const EVAL_FUEL: usize = 1 << 16;
const BLOCK_BUDGET: u64 = 4096;
const LEAN_FUEL: usize = 4096;
const MAX_CALLS: usize = 4;

/// Two byte windows and a register bank, with the replay host's exact checks.
struct Host<'m> {
    regs: BTreeMap<RegId, Bits>,
    fast: &'m [Cell<u8>],
    slow: &'m [Cell<u8>],
    windows: Vec<FastRegion<'m>>,
}

impl Host<'_> {
    fn cells(&self, address: u64, access: Access) -> Result<&[Cell<u8>], String> {
        if !access.width.bits().is_multiple_of(8) {
            return Err("access width is not whole bytes".into());
        }
        if !access.align.is_power_of_two() || !address.is_multiple_of(u64::from(access.align)) {
            return Err(format!("misaligned access at {address:#x}"));
        }
        let len = usize::from(access.width.bits() / 8);
        [(FAST_BASE, self.fast), (SLOW_BASE, self.slow)]
            .into_iter()
            .find_map(|(base, cells)| {
                let start = usize::try_from(address.checked_sub(base)?).ok()?;
                cells.get(start..start.checked_add(len)?)
            })
            .ok_or_else(|| format!("unmapped access at {address:#x}"))
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => self
                .regs
                .get(&id)
                .filter(|value| value.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("undefined or wrong-width register {}", id.0)),
            Event::WriteReg(id, value) => {
                self.regs.insert(id, value.clone());
                Ok(None)
            }
            Event::ReadMem(address, access) => {
                let bytes: Vec<u8> = self.cells(address, access)?.iter().map(Cell::get).collect();
                Ok(Some(match access.endian {
                    Endian::Little => Bits::from_le_bytes(access.width, &bytes),
                    Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                }))
            }
            Event::WriteMem(address, access, value) => {
                if value.width() != access.width {
                    return Err("incorrect store width".into());
                }
                let mut bytes = value.to_le_bytes();
                if access.endian == Endian::Big {
                    bytes.reverse();
                }
                for (cell, byte) in self.cells(address, access)?.iter().zip(bytes) {
                    cell.set(byte);
                }
                Ok(None)
            }
            Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!("unexpected event {event:?}")),
        }
    }
}

impl<'m> FastMemoryEnv<'m> for Host<'m> {
    fn fast_regions(&self) -> &[FastRegion<'m>] {
        &self.windows
    }
}

/// Machine state at one exit (a call suspension, a return or an indirect jump).
#[derive(Clone, Debug, Eq, PartialEq)]
struct Snapshot {
    exit: Result<Exit, String>,
    regs: BTreeMap<RegId, Bits>,
    fast: Vec<u8>,
    slow: Vec<u8>,
}

/// Run from entry through up to `MAX_CALLS` call suspensions. The "callee"
/// deterministically changes two registers before each resume.
fn drive(
    input: &Input,
    fast_window: bool,
    mut resume: impl FnMut(&mut Host<'_>) -> Result<Exit, String>,
) -> Vec<Snapshot> {
    let cells = |bytes: &[u8]| bytes.iter().copied().map(Cell::new).collect::<Vec<_>>();
    let (fast, slow) = (cells(&input.fast), cells(&input.slow));
    let windows = if fast_window {
        vec![FastRegion::writable(FAST_BASE, &fast, FastAlignment::AccessAlign)]
    } else {
        Vec::new()
    };
    let mut host = Host { regs: input.registers.clone(), fast: &fast, slow: &slow, windows };
    let mut trace = Vec::new();
    loop {
        let exit = resume(&mut host);
        let bytes = |cells: &[Cell<u8>]| cells.iter().map(Cell::get).collect();
        trace.push(Snapshot {
            exit: exit.clone(),
            regs: host.regs.clone(),
            fast: bytes(&fast),
            slow: bytes(&slow),
        });
        match exit {
            Ok(Exit::Call(address)) if trace.len() <= MAX_CALLS => {
                let n = trace.len() as u64;
                host.regs.insert(RegId(0), Bits::from_u64(Width::B32, address.pc ^ n));
                host.regs.insert(RegId(1), Bits::from_u64(Width::B8, n * 0x35));
            }
            Ok(_) | Err(_) => return trace,
        }
    }
}

fn reference(case: &Case, input: &Input) -> Vec<Snapshot> {
    let exe = Executable::new(&case.function).unwrap_or_else(|e| fail(case, input, "ir-eval", &e));
    let mut machine = exe.start(&input.args).unwrap_or_else(|e| fail(case, input, "ir-eval", &e));
    drive(input, false, |host| machine.run(host, EVAL_FUEL))
}

fn native(case: &Case, input: &Input, native: &Native<'_>, fast: bool) -> Vec<Snapshot> {
    let mut machine =
        native.start(&input.args).unwrap_or_else(|e| fail(case, input, "cranelift", &e));
    drive(input, fast, |host| {
        if fast {
            machine.run_fast(host, BLOCK_BUDGET)
        } else {
            machine.run(host, BLOCK_BUDGET)
        }
    })
}

fn fail(case: &Case, input: &Input, oracle: &str, detail: &dyn std::fmt::Debug) -> ! {
    panic!("{oracle} disagrees with ir-eval: {detail:?}\ninput: {input:?}\n{}", case.describe())
}

/// `f(x) == y` by exact bit-blasting: the binary runs on fixed inputs, registers
/// and bytes; the spec only writes the interpreter's final state and returns.
fn sat_check(case: &Case, input: &Input, expected: &Snapshot) -> Result<(), String> {
    let Ok(Exit::Return(values)) = &expected.exit else {
        return Err(format!("SAT oracle needs a returning run, got {:?}", expected.exit));
    };
    let words = |base: u64| {
        (0..REGION_LEN / 8).map(move |i| MemoryWord {
            address: base + 8 * i as u64,
            width: Width::B64,
            endian: Endian::Little,
        })
    };
    let mut outputs: Vec<(Output, Output)> =
        (0..values.len()).map(|i| (Output::Return(i), Output::Return(i))).collect();
    outputs.extend(REGISTERS.iter().map(|&(r, _)| (Output::Register(r), Output::Register(r))));
    outputs.extend(words(FAST_BASE).chain(words(SLOW_BASE)).map(|w| (Output::Memory(w), Output::Memory(w))));
    let region = |base, bytes: &[u8]| Region {
        base,
        bytes: bytes.iter().copied().map(Byte::fixed).collect(),
        kind: RegionKind::Ram,
    };
    let contract = Contract {
        registers: input.registers.iter().map(|(&r, v)| (r, WordInit::Fixed(v.clone()))).collect(),
        regions: vec![region(FAST_BASE, &input.fast), region(SLOW_BASE, &input.slow)],
        binary_args: input.args.iter().cloned().map(Source::Constant).collect(),
        outputs,
        ..Contract::default()
    };
    let mut insts: Vec<Inst> = expected
        .regs
        .iter()
        .map(|(&r, v)| Inst {
            results: Vec::new(),
            op: Op::WriteReg(r, v.width()),
            args: vec![Operand::Imm(v.clone())],
        })
        .collect();
    let store = Access { width: Width::B64, endian: Endian::Little, align: 1 };
    for (base, bytes) in [(FAST_BASE, &expected.fast), (SLOW_BASE, &expected.slow)] {
        for (i, chunk) in bytes.chunks(8).enumerate() {
            insts.push(Inst {
                results: Vec::new(),
                op: Op::WriteMem(store),
                args: vec![
                    Operand::Imm(Bits::from_u64(Width::B32, base + 8 * i as u64)),
                    Operand::Imm(Bits::from_le_bytes(Width::B64, chunk)),
                ],
            });
        }
    }
    let spec = Function {
        name: "expected".into(),
        params: Vec::new(),
        returns: case.function.returns.clone(),
        blocks: vec![Block {
            params: Vec::new(),
            insts,
            term: Term::Return(values.iter().cloned().map(Operand::Imm).collect()),
        }],
    };
    match exact(&case.function, &spec, &contract, ExactLimits::default())? {
        Verdict::ProvedEquivalent { .. } => Ok(()),
        Verdict::Counterexample(counterexample) => Err(format!("SAT counterexample: {counterexample:?}")),
        Verdict::DifferentialPassed { .. } => Err("exact check returned a differential verdict".into()),
    }
}

/// Replace function parameters by literal arguments.
fn specialize(f: &Function, args: &[Bits]) -> Function {
    let literal: HashMap<_, _> = f.params.iter().map(|p| p.id).zip(args).collect();
    let substitute = |operand: &mut Operand| {
        if let Operand::Value(id) = operand
            && let Some(&value) = literal.get(id)
        {
            *operand = Operand::Imm(value.clone());
        }
    };
    let mut g = f.clone();
    for block in &mut g.blocks {
        block.insts.iter_mut().flat_map(|i| &mut i.args).for_each(substitute);
        block.term.visit_operands_mut(substitute);
    }
    g
}

/// An SMT-LIB2 query whose `unsat` confirms the case, if the exporter applies.
/// Event- and call-free functions are checked concretely against the
/// interpreter's return values; others by translation validation against
/// canonical L1.
fn smt_query(case: &Case, input: &Input, expected: &Snapshot) -> Result<Option<String>, String> {
    if !case.is_acyclic() {
        return Ok(None);
    }
    if case.is_pure() && !case.has_calls() {
        let Ok(Exit::Return(values)) = &expected.exit else {
            return Err(format!("pure case did not return: {:?}", expected.exit));
        };
        let mut constant = case.function.clone();
        constant.blocks = vec![Block {
            params: Vec::new(),
            insts: Vec::new(),
            term: Term::Return(values.iter().cloned().map(Operand::Imm).collect()),
        }];
        return smt::equivalence(&specialize(&case.function, &input.args), &constant).map(Some);
    }
    let canonical = ir_passes::canonicalize(&case.function)?;
    smt::equivalence(&case.function, &canonical).map(Some)
}

#[derive(Default)]
struct Tally {
    cases: usize,
    runs: usize,
    shapes: BTreeMap<&'static str, usize>,
    native: usize,
    native_fast: usize,
    sat: usize,
    smt: usize,
    z3: usize,
    lean: usize,
}

impl Tally {
    fn report(&self, label: &str, seed: u64) -> String {
        format!(
            "{label} seed={seed:#x}: {} cases ({:?}), {} concrete inputs; agreeing runs: \
             ir-eval={} cranelift={} cranelift-fast={} sat-exact={} smt-emitted={} z3={} lean={}",
            self.cases, self.shapes, self.runs, self.runs, self.native, self.native_fast,
            self.sat, self.smt, self.z3, self.lean
        )
    }
}

/// Oracles 1-3 and SMT-LIB2 emission. Returns the SMT queries for Z3 and the
/// reference traces for Lean.
fn pure_rust(case: &Case, tally: &mut Tally, sat_inputs: usize) -> (Vec<(String, String)>, Vec<Vec<Snapshot>>) {
    tally.cases += 1;
    *tally.shapes.entry(case.shape.name()).or_default() += 1;
    let plain = Native::compile(&case.function)
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift compile", &e));
    let fast = Native::compile_with(&case.function, CompileOptions { fast_regions: 1 })
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift fast compile", &e));
    let mut queries = Vec::new();
    let mut traces = Vec::new();
    for (j, input) in case.inputs.iter().enumerate() {
        let expected = reference(case, input);
        if let Some(error) = expected.iter().find_map(|s| s.exit.as_ref().err()) {
            fail(case, input, "generator (reference run failed)", error);
        }
        tally.runs += 1;
        let actual = native(case, input, &plain, false);
        if actual != expected {
            fail(case, input, "cranelift", &(actual, expected));
        }
        tally.native += 1;
        let actual = native(case, input, &fast, true);
        if actual != expected {
            fail(case, input, "cranelift fast window", &(actual, expected));
        }
        tally.native_fast += 1;
        if case.shape != Shape::Call && j < sat_inputs {
            sat_check(case, input, &expected[0]).unwrap_or_else(|e| fail(case, input, "ir-sat", &e));
            tally.sat += 1;
        }
        match smt_query(case, input, &expected[0]) {
            Ok(Some(query)) => {
                tally.smt += 1;
                queries.push((format!("c{}_{j}", case.index), query));
            }
            Ok(None) => {}
            Err(error) => fail(case, input, "SMT-LIB2 exporter", &error),
        }
        traces.push(expected);
    }
    (queries, traces)
}

#[test]
fn offline_three_oracle_differential() {
    let mut tally = Tally::default();
    for index in 0..OFFLINE_CASES {
        let case = generate(OFFLINE_SEED, index);
        assert_eq!(
            generate(OFFLINE_SEED, index).function,
            case.function,
            "generation is deterministic\n{}",
            case.describe()
        );
        pure_rust(&case, &mut tally, 1);
    }
    eprintln!("{}", tally.report("offline", OFFLINE_SEED));
    assert!(Shape::ALL.iter().all(|s| tally.shapes.contains_key(s.name())));
    assert!(tally.sat >= OFFLINE_CASES * 5 / 6 && tally.smt > 0);
}

fn env_number(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |text| {
        let parsed = match text.strip_prefix("0x") {
            Some(hex) => u64::from_str_radix(hex, 16),
            None => text.parse(),
        };
        parsed.unwrap_or_else(|_| panic!("{name} must be a decimal or 0x-prefixed number"))
    })
}

fn word(value: &Bits) -> String {
    format!("Word.ofNat {} {value}", value.width().bits())
}

fn lean_list<T>(items: impl IntoIterator<Item = T>, show: impl Fn(T) -> String) -> String {
    format!("[{}]", items.into_iter().map(show).collect::<Vec<_>>().join(", "))
}

fn lean_cells(regs: &BTreeMap<RegId, Bits>) -> String {
    lean_list(regs, |(r, v)| format!("({}, {})", r.0, word(v)))
}

fn lean_memory(fast: &[u8], slow: &[u8]) -> String {
    let bytes = |b: &[u8]| lean_list(b, |x| x.to_string());
    format!("[({FAST_BASE}, {}), ({SLOW_BASE}, {})]", bytes(fast), bytes(slow))
}

/// One kernel-checked `example` per (case, input) against the first exit.
fn lean_example(name: &str, input: &Input, first: &Snapshot) -> String {
    let exit = match &first.exit {
        Ok(Exit::Return(values)) => format!(".ret {}", lean_list(values, word)),
        Ok(Exit::IndirectJump(a)) => format!(".indirectJump {} {}", a.context.0, a.pc),
        Ok(Exit::Call(a)) => format!(".call {} {}", a.context.0, a.pc),
        Ok(Exit::Trap(_)) | Err(_) => unreachable!("reference runs end in a modeled exit"),
    };
    format!(
        "example : runFunction {name} {LEAN_FUEL} {} {} {} = some ⟨{exit}, {}, {}⟩ := by decide\n",
        lean_list(&input.args, word),
        lean_cells(&input.registers),
        lean_memory(&input.fast, &input.slow),
        lean_cells(&first.regs),
        lean_memory(&first.fast, &first.slow),
    )
}

fn lean_source(cases: &[(&Case, &[Vec<Snapshot>])]) -> String {
    let mut source = String::from(ir_lean::PRELUDE);
    for (case, _) in cases {
        let definition = ir_lean::definition(&case.function, &format!("case{}", case.index))
            .unwrap_or_else(|e| panic!("Lean export: {e}\n{}", case.describe()));
        source.push_str(&definition);
    }
    source.push_str("\nend CustomIR\n");
    source.push_str(ir_lean::SEMANTICS);
    source.push_str("\nopen CustomIR\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
    for (case, traces) in cases {
        for (j, (input, trace)) in case.inputs.iter().zip(*traces).enumerate() {
            let _ = writeln!(source, "-- case {} input {j}", case.index);
            source.push_str(&lean_example(&format!("case{}", case.index), input, &trace[0]));
        }
    }
    source
}

fn run_lean(source: &str) -> Result<(), String> {
    let lean = std::env::var_os("LEAN_BIN").unwrap_or_else(|| "lean".into());
    // Run from ir-lean so elan selects its pinned toolchain.
    let mut child = Command::new(&lean)
        .arg("--stdin")
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-lean"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start {lean:?}: {e}"))?;
    let sent = child.stdin.take().map(|mut stdin| stdin.write_all(source.as_bytes()));
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    sent.transpose().map_err(|e| e.to_string())?;
    if output.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

/// Every query must be `unsat`; returns how many were solved.
fn run_z3(queries: &[(String, String)]) -> Result<usize, String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let command = std::env::var("IR_FUZZ_Z3").unwrap_or_else(|_| "uv run --quiet tools/z3_check.py".into());
    let mut words = command.split_whitespace();
    let program = words.next().ok_or("empty IR_FUZZ_Z3")?;
    let mut child = Command::new(program)
        .args(words)
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("could not start Z3 checker {command:?}: {e}"))?;
    let mut batch = String::new();
    for (name, query) in queries {
        let _ = write!(batch, "; case {name}\n{query}");
    }
    let sent = child.stdin.take().map(|mut stdin| stdin.write_all(batch.as_bytes()));
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    sent.transpose().map_err(|e| e.to_string())?;
    if !output.status.success() {
        return Err(format!("Z3 checker failed: {}", output.status));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let verdicts: BTreeMap<_, _> = stdout.lines().filter_map(|l| l.split_once(' ')).collect();
    for (name, _) in queries {
        match verdicts.get(name.as_str()) {
            Some(&"unsat") => {}
            other => return Err(format!("{name}: expected unsat, Z3 returned {other:?}")),
        }
    }
    Ok(queries.len())
}

#[test]
#[ignore = "requires Lean 4 (elan) and Z3 (uv run tools/z3_check.py or IR_FUZZ_Z3)"]
fn deep_five_oracle_differential() {
    let seed = env_number("IR_FUZZ_SEED", DEEP_SEED);
    let count = usize::try_from(env_number("IR_FUZZ_CASES", DEEP_CASES as u64)).expect("case count fits usize");
    let cases: Vec<Case> = (0..count).map(|index| generate(seed, index)).collect();
    let mut tally = Tally::default();
    let mut queries = Vec::new();
    let mut traces = Vec::new();
    for case in &cases {
        let (q, t) = pure_rust(case, &mut tally, case.inputs.len());
        queries.extend(q);
        traces.push(t);
    }
    tally.z3 = run_z3(&queries).unwrap_or_else(|e| panic!("Z3 oracle: {e}"));
    let batch: Vec<(&Case, &[Vec<Snapshot>])> =
        cases.iter().zip(&traces).map(|(c, t)| (c, t.as_slice())).collect();
    if let Err(error) = run_lean(&lean_source(&batch)) {
        // Isolate the first disagreeing case for a one-command reproduction.
        for item in &batch {
            if let Err(detail) = run_lean(&lean_source(std::slice::from_ref(item))) {
                panic!("Lean semantics disagrees with ir-eval:\n{detail}\n{}", item.0.describe());
            }
        }
        panic!("Lean batch failed but no single case did:\n{error}");
    }
    tally.lean = cases.iter().map(|c| c.inputs.len()).sum();
    eprintln!("{}", tally.report("deep", seed));
}
