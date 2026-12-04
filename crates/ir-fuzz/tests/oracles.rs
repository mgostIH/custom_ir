//! Cross-check five independent implementations of the IR semantics on the same
//! generated functions and concrete inputs:
//!
//! 1. `ir-eval`, the reference interpreter;
//! 2. the Cranelift JIT, both through host callbacks and with a fast memory window;
//! 3. the SAT bit-blaster (`ir_sat::spec::exact` proves `f(x) == y` for the
//!    interpreter's outputs, final registers and memory);
//! 4. the SMT-LIB2 exporter, solved by `z3 -in`: concretely for event-free acyclic
//!    functions (one query per run), as `f == canonicalize(f)` translation
//!    validation otherwise (one query per function);
//! 5. the Lean 4 operational semantics (`CustomIR.runSegment`), checked by the
//!    kernel with `decide` on every exit of each run, resuming after calls as
//!    `drive` does.
//!
//! The default tests run oracles 1-3 plus SMT-LIB2 emission and the mutant
//! controls offline. The ignored deep test adds Z3 and Lean; configure it with
//! `IR_FUZZ_SEED`, `IR_FUZZ_CASES` and `IR_FUZZ_Z3` (the Z3 executable, default
//! `z3`). Every report counts eligible and agreeing checks per oracle; every
//! mismatch reports the seed, case index and printed IR.

use std::{
    cell::Cell,
    collections::{BTreeMap, HashMap},
    fmt::Write as _,
    io::Write as _,
    path::Path,
    process::{Command, Stdio},
};

use ir_core::{
    ast::{
        Access, Binary, Binding, Bits, Block, Endian, Function, Inst, Op, Operand, RegId, Term,
        TrapReason, ValueId, Width,
    },
    smt,
    verify::verify,
};
use ir_cranelift::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Native};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use ir_fuzz::{Case, FAST_BASE, Input, REGION_LEN, REGISTERS, SLOW_BASE, Shape, generate, input_word};
use ir_sat::spec::{
    Byte, Contract, ExactLimits, MemoryWord, Output, Region, RegionKind, Source, Verdict, WordInit,
    exact,
};

const OFFLINE_SEED: u64 = 0x5eed_0ff1;
const OFFLINE_CASES: usize = 108;
const DEEP_SEED: u64 = 0xdee9_5eed;
const DEEP_CASES: usize = 128;
const EVAL_FUEL: usize = 1 << 16;
const BLOCK_BUDGET: u64 = 4096;
const LEAN_FUEL: usize = 4096;
const MAX_CALLS: usize = 4;

/// Two byte windows, a register bank, the input stream and a trap log, with the
/// replay host's exact checks.
struct Host<'m> {
    regs: BTreeMap<RegId, Bits>,
    fast: &'m [Cell<u8>],
    slow: &'m [Cell<u8>],
    windows: Vec<FastRegion<'m>>,
    /// `read_input` events answered so far: the next stream index.
    inputs: u64,
    /// Trap notifications, oldest first; execution continues after each.
    traps: Vec<TrapReason>,
    /// Memory callbacks that addressed the fast window.
    fast_callbacks: usize,
}

impl<'m> Host<'m> {
    fn cells(&mut self, address: u64, access: Access) -> Result<&'m [Cell<u8>], String> {
        if !access.width.bits().is_multiple_of(8) {
            return Err("access width is not whole bytes".into());
        }
        if !access.align.is_power_of_two() || !address.is_multiple_of(u64::from(access.align)) {
            return Err(format!("misaligned access at {address:#x}"));
        }
        let len = usize::from(access.width.bits() / 8);
        let (fast, slow) = (self.fast, self.slow);
        let (base, cells) = [(FAST_BASE, fast), (SLOW_BASE, slow)]
            .into_iter()
            .find_map(|(base, cells)| {
                let start = usize::try_from(address.checked_sub(base)?).ok()?;
                Some((base, cells.get(start..start.checked_add(len)?)?))
            })
            .ok_or_else(|| format!("unmapped access at {address:#x}"))?;
        self.fast_callbacks += usize::from(base == FAST_BASE);
        Ok(cells)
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
            Event::ReadInput(source, width) => {
                let value = input_word(self.inputs, source, width);
                self.inputs += 1;
                Ok(Some(value))
            }
            Event::Trap(reason) => {
                self.traps.push(reason);
                Ok(None)
            }
            Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) => {
                Err(format!("unexpected event {event:?}"))
            }
        }
    }
}

impl<'m> FastMemoryEnv<'m> for Host<'m> {
    fn fast_regions(&self) -> &[FastRegion<'m>] {
        &self.windows
    }
}

/// Machine state at one exit (a call suspension, a return, a trap exit or an
/// indirect jump).
#[derive(Clone, Debug, Eq, PartialEq)]
struct Snapshot {
    exit: Result<Exit, String>,
    regs: BTreeMap<RegId, Bits>,
    fast: Vec<u8>,
    slow: Vec<u8>,
    traps: Vec<TrapReason>,
}

/// Every exit of one run, and how many memory callbacks addressed the fast window.
struct Run {
    trace: Vec<Snapshot>,
    fast_callbacks: usize,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Window {
    /// Every access is a host callback.
    Callbacks,
    /// The JIT accesses the fast window's bytes directly.
    Direct,
    /// Mutant control: the JIT's fast window is a copy the host never observes.
    Detached,
}

/// Run from entry through up to `MAX_CALLS` call suspensions. The "callee"
/// deterministically changes two registers before each resume.
fn drive(input: &Input, window: Window, mut resume: impl FnMut(&mut Host<'_>) -> Result<Exit, String>) -> Run {
    let cells = |bytes: &[u8]| bytes.iter().copied().map(Cell::new).collect::<Vec<_>>();
    let (fast, slow, detached) = (cells(&input.fast), cells(&input.slow), cells(&input.fast));
    let windows = match window {
        Window::Callbacks => Vec::new(),
        Window::Direct => vec![FastRegion::writable(FAST_BASE, &fast, FastAlignment::AccessAlign)],
        Window::Detached => vec![FastRegion::writable(FAST_BASE, &detached, FastAlignment::AccessAlign)],
    };
    let mut host = Host {
        regs: input.registers.clone(),
        fast: &fast,
        slow: &slow,
        windows,
        inputs: 0,
        traps: Vec::new(),
        fast_callbacks: 0,
    };
    let mut trace = Vec::new();
    loop {
        let exit = resume(&mut host);
        let bytes = |cells: &[Cell<u8>]| cells.iter().map(Cell::get).collect();
        trace.push(Snapshot {
            exit: exit.clone(),
            regs: host.regs.clone(),
            fast: bytes(&fast),
            slow: bytes(&slow),
            traps: host.traps.clone(),
        });
        match exit {
            Ok(Exit::Call(address)) if trace.len() <= MAX_CALLS => {
                let n = trace.len() as u64;
                host.regs.insert(RegId(0), Bits::from_u64(Width::B32, address.pc ^ n));
                host.regs.insert(RegId(1), Bits::from_u64(Width::B8, n * 0x35));
            }
            Ok(_) | Err(_) => return Run { trace, fast_callbacks: host.fast_callbacks },
        }
    }
}

fn reference(case: &Case, input: &Input) -> Run {
    let exe = Executable::new(&case.function).unwrap_or_else(|e| fail(case, input, "ir-eval", &e));
    let mut machine = exe.start(&input.args).unwrap_or_else(|e| fail(case, input, "ir-eval", &e));
    drive(input, Window::Callbacks, |host| machine.run(host, EVAL_FUEL))
}

fn native(case: &Case, input: &Input, native: &Native<'_>, window: Window) -> Run {
    let mut machine =
        native.start(&input.args).unwrap_or_else(|e| fail(case, input, "cranelift", &e));
    drive(input, window, |host| {
        if window == Window::Callbacks {
            machine.run(host, BLOCK_BUDGET)
        } else {
            machine.run_fast(host, BLOCK_BUDGET)
        }
    })
}

fn fail(case: &Case, input: &Input, oracle: &str, detail: &dyn std::fmt::Debug) -> ! {
    panic!("{oracle} disagrees with ir-eval: {detail:?}\ninput: {input:?}\n{}", case.describe())
}

/// The SAT oracle models neither floating point nor host input and trap events,
/// and needs a returning run.
fn sat_eligible(case: &Case) -> bool {
    case.shape != Shape::Call && !case.has_float() && !case.has_input() && !case.has_trap()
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    /// The specialized function against the interpreter's return values, per run.
    Concrete,
    /// `f == canonicalize(f)`, once per function.
    Tv,
}

/// The query kind the exporter applies to, if any: acyclic and bitvector-only.
fn smt_kind(case: &Case) -> Option<Kind> {
    if !case.is_acyclic() || case.has_float() {
        None
    } else if case.is_pure() && !case.has_calls() {
        Some(Kind::Concrete)
    } else {
        Some(Kind::Tv)
    }
}

/// An SMT-LIB2 query whose `unsat` confirms the case: concretely against the
/// returned values, or by translation validation against canonical L1.
fn smt_query(case: &Case, kind: Kind, input: &Input, returned: &[Bits]) -> Result<String, String> {
    match kind {
        Kind::Concrete => {
            let mut constant = case.function.clone();
            constant.blocks = vec![Block {
                params: Vec::new(),
                insts: Vec::new(),
                term: Term::Return(returned.iter().cloned().map(Operand::Imm).collect()),
            }];
            smt::equivalence(&specialize(&case.function, &input.args), &constant)
        }
        Kind::Tv => smt::equivalence(&case.function, &ir_passes::canonicalize(&case.function)?),
    }
}

struct Query {
    case: usize,
    input: Option<usize>,
    kind: Kind,
    text: String,
}

#[derive(Clone, Copy, Default)]
struct Count {
    eligible: usize,
    agreeing: usize,
}

impl Count {
    /// One eligible check; `check` panics on any disagreement.
    fn check(&mut self, check: impl FnOnce()) {
        self.eligible += 1;
        check();
        self.agreeing += 1;
    }
}

#[derive(Default)]
struct Tally {
    cases: usize,
    runs: usize,
    shapes: BTreeMap<&'static str, usize>,
    native: Count,
    native_fast: Count,
    sat: Count,
    z3_concrete: Count,
    z3_tv: Count,
    lean: Count,
    lean_cases: usize,
    lean_steps: usize,
    /// Fast-window accesses of the reference runs (all callbacks), and those the
    /// fast-window JIT still made through callbacks.
    fast_accesses: usize,
    fast_callbacks: usize,
    /// Whether Z3 and Lean ran (the deep test), so their agreement is measured.
    solved: bool,
}

impl Tally {
    fn report(&self, label: &str, seed: u64) -> String {
        let row = |name: &str, count: Count, unit: &str| {
            let agreeing = if self.solved || !matches!(name, "z3-concrete" | "z3-tv" | "lean") {
                count.agreeing.to_string()
            } else {
                "not run".into()
            };
            format!("\n  {name:<14} {:>8} {agreeing:>9}  {unit}", count.eligible)
        };
        let all = Count { eligible: self.runs, agreeing: self.runs };
        format!(
            "{label} seed={seed:#x}: {} cases {:?}, {} concrete runs\n  {:<14} {:>8} {:>9}{}{}{}{}{}{}{}\n  \
             fast window: {} accesses in reference runs, {} still through callbacks, {} direct",
            self.cases,
            self.shapes,
            self.runs,
            "oracle",
            "eligible",
            "agreeing",
            row("ir-eval", all, "runs (reference)"),
            row("cranelift", self.native, "runs"),
            row("cranelift-fast", self.native_fast, "runs"),
            row("sat-exact", self.sat, "runs (returning; no float, input or trap)"),
            row("z3-concrete", self.z3_concrete, "queries, one per event-free acyclic run"),
            row("z3-tv", self.z3_tv, "queries, one per acyclic function (f == canonicalize(f))"),
            row("lean", self.lean, &format!("runs ({} cases, {} exits; no float)", self.lean_cases, self.lean_steps)),
            self.fast_accesses,
            self.fast_callbacks,
            self.fast_accesses.saturating_sub(self.fast_callbacks),
        )
    }
}

/// Oracles 1-3 and SMT-LIB2 emission. Returns the Z3 queries and the reference
/// traces for Lean.
fn pure_rust(case: &Case, tally: &mut Tally, sat_inputs: usize) -> (Vec<Query>, Vec<Vec<Snapshot>>) {
    tally.cases += 1;
    *tally.shapes.entry(case.shape.name()).or_default() += 1;
    let plain = Native::compile(&case.function)
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift compile", &e));
    let fast = Native::compile_with(&case.function, CompileOptions { fast_regions: 1 })
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift fast compile", &e));
    let kind = smt_kind(case);
    // Lean models no floating point.
    let lean = !case.has_float();
    tally.lean_cases += usize::from(lean);
    let mut queries = Vec::new();
    let mut traces = Vec::new();
    for (j, input) in case.inputs.iter().enumerate() {
        let expected = reference(case, input);
        if let Some(error) = expected.trace.iter().find_map(|s| s.exit.as_ref().err()) {
            fail(case, input, "generator (reference run failed)", error);
        }
        tally.runs += 1;
        tally.fast_accesses += expected.fast_callbacks;
        if lean {
            tally.lean.eligible += 1;
            tally.lean_steps += expected.trace.len();
        }
        tally.native.check(|| {
            let actual = native(case, input, &plain, Window::Callbacks);
            if actual.trace != expected.trace {
                fail(case, input, "cranelift", &(actual.trace, &expected.trace));
            }
        });
        tally.native_fast.check(|| {
            let actual = native(case, input, &fast, Window::Direct);
            if actual.trace != expected.trace {
                fail(case, input, "cranelift fast window", &(actual.trace, &expected.trace));
            }
            tally.fast_callbacks += actual.fast_callbacks;
        });
        if sat_eligible(case) && j < sat_inputs {
            tally.sat.check(|| {
                sat_check(case, input, &expected.trace[0]).unwrap_or_else(|e| fail(case, input, "ir-sat", &e));
            });
        }
        let query = match (kind, &expected.trace[0].exit) {
            (Some(Kind::Concrete), Ok(Exit::Return(values))) => Some((Kind::Concrete, Some(j), values.as_slice())),
            (Some(Kind::Concrete), other) => fail(case, input, "generator (pure case did not return)", other),
            (Some(Kind::Tv), _) if j == 0 => Some((Kind::Tv, None, &[][..])),
            (Some(Kind::Tv), _) | (None, _) => None,
        };
        if let Some((kind, input_index, returned)) = query {
            let text = smt_query(case, kind, input, returned)
                .unwrap_or_else(|e| fail(case, input, "SMT-LIB2 exporter", &e));
            match kind {
                Kind::Concrete => tally.z3_concrete.eligible += 1,
                Kind::Tv => tally.z3_tv.eligible += 1,
            }
            queries.push(Query { case: case.index, input: input_index, kind, text });
        }
        traces.push(expected.trace);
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
    assert_eq!(tally.native.agreeing, tally.runs);
    assert_eq!(tally.native_fast.agreeing, tally.runs);
    // Five of the nine shapes are SAT-eligible; one input per case offline.
    assert!(tally.sat.eligible >= OFFLINE_CASES * 5 / 9 && tally.sat.agreeing == tally.sat.eligible);
    assert!(tally.z3_concrete.eligible > 0 && tally.z3_tv.eligible > 0);
    // A guard that always fell back to callbacks would leave no direct accesses.
    assert!(tally.fast_callbacks < tally.fast_accesses, "no direct fast-window access");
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

fn lean_trap(reason: &TrapReason) -> String {
    match reason {
        TrapReason::Unimplemented => ".unimplemented".into(),
        TrapReason::FpSubnormal => ".fpSubnormal".into(),
        TrapReason::FpRoundingMode => ".fpRoundingMode".into(),
        TrapReason::Arch(code) => format!("(.arch {code})"),
    }
}

fn lean_final(snapshot: &Snapshot) -> String {
    let exit = match &snapshot.exit {
        Ok(Exit::Return(values)) => format!(".ret {}", lean_list(values, word)),
        Ok(Exit::IndirectJump(a)) => format!(".indirectJump {} {}", a.context.0, a.pc),
        Ok(Exit::Call(a)) => format!(".call {} {}", a.context.0, a.pc),
        Ok(Exit::Trap(reason)) => format!(".trap {}", lean_trap(reason)),
        Err(_) => unreachable!("reference runs end in a modeled exit"),
    };
    format!(
        "⟨{exit}, {}, {}, {}⟩",
        lean_cells(&snapshot.regs),
        lean_memory(&snapshot.fast, &snapshot.slow),
        lean_list(&snapshot.traps, lean_trap)
    )
}

/// `drive` and `ir_fuzz::input_word`, in Lean, over `CustomIR.runSegment`.
fn lean_host() -> String {
    format!(
        r"
open CustomIR
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- `ir_fuzz::input_word`: a 64-bit word per read, repeated in every limb. -/
def fuzzInput : InputStream := fun n source width =>
  let word := ((n + 1) * 0x9e3779b97f4a7c15 % 2 ^ 64) ^^^ (source * 0xbf58476d1ce4e5b9 % 2 ^ 64)
  Word.ofNat width ((List.range ((width + 63) / 64)).foldl (fun acc limb => acc + word * 2 ^ (64 * limb)) 0)

private def setReg (regs : Cells) (reg : Nat) (value : Word) : Cells :=
  regs.map fun p => if p.1 = reg then (reg, value) else p

/-- `drive`: the `n`th exit, if a call with `n ≤ {MAX_CALLS}`, resumes with r0 := bv32
    (target xor n) and r1 := bv8 (n * 0x35); any other exit ends the trace. -/
def fuzzDrive (f : Function) : Nat → Nat → State → Nat → Option (List Final)
  | 0, _, _, _ => none
  | k + 1, n, st, block => do
    let segment ← runSegment f fuzzInput {LEAN_FUEL} st block
    match segment.final.exit, segment.resume with
    | .call _ target, some (next, continuation) =>
      if n ≤ {MAX_CALLS} then
        let regs := setReg (setReg segment.final.regs 0 (Word.ofNat 32 (target ^^^ n))) 1
          (Word.ofNat 8 (n * 0x35))
        pure (segment.final :: (← fuzzDrive f k (n + 1) {{ next with regs }} continuation))
      else pure [segment.final]
    | _, _ => pure [segment.final]

def fuzzTrace (f : Function) (args : List Word) (regs : Cells) (memory : Memory) :
    Option (List Final) := do
  fuzzDrive f ({MAX_CALLS} + 1) 1 (← entryState f args regs memory) 0
"
    )
}

/// One kernel-checked `example` per (case, input), over every exit of its trace.
fn lean_example(name: &str, input: &Input, trace: &[Snapshot]) -> String {
    format!(
        "example : fuzzTrace {name} {} {} {} = some {} := by decide\n",
        lean_list(&input.args, word),
        lean_cells(&input.registers),
        lean_memory(&input.fast, &input.slow),
        lean_list(trace, lean_final),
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
    source.push_str(&lean_host());
    for (case, traces) in cases {
        for (j, (input, trace)) in case.inputs.iter().zip(*traces).enumerate() {
            let _ = writeln!(source, "-- case {} input {j}", case.index);
            source.push_str(&lean_example(&format!("case{}", case.index), input, trace));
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

/// Solve every query in one `z3 -in` process (`IR_FUZZ_Z3` names another Z3
/// executable); returns each query's status line in order.
fn z3_statuses(queries: &[&str]) -> Result<Vec<String>, String> {
    let z3 = std::env::var("IR_FUZZ_Z3").unwrap_or_else(|_| "z3".into());
    let mut child = Command::new(&z3)
        .args(["-in", "-smt2", "-t:60000"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start {z3:?}: {e}"))?;
    let mut script = String::new();
    for (i, query) in queries.iter().enumerate() {
        let _ = write!(script, "(echo \"query {i}\")\n{query}\n(reset)\n");
    }
    let sent = child.stdin.take().map(|mut stdin| stdin.write_all(script.as_bytes()));
    let output = child.wait_with_output().map_err(|e| e.to_string())?;
    sent.transpose().map_err(|e| e.to_string())?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut statuses = vec![String::from("no answer"); queries.len()];
    let mut current = None;
    for line in stdout.lines() {
        if let Some(index) = line.strip_prefix("query ").and_then(|n| n.parse::<usize>().ok()) {
            current = Some(index);
        } else if let Some(index) = current.take() {
            statuses[index] = line.to_owned();
        }
    }
    if statuses.iter().any(|s| s == "no answer") && !output.status.success() {
        return Err(format!("{z3:?} failed: {}\n{stdout}{}", output.status, String::from_utf8_lossy(&output.stderr)));
    }
    Ok(statuses)
}

#[test]
#[ignore = "requires Lean 4 (elan) and the z3 CLI (or IR_FUZZ_Z3)"]
fn deep_five_oracle_differential() {
    let seed = env_number("IR_FUZZ_SEED", DEEP_SEED);
    let count = usize::try_from(env_number("IR_FUZZ_CASES", DEEP_CASES as u64)).expect("case count fits usize");
    let cases: Vec<Case> = (0..count).map(|index| generate(seed, index)).collect();
    let mut tally = Tally { solved: true, ..Tally::default() };
    let mut queries = Vec::new();
    let mut traces = Vec::new();
    for case in &cases {
        let (q, t) = pure_rust(case, &mut tally, case.inputs.len());
        queries.extend(q);
        traces.push(t);
    }
    let texts: Vec<&str> = queries.iter().map(|q| q.text.as_str()).collect();
    let statuses = z3_statuses(&texts).unwrap_or_else(|e| panic!("Z3 oracle: {e}"));
    for (query, status) in queries.iter().zip(&statuses) {
        if status != "unsat" {
            panic!(
                "Z3 returned {status:?}, expected unsat: seed={seed:#x} case={} input={:?} kind={:?}\n{}",
                query.case, query.input, query.kind, cases[query.case].describe()
            );
        }
        match query.kind {
            Kind::Concrete => tally.z3_concrete.agreeing += 1,
            Kind::Tv => tally.z3_tv.agreeing += 1,
        }
    }
    // Lean models no floating point.
    let batch: Vec<(&Case, &[Vec<Snapshot>])> = cases.iter().zip(&traces)
        .filter(|(c, _)| !c.has_float())
        .map(|(c, t)| (c, t.as_slice()))
        .collect();
    if let Err(error) = run_lean(&lean_source(&batch)) {
        // Isolate the first disagreeing case for a one-command reproduction.
        for item in &batch {
            if let Err(detail) = run_lean(&lean_source(std::slice::from_ref(item))) {
                panic!("Lean semantics disagrees with ir-eval:\n{detail}\n{}", item.0.describe());
            }
        }
        panic!("Lean batch failed but no single case did:\n{error}");
    }
    tally.lean.agreeing = tally.lean.eligible;
    eprintln!("{}", tally.report("deep", seed));
    assert!(tally.fast_callbacks < tally.fast_accesses, "no direct fast-window access");
    let killed = deep_mutant_controls(&cases, &traces);
    eprintln!("deep mutant controls killed: {killed}/2 (z3 concrete constant, lean exit trace)");
}

/// The two solver mutants: a wrong concrete return constant must be `sat` for
/// Z3, and a corrupted exit trace must fail Lean's kernel check.
fn deep_mutant_controls(cases: &[Case], traces: &[Vec<Vec<Snapshot>>]) -> usize {
    let (case, trace, input) = cases.iter().zip(traces)
        .filter(|(c, _)| smt_kind(c) == Some(Kind::Concrete))
        .find_map(|(c, t)| match &t[0][0].exit {
            Ok(Exit::Return(values)) if !values.is_empty() => Some((c, t, &c.inputs[0])),
            _ => None,
        })
        .expect("a concrete-query case");
    let Ok(Exit::Return(mut values)) = trace[0][0].exit.clone() else { unreachable!("selected above") };
    values[0] = flip_low_bit(&values[0]);
    let wrong = smt_query(case, Kind::Concrete, input, &values).expect("mutant query");
    let status = z3_statuses(&[&wrong]).expect("Z3 mutant");
    assert_eq!(status, ["sat"], "Z3 accepted a wrong return constant\n{}", case.describe());

    let (case, trace) = cases.iter().zip(traces).find(|(c, _)| !c.has_float()).expect("a Lean case");
    let mut corrupted = trace.clone();
    let last = corrupted[0].last_mut().expect("nonempty trace");
    let (&reg, value) = last.regs.iter().next().expect("registers");
    last.regs.insert(reg, flip_low_bit(value));
    let source = lean_source(&[(case, corrupted.as_slice())]);
    assert!(run_lean(&source).is_err(), "Lean accepted a corrupted register\n{}", case.describe());
    2
}

fn flip_low_bit(value: &Bits) -> Bits {
    let mut bytes = value.to_le_bytes();
    bytes[0] ^= 1;
    Bits::from_le_bytes(value.width(), &bytes)
}

// ---------------------------------------------------------------------------
// Mutant controls: each representative fault must be observed by the oracle
// that is supposed to catch it. A row perturbs one operation class (or the
// fast-window wiring) in the first corpus cases where it applies; it is killed
// when the faulty run disagrees with the reference run of the original.
// ---------------------------------------------------------------------------

/// The case with `function` in place of its own.
fn with(case: &Case, function: Function) -> Case {
    Case { function, ..case.clone() }
}

fn next_id(f: &Function) -> ValueId {
    let ids = f.params.iter().chain(f.blocks.iter().flat_map(|b| b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))));
    ValueId(ids.map(|b| b.id.0).max().map_or(0, |n| n + 1))
}

/// Xor `mask(width)` into the first single result it selects, for every later use.
fn perturb(f: &Function, mask: impl Fn(&Inst) -> Option<Bits>) -> Option<Function> {
    let mut g = f.clone();
    let fresh = next_id(&g);
    for block in &mut g.blocks {
        let Some((i, bits)) = block.insts.iter().enumerate()
            .find_map(|(i, inst)| (inst.results.len() == 1).then(|| mask(inst)).flatten().map(|bits| (i, bits)))
        else {
            continue;
        };
        let Binding { id, width } = block.insts[i].results[0];
        block.insts[i].results[0].id = fresh;
        block.insts.insert(i + 1, Inst {
            results: vec![Binding { id, width }],
            op: Op::Binary(Binary::Xor),
            args: vec![Operand::Value(fresh), Operand::Imm(bits)],
        });
        return verify(&g).is_ok().then_some(g);
    }
    None
}

/// Rewrite the first instruction `mutate` changes.
fn rewrite(f: &Function, mutate: impl Fn(&Inst) -> Option<Inst>) -> Option<Function> {
    let mut g = f.clone();
    let site = g.blocks.iter().enumerate()
        .find_map(|(b, block)| block.insts.iter().enumerate().find_map(|(i, inst)| Some((b, i, mutate(inst)?))));
    let (b, i, inst) = site?;
    g.blocks[b].insts[i] = inst;
    verify(&g).is_ok().then_some(g)
}

fn bit(width: Width, index: u16) -> Option<Bits> {
    Bits::one_hot(width, index)
}

/// A JIT built from `mutant` (or, with `Detached`, the original wiring) disagrees
/// with the reference run of the original on some input.
fn native_kills(case: &Case, mutant: Option<Function>, window: Window) -> bool {
    let faulty = with(case, mutant.unwrap_or_else(|| case.function.clone()));
    let options = CompileOptions { fast_regions: usize::from(window != Window::Callbacks) };
    let Ok(jit) = Native::compile_with(&faulty.function, options) else { return false };
    case.inputs.iter().any(|input| native(&faulty, input, &jit, window).trace != reference(case, input).trace)
}

/// The SAT oracle refutes `mutant` against the reference run of the original.
fn sat_kills(case: &Case, mutant: Function) -> bool {
    let faulty = with(case, mutant);
    case.inputs.iter().any(|input| sat_check(&faulty, input, &reference(case, input).trace[0]).is_err())
}

type Row = (&'static str, &'static str, fn(&Case) -> Option<bool>);

const MUTANTS: [Row; 9] = [
    ("wide value, middle limb (bit 64)", "cranelift", |case| {
        let mutant = perturb(&case.function, |inst| (inst.results[0].width.bits() > 128).then(|| bit(inst.results[0].width, 64)).flatten())?;
        Some(native_kills(case, Some(mutant), Window::Callbacks))
    }),
    ("wide value, middle limb (bit 96)", "ir-sat", |case| {
        if !sat_eligible(case) { return None; }
        let mutant = perturb(&case.function, |inst| (inst.results[0].width.bits() > 128).then(|| bit(inst.results[0].width, 96)).flatten())?;
        Some(sat_kills(case, mutant))
    }),
    ("signed division computed unsigned", "cranelift", |case| {
        let mutant = rewrite(&case.function, |inst| {
            let Op::Binary(op) = inst.op else { return None };
            let pairs = [(Binary::SDiv, Binary::UDiv), (Binary::SRem, Binary::URem)];
            let (_, unsigned) = pairs.into_iter().find(|&(signed, _)| signed == op)?;
            Some(Inst { op: Op::Binary(unsigned), ..inst.clone() })
        })?;
        Some(native_kills(case, Some(mutant), Window::Callbacks))
    }),
    ("arithmetic shift computed logical", "ir-sat", |case| {
        if !sat_eligible(case) { return None; }
        let mutant = rewrite(&case.function, |inst| {
            (inst.op == Op::Binary(Binary::AShr)).then(|| Inst { op: Op::Binary(Binary::LShr), ..inst.clone() })
        })?;
        Some(sat_kills(case, mutant))
    }),
    ("fast-window write not reaching the host", "cranelift-fast", |case| {
        let writes = case.function.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteMem(_)));
        writes.then(|| native_kills(case, None, Window::Detached))
    }),
    ("trap exit reason", "cranelift", |case| {
        let mut g = case.function.clone();
        let term = g.blocks.iter_mut().map(|b| &mut b.term).find(|t| matches!(t, Term::TrapExit(_)))?;
        let Term::TrapExit(TrapReason::Arch(code)) = *term else { return None };
        *term = Term::TrapExit(TrapReason::Arch(code ^ 1));
        Some(native_kills(case, Some(g), Window::Callbacks))
    }),
    ("trap notification dropped", "cranelift", |case| {
        let mut g = case.function.clone();
        let (b, i) = g.blocks.iter().enumerate()
            .find_map(|(b, block)| Some((b, block.insts.iter().position(|i| matches!(i.op, Op::Trap(_)))?)))?;
        g.blocks[b].insts.remove(i);
        Some(native_kills(case, Some(g), Window::Callbacks))
    }),
    ("fp rounding mode", "cranelift", |case| {
        let mutant = rewrite(&case.function, |inst| {
            let Op::Fp(_) = inst.op else { return None };
            let Some(Operand::Imm(mode)) = inst.args.last() else { return None };
            let mut args = inst.args.clone();
            *args.last_mut()? = Operand::Imm(Bits::from_u64(Width::B3, mode.low_u64() ^ 1));
            Some(Inst { args, ..inst.clone() })
        })?;
        Some(native_kills(case, Some(mutant), Window::Callbacks))
    }),
    ("input stream source", "cranelift", |case| {
        let mutant = rewrite(&case.function, |inst| {
            let Op::ReadInput(source, width) = inst.op else { return None };
            Some(Inst { op: Op::ReadInput(source ^ 1, width), ..inst.clone() })
        })?;
        Some(native_kills(case, Some(mutant), Window::Callbacks))
    }),
];

#[test]
fn mutant_controls_are_killed() {
    let corpus: Vec<Case> = (0..4 * OFFLINE_CASES).map(|index| generate(OFFLINE_SEED, index)).collect();
    let mut report = String::from("mutant controls (fault, oracle, killing case):");
    for (fault, oracle, kills) in MUTANTS {
        let applicable: Vec<usize> = corpus.iter().filter_map(|case| kills(case).map(|killed| (case.index, killed)))
            .filter(|&(_, killed)| killed).map(|(index, _)| index).take(1).collect();
        let Some(index) = applicable.first() else {
            panic!("mutant {fault:?} for {oracle} survived (or never applied) in {} cases", corpus.len())
        };
        let _ = write!(report, "\n  {fault:<40} {oracle:<15} case {index}");
    }
    eprintln!("{report}\nkilled {}/{}", MUTANTS.len(), MUTANTS.len());
}
