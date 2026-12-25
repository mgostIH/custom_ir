//! Cross-check five independent implementations of the IR semantics on the same
//! generated functions and concrete inputs:
//!
//! 1. `ir-eval`, the reference interpreter;
//! 2. the Cranelift JIT, both through host callbacks and with a fast memory window;
//! 3. the SAT bit-blaster (`ir_sat::spec::exact` proves `f(x) == y` for the
//!    interpreter's outputs, final registers and memory);
//! 4. the SMT-LIB2 exporter, solved offline by `sat-smt` (`ir_sat::smtlib`) and, in
//!    the deep test, also by `z3 -in`: concretely for event-free acyclic functions
//!    (one query per run), as `f == canonicalize(f)` translation validation
//!    otherwise (one query per function); RAM translation validation (`ir_sat::equiv`)
//!    independently compares memory and device shapes at host observation boundaries.
//! 5. the Lean 4 operational semantics (`CustomIR.runSegment`), checked by the
//!    kernel with `decide` on every exit of each run, resuming after calls as
//!    `drive` does.
//! 6. Check verdicts and effect summaries against independent interpreter runs
//!    and replay (see `verdicts`).
//!
//! The default tests run oracles 1-4 offline (the SMT-LIB2 queries through
//! `sat-smt`), the verdict/effects cross-check and mutant controls. The ignored
//! deep test adds Z3, which must agree with `sat-smt` on every query, and Lean.
//! Configure the generated batches with
//! `IR_FUZZ_SEED`, `IR_FUZZ_CASES` and `IR_FUZZ_Z3` (the Z3 executable, default
//! `z3`). Every report counts eligible and agreeing checks per oracle; every
//! mismatch reports the seed, case index and printed IR.

#[path = "verdicts/checks.rs"]
mod verdicts;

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
use ir_eval::trace::Request;
use ir_fuzz::{Case, FAST_BASE, Input, REGION_LEN, REGISTERS, SLOW_BASE, Shape, generate, input_word};
use ir_sat::equiv::{ObservationKind, RamContract, RamLimits, verify_ram_equivalence};
use ir_sat::spec::{
    Byte, Contract, ExactLimits, MemoryWord, Output, Region, RegionKind, Source, Verdict, WordInit,
    exact,
};

const OFFLINE_SEED: u64 = 0x5eed_0ff1;
const OFFLINE_CASES: usize = 108;
const DEEP_SEED: u64 = 0xdee9_5eed;
const DEEP_CASES: usize = 128;
/// Cases of the seed's stream searched for each deep solver control.
const CONTROL_SEARCH: usize = 256;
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
    /// Ordered requests: an extra unused input read is still observable.
    inputs: Vec<(u32, Width)>,
    peripherals: Vec<Request>,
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
        if address.checked_add((usize::from(access.width.bits() / 8) - 1) as u64).is_none() {
            return Err(format!("wrapped access at {address:#x}"));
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
                let value = input_word(self.inputs.len() as u64, source, width);
                self.inputs.push((source, width));
                Ok(Some(value))
            }
            Event::Trap(reason) => {
                self.traps.push(reason);
                Ok(None)
            }
            Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) => {
                let reply = peripheral(&mut self.regs, self.peripherals.len(), event);
                self.peripherals.push(event.into());
                Ok(reply)
            }
        }
    }
}

/// An accepting, deterministic host that can observe and replace registers at
/// device/barrier boundaries. Ordinary memory and ReadInput do not do this.
fn peripheral(regs: &mut BTreeMap<RegId, Bits>, index: usize, event: Event<'_>) -> Option<Bits> {
    let (tag, payload, read) = match event {
        Event::DeviceRead(id, width) => (u64::from(id), 0, Some((id, width))),
        Event::DeviceWrite(id, value) => (u64::from(id) | 0x100, value.low_u64(), None),
        Event::Barrier(reason) => {
            let code = match reason {
                ir_core::ast::BarrierReason::Fence => 0,
                ir_core::ast::BarrierReason::Arch(code) => u64::from(code) + 1,
            };
            (code | 0x200, 0, None)
        }
        Event::ReadReg(..) | Event::WriteReg(..) | Event::ReadMem(..) | Event::WriteMem(..)
        | Event::ReadInput(..) | Event::Trap(_) => unreachable!("not a peripheral event"),
    };
    let prior = regs.get(&RegId(0)).map_or(0, Bits::low_u64);
    let next = (prior ^ payload ^ tag ^ index as u64).rotate_left(13).wrapping_add(1);
    regs.insert(RegId(0), Bits::from_u64(Width::B32, next));
    read.map(|(id, width)| input_word(next, id, width))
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
    inputs: Vec<(u32, Width)>,
    peripherals: Vec<Request>,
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
        inputs: Vec::new(),
        peripherals: Vec::new(),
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
            inputs: host.inputs.clone(),
            peripherals: host.peripherals.clone(),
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

/// The SAT oracle models neither host input nor trap events (floating point is lowered
/// exactly, with its trap conditions), and needs a returning run.
fn sat_eligible(case: &Case) -> bool {
    case.returns_only() && !case.has_input() && !case.has_trap() && !case.has_device_events()
}

/// `f(x) == y` by exact bit-blasting: the binary runs on fixed inputs, registers
/// and bytes; the spec only writes the interpreter's final state and returns.
fn sat_check(case: &Case, input: &Input, expected: &Snapshot) -> Result<(), String> {
    match sat_verdict(case, input, expected)? {
        Verdict::ProvedEquivalent { .. } => Ok(()),
        Verdict::Counterexample(counterexample) => Err(format!("SAT counterexample: {counterexample:?}")),
        Verdict::DifferentialPassed { .. } => Err("exact check returned a differential verdict".into()),
        Verdict::ProvedPartial { .. } | Verdict::InvariantFailed(_) => Err("exact check without loop annotations returned an inductive verdict".into()),
    }
}

fn fixed_entry(input: &Input) -> Contract {
    let region = |base, bytes: &[u8]| Region::absolute(base, bytes.iter().copied().map(Byte::fixed).collect(), RegionKind::Ram).expect("valid region");
    Contract {
        registers: input.registers.iter().map(|(&r, v)| (r, WordInit::Fixed(v.clone()))).collect(),
        regions: vec![region(FAST_BASE, &input.fast), region(SLOW_BASE, &input.slow)],
        binary_args: input.args.iter().cloned().map(Source::Constant).collect(),
        ..Contract::default()
    }
}

/// Turn every normal return into a sentinel call and ask the exact symbolic
/// executor whether the fixed input reaches it. On these FP-only-effect
/// functions the only alternative to returning is an FP trap. The query
/// independently exercises the solver's FP completion predicate, including
/// when the interpreter has no outputs to compare.
fn sat_fp_completes(f: &Function, input: &Input) -> Result<bool, String> {
    use ir_core::ast::{BlockId, Edge};
    use ir_sat::spec::{Reach, reachable_call};

    let mut sentinel = f.clone();
    let continuation = Edge { block: BlockId(f.blocks.len() as u32), args: Vec::new() };
    let zero = || Operand::Imm(Bits::from_u64(Width::B32, 0));
    for block in &mut sentinel.blocks {
        if matches!(block.term, Term::Return(_)) {
            block.term = Term::Call { context: zero(), target: zero(), continuation: continuation.clone() };
        }
    }
    sentinel.returns.clear();
    sentinel.blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::Return(Vec::new()) });
    match reachable_call(&sentinel, &fixed_entry(input), ExactLimits::default())? {
        Reach::Reached(_) => Ok(true),
        Reach::Unreachable { .. } => Ok(false),
    }
}

/// The exact verdict, or an infrastructure error (budget, export, a non-returning run).
fn sat_verdict(case: &Case, input: &Input, expected: &Snapshot) -> Result<Verdict, String> {
    let Ok(Exit::Return(values)) = &expected.exit else {
        return Err(format!("SAT oracle needs a returning run, got {:?}", expected.exit));
    };
    let words = |base: u64| {
        (0..REGION_LEN / 8).map(move |i| MemoryWord::absolute(base + 8 * i as u64, Width::B64, Endian::Little).expect("valid word"))
    };
    let mut outputs: Vec<(Output, Output)> =
        (0..values.len()).map(|i| (Output::Return(i), Output::Return(i))).collect();
    outputs.extend(REGISTERS.iter().map(|&(r, _)| (Output::Register(r), Output::Register(r))));
    outputs.extend(words(FAST_BASE).chain(words(SLOW_BASE)).map(|w| (Output::Memory(w), Output::Memory(w))));
    let contract = Contract { outputs, ..fixed_entry(input) };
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
    exact(&case.function, &spec, &contract, ExactLimits::default())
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
    } else if case.is_pure() && case.returns_only() {
        Some(Kind::Concrete)
    } else {
        Some(Kind::Tv)
    }
}

fn ram_eligible(case: &Case) -> bool {
    // Called only for acyclic translation-validation cases. A Memory shape can
    // generate no memory ops; loop unrolling is exercised separately in ir-sat.
    matches!(case.shape, Shape::Memory | Shape::Device)
        && case.function.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_)))
}

fn ram_translation_validation(case: &Case, canonical: &Function) -> Result<(), String> {
    match verify_ram_equivalence(&case.function, canonical, &RamContract::default(), RamLimits::default())? {
        None => Ok(()),
        Some(cex) => Err(format!("counterexample: {cex:#?}\ncanonical:\n{canonical}")),
    }
}

/// An SMT-LIB2 query whose `unsat` confirms the interpreter's returned values.
fn concrete_smt_query(case: &Case, input: &Input, returned: &[Bits]) -> Result<String, String> {
    let mut constant = case.function.clone();
    constant.blocks = vec![Block {
        params: Vec::new(),
        insts: Vec::new(),
        term: Term::Return(returned.iter().cloned().map(Operand::Imm).collect()),
    }];
    smt::equivalence(&specialize(&case.function, &input.args), &constant)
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
    /// SAT-oracle runs of functions with floating-point operations.
    sat_float: usize,
    fp_completion: Count,
    fp_traps: usize,
    ram_tv: Count,
    sat_smt_concrete: Count,
    sat_smt_tv: Count,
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
    /// Every oracle agreed wherever it was eligible, both JIT paths ran every
    /// input, and the fast-window JIT reached its window directly at least once.
    fn assert_agreement(&self) {
        let mut rows = vec![
            ("cranelift", self.native),
            ("cranelift-fast", self.native_fast),
            ("sat-exact", self.sat),
            ("sat-fp-completion", self.fp_completion),
            ("sat-ram-tv", self.ram_tv),
            ("sat-smt-concrete", self.sat_smt_concrete),
            ("sat-smt-tv", self.sat_smt_tv),
        ];
        if self.solved {
            rows.extend([("z3-concrete", self.z3_concrete), ("z3-tv", self.z3_tv), ("lean", self.lean)]);
        }
        for (name, count) in rows {
            assert_eq!(count.agreeing, count.eligible, "{name}: agreeing runs");
        }
        assert_eq!((self.native.eligible, self.native_fast.eligible), (self.runs, self.runs));
        // A corpus without fast-window accesses has nothing to check here; the
        // offline test requires that its corpus has some.
        assert!(self.fast_accesses == 0 || self.fast_callbacks < self.fast_accesses, "no direct fast-window access");
    }

    fn report(&self, label: &str, seed: u64) -> String {
        let row = |name: &str, count: Count, unit: &str| {
            let agreeing = if self.solved || !matches!(name, "z3-concrete" | "z3-tv" | "lean") {
                count.agreeing.to_string()
            } else {
                "not run".into()
            };
            format!("\n  {name:<16} {:>8} {agreeing:>9}  {unit}", count.eligible)
        };
        let all = Count { eligible: self.runs, agreeing: self.runs };
        format!(
            "{label} seed={seed:#x}: {} cases {:?}, {} concrete runs\n  {:<16} {:>8} {:>9}{}{}{}{}{}{}{}{}{}{}{}\n  \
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
            row("sat-exact", self.sat, &format!("returning runs ({} with float; no host events)", self.sat_float)),
            row("sat-fp-completion", self.fp_completion, &format!("fixed-input queries ({} trapping)", self.fp_traps)),
            row("sat-ram-tv", self.ram_tv, "queries, one per eligible memory/device function"),
            row("sat-smt-concrete", self.sat_smt_concrete, "queries, one per event-free acyclic run (offline)"),
            row("sat-smt-tv", self.sat_smt_tv, "queries, one per acyclic function (offline)"),
            row("z3-concrete", self.z3_concrete, "queries, one per event-free acyclic run"),
            row("z3-tv", self.z3_tv, "queries, one per acyclic function (f == canonicalize(f))"),
            row("lean", self.lean, &format!("runs ({} cases, {} exits or faults; no float or devices)", self.lean_cases, self.lean_steps)),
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
    let kind = smt_kind(case);
    let canonical = (kind == Some(Kind::Tv)).then(|| {
        ir_passes::canonical_body(&case.function, &ir_passes::CANONICAL)
            .unwrap_or_else(|e| fail(case, &case.inputs[0], "canonicalize", &e))
    });
    if let Some(canonical) = &canonical
        && ram_eligible(case)
    {
        tally.ram_tv.check(|| {
            ram_translation_validation(case, canonical)
                .unwrap_or_else(|e| panic!("RAM translation validation failed: {e}\n{}", case.describe()));
        });
    }
    let plain = Native::compile(&case.function)
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift compile", &e));
    let fast = Native::compile_with(&case.function, CompileOptions { fast_regions: 1 })
        .unwrap_or_else(|e| fail(case, &case.inputs[0], "cranelift fast compile", &e));
    let lean = !case.has_float() && !case.has_device_events();
    tally.lean_cases += usize::from(lean);
    let mut queries = Vec::new();
    let mut traces = Vec::new();
    for (j, input) in case.inputs.iter().enumerate() {
        let expected = reference(case, input);
        if let Some(error) = expected.trace.iter().find_map(|s| s.exit.as_ref().err())
            && !(case.shape == Shape::Fault && (error.starts_with("misaligned access") || error.starts_with("wrapped access")))
        {
            fail(case, input, "generator (unexpected reference fault)", error);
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
        if case.has_float() {
            let completed = match expected.trace[0].exit {
                Ok(Exit::Return(_)) => true,
                Ok(Exit::Trap(TrapReason::FpSubnormal | TrapReason::FpRoundingMode)) => false,
                ref other => fail(case, input, "generator (unexpected FP outcome)", other),
            };
            tally.fp_traps += usize::from(!completed);
            tally.fp_completion.check(|| match sat_fp_completes(&case.function, input) {
                Ok(symbolic) if symbolic == completed => {}
                other => fail(case, input, "SAT FP completion predicate", &(other, completed)),
            });
        }
        let returned = matches!(expected.trace[0].exit, Ok(Exit::Return(_)));
        if sat_eligible(case) && returned && j < sat_inputs {
            tally.sat_float += usize::from(case.has_float());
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
            let text = match kind {
                Kind::Concrete => concrete_smt_query(case, input, returned),
                Kind::Tv => smt::equivalence(&case.function, canonical.as_ref().expect("TV query")),
            }.unwrap_or_else(|e| fail(case, input, "SMT-LIB2 exporter", &e));
            match kind {
                Kind::Concrete => tally.z3_concrete.eligible += 1,
                Kind::Tv => tally.z3_tv.eligible += 1,
            }
            let count = match kind {
                Kind::Concrete => &mut tally.sat_smt_concrete,
                Kind::Tv => &mut tally.sat_smt_tv,
            };
            count.check(|| match sat_smt_status(&text) {
                Ok("unsat") => {}
                other => fail(case, input, &format!("sat-smt ({kind:?} query)"), &other),
            });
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
    tally.assert_agreement();
    assert!(tally.sat.eligible >= OFFLINE_CASES / Shape::ALL.len() * 5);
    assert!(tally.fp_completion.agreeing > 0);
    assert!(tally.ram_tv.agreeing > tally.shapes[Shape::Device.name()], "RAM oracle must cover memory and devices");
    assert!(tally.z3_concrete.eligible > 0 && tally.z3_tv.eligible > 0);
    // Every emitted query was solved offline, and proved `unsat`.
    assert_eq!(
        (tally.sat_smt_concrete.agreeing, tally.sat_smt_tv.agreeing),
        (tally.z3_concrete.eligible, tally.z3_tv.eligible)
    );
    // The corpus reaches the fast window, so `assert_agreement` saw direct accesses.
    assert!(tally.fast_accesses > 0);
}

#[test]
fn event_fault_and_fp_oracle_smoke() {
    let mut tally = Tally::default();
    for (index, shape) in [(8, Shape::Float), (9, Shape::Device), (10, Shape::Fault)] {
        let case = generate(DEEP_SEED, index);
        assert_eq!(case.shape, shape);
        let (_, traces) = pure_rust(&case, &mut tally, case.inputs.len());
        match shape {
            Shape::Float => assert_eq!(tally.fp_completion.agreeing, case.inputs.len()),
            Shape::Device => {
                assert!(traces.iter().all(|t| t[0].peripherals.len() == 3));
                assert_eq!(tally.ram_tv.agreeing, 1);
            }
            Shape::Fault => assert!(traces.iter().any(|t| t[0].exit.is_err())),
            Shape::Straight | Shape::Diamond | Shape::Loop | Shape::Memory | Shape::Registers
            | Shape::Call | Shape::Trap | Shape::Input => unreachable!("not a smoke fixture"),
        }
    }
    assert!(tally.fast_accesses > 0);
    tally.assert_agreement();
}

#[test]
fn ram_oracle_kills_pre_barrier_register_mutant() -> Result<(), String> {
    let case = generate(DEEP_SEED, 9);
    assert_eq!(case.shape, Shape::Device);
    let reg = RegId(0);
    let mut left = case.function.clone();
    let insts = &mut left.blocks[0].insts;
    let barrier = insts.iter().position(|i| matches!(i.op, Op::Barrier(_)))
        .expect("generated device case has a barrier");
    let value = Bits::from_u64(Width::B32, 0);
    insts.insert(barrier, Inst {
        results: Vec::new(),
        op: Op::WriteReg(reg, value.width()),
        args: vec![Operand::Imm(value.clone())],
    });
    let mut right = left.clone();
    right.blocks[0].insts[barrier].args[0] = Operand::Imm(flip_low_bit(&value));

    let cex = verify_ram_equivalence(&left, &right, &RamContract::default(), RamLimits::default())?
        .unwrap_or_else(|| panic!("RAM oracle missed a pre-barrier register change\n{}", case.describe()));
    assert_eq!(cex.left.events, cex.right.events);
    assert_eq!(cex.left.exit, cex.right.exit);
    assert_eq!(cex.left.registers, cex.right.registers);
    assert_eq!(cex.left.memory, cex.right.memory);
    let ordinal = cex.left.events.iter().position(|(kind, _)| matches!(kind, ObservationKind::Barrier(_)))
        .expect("replay reaches the barrier");
    assert_eq!(cex.left.host_state[&ordinal].registers[&reg], value);
    assert_eq!(cex.right.host_state[&ordinal].registers[&reg], flip_low_bit(&value));
    Ok(())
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
        TrapReason::FpControlState => ".fpControlState".into(),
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
    let outcome = if trace.iter().any(|snapshot| snapshot.exit.is_err()) {
        "none".into()
    } else {
        format!("some {}", lean_list(trace, lean_final))
    };
    format!(
        "example : fuzzTrace {name} {} {} {} = {outcome} := by decide\n",
        lean_list(&input.args, word),
        lean_cells(&input.registers),
        lean_memory(&input.fast, &input.slow),
    )
}

/// What a Lean source checks: one `example` per run, over every exit.
#[derive(Debug, Default, Eq, PartialEq)]
struct LeanCounts {
    cases: usize,
    runs: usize,
    exits: usize,
}

fn lean_source(cases: &[(&Case, &[Vec<Snapshot>])]) -> (String, LeanCounts) {
    let mut source = String::from(ir_lean::PRELUDE);
    for (case, _) in cases {
        let definition = ir_lean::definition(&case.function, &format!("case{}", case.index))
            .unwrap_or_else(|e| panic!("Lean export: {e}\n{}", case.describe()));
        source.push_str(&definition);
    }
    source.push_str("\nend CustomIR\n");
    source.push_str(ir_lean::SEMANTICS);
    source.push_str(&lean_host());
    let mut counts = LeanCounts::default();
    for (case, traces) in cases {
        assert_eq!(case.inputs.len(), traces.len(), "case {}: one trace per input", case.index);
        counts.cases += 1;
        for (j, (input, trace)) in case.inputs.iter().zip(*traces).enumerate() {
            counts.runs += 1;
            counts.exits += trace.len();
            let _ = writeln!(source, "-- case {} input {j}", case.index);
            source.push_str(&lean_example(&format!("case{}", case.index), input, trace));
        }
    }
    (source, counts)
}

/// Run `command` with `input` on stdin. A second thread writes while the output
/// drains, so neither process can block on a full pipe.
fn run_piped(command: &mut Command, input: &str) -> Result<std::process::Output, String> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start {:?}: {e}", command.get_program()))?;
    let mut stdin = child.stdin.take().ok_or("no stdin pipe")?;
    std::thread::scope(|scope| {
        let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
        let output = child.wait_with_output().map_err(|e| e.to_string())?;
        let written = writer.join().map_err(|_| "stdin writer panicked".to_string())?;
        // A process that stopped reading reports its own failure below.
        if let Err(error) = written && output.status.success() {
            return Err(format!("writing stdin: {error}"));
        }
        Ok(output)
    })
}

fn run_lean(source: &str) -> Result<(), String> {
    let lean = std::env::var_os("LEAN_BIN").unwrap_or_else(|| "lean".into());
    // Run from ir-lean so elan selects its pinned toolchain.
    let output = run_piped(
        Command::new(&lean).arg("--stdin").current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-lean")),
        source,
    )?;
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
/// executable). Each query must answer with its own marker and one status, in
/// order, and nothing else.
fn z3_statuses(queries: &[&str]) -> Result<Vec<String>, String> {
    let z3 = std::env::var("IR_FUZZ_Z3").unwrap_or_else(|_| "z3".into());
    let mut script = String::new();
    for (i, query) in queries.iter().enumerate() {
        let _ = write!(script, "(echo \"query {i}\")\n{query}\n(reset)\n");
    }
    let output = run_piped(Command::new(&z3).args(["-in", "-smt2", "-t:60000"]), &script)?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    let failed = |why: String| {
        format!("{z3:?} {why} ({}):\n{stdout}{}", output.status, String::from_utf8_lossy(&output.stderr))
    };
    if !output.status.success() {
        return Err(failed("failed".into()));
    }
    let mut lines = stdout.lines();
    let mut statuses = Vec::with_capacity(queries.len());
    for i in 0..queries.len() {
        let marker = lines.next();
        if marker != Some(format!("query {i}").as_str()) {
            return Err(failed(format!("answered {marker:?} where the marker of query {i} belongs")));
        }
        match lines.next() {
            Some(status @ ("sat" | "unsat" | "unknown")) => statuses.push(status.to_owned()),
            other => return Err(failed(format!("answered query {i} with {other:?}"))),
        }
    }
    if let Some(extra) = lines.next() {
        return Err(failed(format!("printed {extra:?} after the last query")));
    }
    Ok(statuses)
}

/// The offline `sat-smt` answer to one exported query (`sat`, `unsat` or `unknown`).
fn sat_smt_status(query: &str) -> Result<&'static str, String> {
    match ir_sat::smtlib::solve(query)?.as_slice() {
        [answer] => Ok(answer.word()),
        other => Err(format!("expected one check-sat answer, got {other:?}")),
    }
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
    let statuses = z3_statuses(&texts).unwrap_or_else(|error| {
        // Isolate the first failing query for its case, input and kind.
        for query in &queries {
            if let Err(detail) = z3_statuses(&[&query.text]) {
                panic!(
                    "Z3 failed: {detail}\nseed={seed:#x} case={} input={:?} kind={:?}\n{}",
                    query.case, query.input, query.kind, cases[query.case].describe()
                );
            }
        }
        panic!("Z3 batch failed but no single query did:\n{error}");
    });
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
    // Lean does not model floating point or device/barrier events.
    let batch: Vec<(&Case, &[Vec<Snapshot>])> = cases.iter().zip(&traces)
        .filter(|(c, _)| !c.has_float() && !c.has_device_events())
        .map(|(c, t)| (c, t.as_slice()))
        .collect();
    let (source, checked) = lean_source(&batch);
    if let Err(error) = run_lean(&source) {
        // Isolate the first disagreeing case for a one-command reproduction.
        for item in &batch {
            if let Err(detail) = run_lean(&lean_source(std::slice::from_ref(item)).0) {
                panic!("Lean semantics disagrees with ir-eval:\n{detail}\n{}", item.0.describe());
            }
        }
        panic!("Lean batch failed but no single case did:\n{error}");
    }
    // Every eligible run, case and exit was an example the kernel checked.
    assert_eq!(checked, LeanCounts { cases: tally.lean_cases, runs: tally.lean.eligible, exits: tally.lean_steps });
    tally.lean.agreeing = checked.runs;
    eprintln!("{}", tally.report("deep", seed));
    tally.assert_agreement();
}

#[test]
#[ignore = "requires Lean 4 (elan) and the z3 CLI (or IR_FUZZ_Z3)"]
fn deep_solver_controls_are_killed() {
    let killed = deep_mutant_controls(env_number("IR_FUZZ_SEED", DEEP_SEED));
    eprintln!("deep mutant controls killed: {killed}/2 (z3 and sat-smt concrete constant, lean later-input call exit)");
}

/// The two solver mutants, on their own cases of the seed's stream so that any
/// `IR_FUZZ_CASES` leaves them reachable: a wrong concrete return constant must be
/// `sat` for Z3, and a corrupted exit trace must fail Lean's kernel check.
fn deep_mutant_controls(seed: u64) -> usize {
    let candidates = || (0..CONTROL_SEARCH).map(move |index| {
        let case = generate(seed, index);
        let traces: Vec<_> = case.inputs.iter().map(|input| reference(&case, input).trace).collect();
        (case, traces)
    });
    let (case, trace) = candidates()
        .filter(|(c, _)| smt_kind(c) == Some(Kind::Concrete))
        .find(|(_, t)| matches!(&t[0][0].exit, Ok(Exit::Return(values)) if !values.is_empty()))
        .expect("a concrete-query case");
    let input = &case.inputs[0];
    let Ok(Exit::Return(mut values)) = trace[0][0].exit.clone() else { unreachable!("selected above") };
    values[0] = flip_low_bit(&values[0]);
    let wrong = concrete_smt_query(&case, input, &values).expect("mutant query");
    let status = z3_statuses(&[&wrong]).expect("Z3 mutant");
    assert_eq!(status, ["sat"], "Z3 accepted a wrong return constant\n{}", case.describe());
    assert_eq!(sat_smt_status(&wrong), Ok("sat"), "sat-smt accepted a wrong return constant\n{}", case.describe());

    // Corrupt the final exit of a later input's multi-exit (call) trace: Lean must
    // reject exactly that example, which needs every input and every exit checked.
    let (case, trace, j) = candidates()
        .filter(|(c, _)| !c.has_float())
        .find_map(|(c, t)| (1..t.len()).find(|&j| t[j].len() > 1).map(|j| (c, t, j)))
        .expect("a Lean case whose later input takes a call");
    let mut corrupted = trace.clone();
    let last = corrupted[j].last_mut().expect("nonempty trace");
    let (&reg, value) = last.regs.iter().next().expect("registers");
    last.regs.insert(reg, flip_low_bit(value));
    let (source, _) = lean_source(&[(&case, corrupted.as_slice())]);
    let marker = format!("-- case {} input {j}", case.index);
    let line = source.lines().position(|l| l == marker).expect("example marker") + 2;
    let error = run_lean(&source).expect_err("Lean accepted a corrupted call-continuation exit");
    assert!(
        error.contains(&format!(":{line}:")) && error.contains("decide"),
        "Lean must reject the corrupted example at line {line} by `decide`:\n{error}\n{}",
        case.describe()
    );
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

/// A JIT built from `mutant` (or, with `Detached`, the original wiring) completes
/// every exit of some input and still disagrees with the reference run of the
/// original: an execution error is not a semantic kill.
fn native_kills(case: &Case, mutant: Option<Function>, window: Window) -> bool {
    let faulty = with(case, mutant.unwrap_or_else(|| case.function.clone()));
    let options = CompileOptions { fast_regions: usize::from(window != Window::Callbacks) };
    let Ok(jit) = Native::compile_with(&faulty.function, options) else { return false };
    case.inputs.iter().any(|input| {
        let trace = native(&faulty, input, &jit, window).trace;
        trace.iter().all(|snapshot| snapshot.exit.is_ok()) && trace != reference(case, input).trace
    })
}

/// The SAT oracle returns a counterexample for `mutant` against the reference
/// run of the original; a budget or export error is not a kill.
fn sat_kills(case: &Case, mutant: Function) -> bool {
    let faulty = with(case, mutant);
    case.inputs.iter().any(|input| {
        matches!(sat_verdict(&faulty, input, &reference(case, input).trace[0]), Ok(Verdict::Counterexample(_)))
    })
}

type Row = (&'static str, &'static str, fn(&Case) -> Option<bool>);

const MUTANTS: [Row; 13] = [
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
    ("fp rounding mode", "ir-sat", |case| {
        if !sat_eligible(case) { return None; }
        let mutant = rewrite(&case.function, |inst| {
            let Op::Fp(_) = inst.op else { return None };
            let Some(Operand::Imm(mode)) = inst.args.last() else { return None };
            let mut args = inst.args.clone();
            *args.last_mut()? = Operand::Imm(Bits::from_u64(Width::B3, mode.low_u64() ^ 1));
            Some(Inst { args, ..inst.clone() })
        })?;
        Some(sat_kills(case, mutant))
    }),
    ("wrong concrete return constant", "sat-smt", |case| {
        if smt_kind(case) != Some(Kind::Concrete) { return None; }
        let input = &case.inputs[0];
        let Ok(Exit::Return(mut values)) = reference(case, input).trace[0].exit.clone() else { return None };
        let first = values.first_mut()?;
        *first = flip_low_bit(first);
        let wrong = concrete_smt_query(case, input, &values).ok()?;
        Some(sat_smt_status(&wrong) == Ok("sat"))
    }),
    ("perturbed function vs canonical L1", "sat-smt", |case| {
        if smt_kind(case) != Some(Kind::Tv) { return None; }
        let mutant = perturb(&case.function, |inst| bit(inst.results[0].width, 0))?;
        let query = smt::equivalence(&case.function, &ir_passes::canonical_body(&mutant, &ir_passes::CANONICAL).ok()?).ok()?;
        Some(sat_smt_status(&query) == Ok("sat"))
    }),
    ("input stream source", "cranelift", |case| {
        let mutant = rewrite(&case.function, |inst| {
            let Op::ReadInput(source, width) = inst.op else { return None };
            Some(Inst { op: Op::ReadInput(source ^ 1, width), ..inst.clone() })
        })?;
        Some(native_kills(case, Some(mutant), Window::Callbacks))
    }),
    ("unused duplicate input read", "cranelift", |case| {
        let mut g = case.function.clone();
        // The original already executes this request on every returning path.
        let op = g.blocks[0].insts.iter().find_map(|i| {
            matches!(i.op, Op::ReadInput(..)).then(|| i.op.clone())
        })?;
        let Op::ReadInput(_, width) = op else { unreachable!() };
        let mut id = next_id(&g);
        for b in &mut g.blocks {
            if matches!(b.term, Term::Return(_)) {
                b.insts.push(Inst { results: vec![Binding { id, width }], op: op.clone(), args: Vec::new() });
                id.0 += 1;
            }
        }
        Some(native_kills(case, Some(g), Window::Callbacks))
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

#[test]
fn fp_completion_mutant_controls() -> Result<(), String> {
    let f = ir_core::text::parse("fn @fp_completion(%x: bv32, %mode: bv3) -> () {
        entry:
            %unused: bv32, %flags: bv5 = fadd[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=on] %x, %x, %mode
            ret
    }")?;
    let case = with(&generate(OFFLINE_SEED, 8), f);
    for (x, mode, reason) in [
        (0x3f80_0000, 0, None),
        (0x3f80_0000, 7, Some(TrapReason::FpRoundingMode)),
        (1, 0, Some(TrapReason::FpSubnormal)),
    ] {
        let mut input = case.inputs[0].clone();
        input.args = vec![Bits::from_u64(Width::B32, x), Bits::from_u64(Width::B3, mode)];
        let concrete = reference(&case, &input);
        assert_eq!(concrete.trace[0].exit, Ok(reason.map_or_else(|| Exit::Return(Vec::new()), Exit::Trap)));
        assert_eq!(sat_fp_completes(&case.function, &input)?, reason.is_none());
        let mutant = rewrite(&case.function, |inst| {
            let Op::Fp(mut fp) = inst.op else { return None };
            fp.policy.trap_subnormal = false;
            let mut args = inst.args.clone();
            *args.last_mut()? = Operand::Imm(Bits::from_u64(Width::B3, if reason.is_none() { 7 } else { 0 }));
            Some(Inst { op: Op::Fp(fp), args, ..inst.clone() })
        }).expect("FP policy and mode mutant is verified");
        assert_ne!(sat_fp_completes(&mutant, &input)?, reason.is_none(), "completion mutant survived: {reason:?}");
    }
    Ok(())
}

#[test]
fn simd_wide_and_fp_three_oracle_parity() -> Result<(), String> {
    let programs = [
        // Wide extract + concat + odd width + lane_map + byte_select + align=1 16B mem.
        ir_core::text::parse(
            "fn @wide_simd(%ptr: bv64, %idx: bv128) -> bv128 {
            entry:
                %raw: bv128 = read_mem[bv128, le, align=1] %ptr
                %lo: bv64 = extract[0, bv64] %raw
                %hi: bv64 = extract[64, bv64] %raw
                %mix: bv128 = concat %lo, %hi
                %added: bv128 = lane_map[bv32, add] %raw, %mix
                %shuf: bv128 = byte_select %added, %idx
                %slice: bv96 = extract[13, bv96] %shuf
                %top: bv32 = extract[96, bv32] %shuf
                %rebuilt: bv128 = concat %top, %slice
                write_mem[bv128, le, align=1] %ptr, %rebuilt
                ret %rebuilt
            }",
        )?,
        // AVX2 256-bit unaligned load/xor/store.
        ir_core::text::parse(
            "fn @wide_avx2(%ptr: bv64, %k: bv256) -> bv256 {
            entry:
                %raw: bv256 = read_mem[bv256, le, align=1] %ptr
                %sum: bv256 = lane_map[bv64, add] %raw, %k
                %xr: bv256 = xor %sum, %raw
                write_mem[bv256, le, align=1] %ptr, %xr
                ret %xr
            }",
        )?,
        // FP FMA + add with dynamic rounding mode.
        ir_core::text::parse(
            "fn @fp_fma(%a: bv32, %b: bv32, %c: bv32, %mode: bv3) -> (bv32, bv5) {
            entry:
                %p: bv32, %f1: bv5 = ffma[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=off] %a, %b, %c, %mode
                %s: bv32, %f2: bv5 = fadd[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=off] %p, %a, %mode
                %flags: bv5 = or %f1, %f2
                ret %s, %flags
            }",
        )?,
    ];
    let base_case = generate(OFFLINE_SEED, 0);
    for (idx, func) in programs.iter().enumerate() {
        let interp = Executable::new(func)?;
        let jit_cb = Native::compile(func)?;
        let jit_fast = Native::compile_with(func, CompileOptions { fast_regions: 1 })?;
        for seed in 0..8u64 {
            let mut input = base_case.inputs[0].clone();
            // Ensure unaligned 256-bit accesses (offset 0..5 + 32B) fit strictly inside the fast window.
            input.fast.resize(40, 0x5a);
            input.args = match idx {
                0 => vec![
                    Bits::from_u64(Width::B64, FAST_BASE + (seed % 7)),
                    Bits::from_le_bytes(
                        Width::new(128).expect("128"),
                        &(0..16u8).map(|i| i.wrapping_mul(17).wrapping_add(seed as u8)).collect::<Vec<_>>(),
                    ),
                ],
                1 => vec![
                    Bits::from_u64(Width::B64, FAST_BASE + (seed % 5)),
                    Bits::from_le_bytes(
                        Width::new(256).expect("256"),
                        &(0..32u8).map(|i| i.wrapping_mul(13).wrapping_add(seed as u8)).collect::<Vec<_>>(),
                    ),
                ],
                _ => vec![
                    Bits::from_u64(Width::B32, 0x3f80_0000_u64.wrapping_add(seed * 0x0010_0001)),
                    Bits::from_u64(Width::B32, 0x4000_0000_u64.wrapping_add(seed * 0x0007_0003)),
                    Bits::from_u64(Width::B32, 0xbf80_0000_u64 ^ (seed * 0x0001_2345)),
                    Bits::from_u64(Width::B3, seed & 3),
                ],
            };
            let expected = drive(&input, Window::Callbacks, |h| interp.start(&input.args)?.run(h, BLOCK_BUDGET as usize));
            let cb = drive(&input, Window::Callbacks, |h| jit_cb.start(&input.args)?.run(h, BLOCK_BUDGET));
            let fast = drive(&input, Window::Direct, |h| jit_fast.start(&input.args)?.run_fast(h, BLOCK_BUDGET));
            assert_eq!(cb.trace, expected.trace, "program {idx} seed {seed}: cb != interp");
            assert_eq!(fast.trace, expected.trace, "program {idx} seed {seed}: fast != interp");
            assert!(
                fast.trace.iter().all(|snap| matches!(snap.exit, Ok(Exit::Return(_)))),
                "program {idx} seed {seed}: expected successful return, got {:?}",
                fast.trace
            );
            if idx < 2 {
                assert_eq!(fast.fast_callbacks, 0, "program {idx} seed {seed}: expected 0 fast callbacks");
            }
        }
    }
    Ok(())
}
