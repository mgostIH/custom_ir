//! Real ELF decoder/replay companion for discovery_utf8_continuations.rs.
#![forbid(unsafe_code)]

use arch_common::{Lifter, Window, abi::SYSV, registers::x86};
use arch_x86::{
    UNDEFINED_FLAGS, X86,
    feature::{self, FeatureLifter, FeatureReq, InstructionClass},
};
use ir_core::{
    ast::{Bits, BlockId, Op, Operand, RegId, Term as ExitTerm, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step, memory::Ram};
use ir_image::{LoadedExecutable, elf};
use ir_sat::{
    discovery::{
        ContinuationInterface, ContinuationMemory, Experiment, ExtraByteTreatment, FinishCompiler,
        FinishError, FrozenDfa, LearningBudget, PaddingPolicy, SignatureClassifier, SignatureTable,
        StateId, WordArena, strict_utf8_dfa,
    },
    proof::{AttemptBudget, BvVal, Exhaustion, Peaks, Solver, Work},
    receipt::{MachineKind, Program},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    mem::size_of_val,
    path::{Path, PathBuf},
};

const SP: u64 = 0x218;
const DATA: u64 = 0x403; // Always unaligned; the mapping ends exactly at DATA+n.
const RET: u64 = 0x401000;
const SSSE3: u64 = 1 << feature::CPUID_1_ECX_SSSE3_BIT;
const FUEL: usize = 200_000;

struct Image {
    elf: elf::Executable,
    symbols: BTreeMap<String, (u64, u64)>,
}

fn admitted(class: &InstructionClass, vector: bool) -> bool {
    *class == InstructionClass::BaselineSafe
        || (vector && *class == InstructionClass::Guarded(FeatureReq::Ssse3))
}

impl Image {
    fn load(path: &Path) -> Self {
        let bytes = fs::read(path).expect("ELF fixture");
        let elf = elf::Executable::load(&bytes, None).expect("fixed x86-64 ELF");
        let symbols = elf::link_symbols(&bytes)
            .expect("static symbols")
            .into_iter()
            .map(|symbol| (symbol.name.to_owned(), (symbol.address, symbol.size)))
            .collect();
        Self { elf, symbols }
    }

    fn address(&self, symbol: &str) -> Address {
        Address {
            context: x86::LONG,
            pc: self.symbols[symbol].0,
        }
    }

    fn lift(&self, symbol: &str, lifter: &impl Lifter, audit: bool) -> Program {
        let entry = self.address(symbol);
        let size = self.symbols[symbol].1 as usize;
        let stop = entry.pc + size as u64;
        let text = &self.elf.bytes(entry.pc).expect("function bytes")[..size];
        assert!(stop <= self.elf.code_end(entry.pc).expect("executable mapping"));
        let mut padding = BTreeSet::new();
        if audit {
            let vector = symbol == "utf8_ssse3";
            let mut counts = BTreeMap::new();
            let mut end = entry.pc;
            for pc in arch_x86::instruction_starts(text, entry.pc) {
                assert_eq!(pc, end);
                let window = Window {
                    address: Address {
                        context: x86::LONG,
                        pc,
                    },
                    bytes: &text[(pc - entry.pc) as usize..],
                };
                let (len, formatted) = X86.format_instruction(window).expect("decoded instruction");
                let (code, class) = feature::classify(window).expect("feature inventory");
                let mnemonic = formatted.split_whitespace().next().expect("mnemonic");
                if mnemonic == "nop" && !admitted(&class, vector) {
                    // GCC can force an aligned inner loop even with alignment
                    // disabled. MULTIBYTENOP is not a modeled baseline feature.
                    // Exclude only padding proved unreachable by the L0 linker.
                    padding.insert(window.address);
                } else {
                    assert!(admitted(&class, vector), "{pc:#x}: {code:?} {class:?}");
                }
                if matches!(mnemonic, "pshufb" | "palignr") {
                    assert_eq!(class, InstructionClass::Guarded(FeatureReq::Ssse3));
                }
                assert_ne!(mnemonic, "ptest");
                assert!(!formatted.contains("ymm") && !formatted.contains("zmm"));
                if !vector {
                    assert!(!formatted.contains("xmm"));
                }
                *counts.entry(mnemonic.to_owned()).or_insert(0usize) += 1;
                end += len as u64;
            }
            assert_eq!(end, stop, "audited complete symbol");
            if vector {
                for op in [
                    "pshufb", "palignr", "pcmpeqb", "pcmpgtb", "psubusb", "psrlw", "pandn",
                    "pmovmskb",
                ] {
                    assert!(counts.contains_key(op), "missing {op}: {counts:?}");
                }
                assert!(counts["pshufb"] >= 3 && counts["palignr"] >= 3);
            }
            println!(
                "{symbol}: {} bytes, {} instructions, {counts:?}",
                size,
                counts.values().sum::<usize>()
            );
        }
        // Follow only real static exits. Alignment NOPs in unreachable gaps
        // are audited above, but must not be added as reachable windows.
        let mut pending = vec![entry];
        let mut starts = BTreeSet::new();
        while let Some(at) = pending.pop() {
            if !starts.insert(at) {
                continue;
            }
            assert!((entry.pc..stop).contains(&at.pc));
            assert!(
                !padding.contains(&at),
                "reachable nonbaseline NOP at {at:?}"
            );
            let unit = self
                .elf
                .decode(at, Some(stop), lifter)
                .expect("ELF lift")
                .expect("code");
            assert!(
                !unit.function.blocks.iter().any(|b| matches!(
                    b.term,
                    ExitTerm::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                )),
                "unsupported instruction at {:#x}: {:?}",
                at.pc,
                X86.format_instruction(Window {
                    address: at,
                    bytes: self.elf.bytes(at.pc).expect("mapped")
                })
            );
            let (_, exits) = ir_passes::cfg::window_exits(at, &unit).expect("machine exits");
            pending.extend(exits.into_iter().map(|(_, address)| address));
        }
        let starts: Vec<_> = starts.into_iter().collect();
        let program = Program::linked(
            MachineKind::X86SysVElf64,
            &SYSV,
            lifter,
            entry.pc,
            text,
            entry,
            &starts,
        )
        .expect("linked L0");
        if audit {
            check_undefined_flags(&program);
        }
        program
    }
}

// Track every consumer of the undefined RFLAGS request, including through
// pure operations. For these originals only AF may receive a tainted value;
// require that no block reads it (nor a tainted branch/memory operand).
fn check_undefined_flags(program: &Program) {
    let mut dirty = BTreeSet::new();
    let mut reads = 0;
    for &id in program.original().reverse_postorder() {
        let block = &program.original().function().blocks[id.0 as usize];
        for inst in &block.insts {
            assert!(!matches!(inst.op, Op::ReadReg(x86::AF, _)));
            if let Op::ReadInput(source, width) = inst.op {
                assert_eq!((source, width), (UNDEFINED_FLAGS, Width::B16));
                reads += 1;
            } else if !inst
                .args
                .iter()
                .any(|arg| matches!(arg, Operand::Value(v) if dirty.contains(v)))
            {
                continue;
            } else if !inst.op.is_total_pure() {
                assert_eq!(inst.op, Op::WriteReg(x86::AF, Width::B1));
            }
            dirty.extend(inst.results.iter().map(|r| r.id));
        }
        block
            .term
            .visit_operands(|arg| assert!(!matches!(arg, Operand::Value(v) if dirty.contains(v))));
    }
    println!("{} undefined-flags sites: AF only, no read of AF", reads);
}

struct Host<'a> {
    ram: Ram,
    elf: &'a elf::Executable,
    scratch_load: Option<[u8; 16]>,
}

impl<'a> Host<'a> {
    fn new(elf: &'a elf::Executable, bytes: &[u8]) -> Self {
        let mut ram = Ram {
            bytes: vec![0xa5; DATA as usize],
            ..Ram::default()
        };
        ram.bytes[SP as usize..SP as usize + 8].copy_from_slice(&RET.to_le_bytes());
        ram.bytes.extend_from_slice(bytes);
        ram.regs
            .extend(x86::BANK.physical().map(|(r, w)| (r, Bits::from_u64(w, 0))));
        for (reg, value) in [
            (x86::RSP, SP),
            (SYSV.args[0], DATA),
            (SYSV.args[1], bytes.len() as u64),
        ] {
            ram.regs.insert(reg, Bits::from_u64(Width::B64, value));
        }
        ram.regs
            .insert(feature::ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, SSSE3));
        Self {
            ram,
            elf,
            scratch_load: None,
        }
    }

    fn reg(&self, id: RegId) -> u64 {
        self.ram.regs[&id].low_u64()
    }
    fn check_return(&self, exit: Exit) -> bool {
        assert_eq!(
            exit,
            Exit::IndirectJump(Address {
                context: x86::LONG,
                pc: RET
            })
        );
        assert_eq!(self.reg(x86::RSP), SP + 8);
        let result = self.reg(SYSV.results[0]) as u32;
        assert!(result <= 1);
        result == 1
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadInput(UNDEFINED_FLAGS, Width::B16) => {
                return Ok(Some(Bits::from_u64(Width::B16, 0xffff)));
            }
            Event::ReadMem(addr, a) => {
                let len = usize::from(a.width.bits() / 8);
                if self.elf.immutable_bytes(addr, len) {
                    assert!(addr.is_multiple_of(a.align.into()));
                    let src = &self.elf.bytes(addr).expect("numeric mapping")[..len];
                    return Ok(Some(Bits::from_le_bytes(a.width, src)));
                }
                assert!(
                    addr >= DATA || (addr >= SP - 256 && addr + len as u64 <= SP + 8),
                    "unmapped read {addr:#x}"
                );
                if addr < SP && len == 16 {
                    self.scratch_load = Some(
                        self.ram.bytes[addr as usize..][..16]
                            .try_into()
                            .expect("stack vector"),
                    );
                }
            }
            Event::WriteMem(addr, a, _) => {
                assert!(addr >= SP - 256 && addr + u64::from(a.width.bits() / 8) <= SP)
            }
            Event::Trap(_) => return Ok(None),
            _ => {}
        }
        self.ram.event(event)
    }
}

fn execute(code: &Executable<'_>, elf: &elf::Executable, bytes: &[u8]) -> bool {
    let mut host = Host::new(elf, bytes);
    let exit = code
        .start(&[])
        .expect("start")
        .run(&mut host, FUEL)
        .expect("bounded replay");
    host.check_return(exit)
}

// Stop on the actual recurrent instruction entry, not any micro-block that
// happens to carry its PC. An early rejecting scalar return denotes the sink.
fn reach<'a>(
    code: &Executable<'_>,
    elf: &'a elf::Executable,
    bytes: &[u8],
    cut: BlockId,
    consumed: usize,
) -> Option<Host<'a>> {
    let mut host = Host::new(elf, bytes);
    let mut run = code.start(&[]).expect("start");
    for _ in 0..FUEL {
        if matches!(run.site(), Some(Site::Inst(b, 0) | Site::Term(b)) if b == cut)
            && host.reg(SYSV.args[0]) == DATA + consumed as u64
        {
            assert_eq!(host.reg(SYSV.args[1]), (bytes.len() - consumed) as u64);
            return Some(host);
        }
        if let Step::Exit(exit) = run.step(&mut host).expect("step to cut") {
            assert!(!host.check_return(exit), "unexpected early acceptance");
            return None;
        }
    }
    panic!("cut fuel exhausted")
}

fn scalar_closure(
    code: &Executable<'_>,
    elf: &elf::Executable,
    cut: BlockId,
    dfa: &FrozenDfa,
    arena: &WordArena,
) {
    let projected = |bytes: &[u8]| {
        reach(code, elf, bytes, cut, bytes.len())
            .map(|host| [RegId(2), RegId(1), RegId(0)].map(|r| host.reg(r) as u32))
    };
    let states: Vec<_> = dfa
        .dfa()
        .access_words
        .iter()
        .map(|&id| projected(arena.get(id).expect("access")))
        .collect();
    assert_eq!(
        states.iter().collect::<BTreeSet<_>>().len(),
        dfa.dfa().state_count()
    );
    for (q, &id) in dfa.dfa().access_words.iter().enumerate() {
        let word = arena.get(id).expect("access");
        assert_eq!(execute(code, elf, word), dfa.dfa().accepting[q]);
        for b in 0..=255u8 {
            let next = dfa.dfa().transitions[q][usize::from(b)].0 as usize;
            let extended = [word, &[b]].concat();
            assert_eq!(
                projected(&extended),
                states[next],
                "scalar state {q}, byte {b:#x}"
            );
        }
    }
}

fn differential(
    elf: &elf::Executable,
    scalar: &Executable<'_>,
    vector: &Executable<'_>,
    dfa: &FrozenDfa,
) {
    let check = |word: &[u8]| {
        let ok = std::str::from_utf8(word).is_ok();
        assert_eq!(dfa.accepts(word), ok, "DFA {word:02x?}");
        assert_eq!(execute(scalar, elf, word), ok, "scalar {word:02x?}");
        assert_eq!(execute(vector, elf, word), ok, "vector {word:02x?}");
    };
    for n in 0..=65 {
        let mut bytes = vec![b'x'; n];
        check(&bytes);
        if let Some(last) = bytes.last_mut() {
            *last = [0xc2, 0xe0, 0xed, 0xf0, 0xf4, 0xbf, 0xff][n % 7];
            check(&bytes);
        }
    }
    for b in 0..=255u8 {
        let mut word = vec![0; 15];
        word.push(b);
        match b {
            0xc2..=0xdf => word.push(0x80),
            0xe0..=0xef => word.extend([if b == 0xed { 0x9f } else { 0xa0 }, 0xbf]),
            0xf0..=0xf4 => word.extend([if b == 0xf4 { 0x8f } else { 0x90 }, 0x80, 0xbf]),
            _ => {}
        }
        check(&word);
    }
    let cases: &[&[u8]] = &[
        &[0x00],
        &[0x7f],
        &[0x80],
        &[0xbf],
        &[0xc0, 0x80],
        &[0xc1, 0xbf],
        &[0xc2, 0x80],
        &[0xdf, 0xbf],
        &[0xe0, 0x9f, 0xbf],
        &[0xe0, 0xa0, 0x80],
        &[0xed, 0x9f, 0xbf],
        &[0xed, 0xa0, 0x80],
        &[0xef, 0xbf, 0xbf],
        &[0xf0, 0x8f, 0xbf, 0xbf],
        &[0xf0, 0x90, 0x80, 0x80],
        &[0xf3, 0xbf, 0xbf, 0xbf],
        &[0xf4, 0x8f, 0xbf, 0xbf],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf5, 0x80, 0x80, 0x80],
        &[0xff],
        &[0xe1, 0xc2, 0x80],
        &[0xf1, 0x80, 0x7f, 0x80],
        &[0xc2, 0xbf, 0x80],
    ];
    for offset in [13, 14, 15] {
        for &case in cases {
            let mut bytes = vec![b'a'; offset];
            for &b in case {
                bytes.push(b);
                check(&bytes);
            }
            bytes.resize(49, b'b');
            check(&bytes); // Errors must survive later clean blocks.
        }
    }
}

fn interface<'a>(
    program: &'a Program,
    image: &Image,
    view: &'a [(u64, &'a [u8])],
    policy: PaddingPolicy,
    budget: &mut AttemptBudget,
) -> Result<ContinuationInterface<'a>, FinishError> {
    let pc = image.address("vector_cut");
    let cut = ContinuationInterface::locate(program, pc)?;
    let code = Executable::new(program.original().function()).expect("L0");
    let host = reach(&code, &image.elf, &[0; 16], cut, 16).expect("second cut");
    let memory = ContinuationMemory {
        cursor: host.reg(SYSV.args[0]),
        stack_pointer: host.reg(x86::RSP),
        return_slot: SP,
        return_pc: RET,
        readonly: view,
        padding: policy,
    };
    ContinuationInterface::recover(program, pc, memory, 3, budget)
}

fn signatures(image: &Image, program: &Program, dfa: &FrozenDfa, arena: &WordArena) {
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
    let mut solver = Solver::new();
    let numeric = LoadedExecutable::Elf(&image.elf).numeric();
    let cut = interface(
        program,
        image,
        numeric.spans(),
        PaddingPolicy::OwnedZeroedScratch { bytes: 16 },
        &mut budget,
    )
    .expect("original interface");
    assert!(
        !cut.history().contains_key(&cut.remaining()) && !cut.history().contains_key(&cut.cursor())
    );
    assert!(cut.history().contains_key(&RegId(32)) && cut.history().contains_key(&RegId(33)));
    let block = cut.cut();
    println!(
        "vector cut {block:?} at {:#x}: {:?}",
        image.address("vector_cut").pc,
        cut.history()
    );
    let slots;
    let classifier;
    {
        let mut compiler = FinishCompiler::new(cut, &mut solver, &mut budget).expect("compiler");
        assert!(matches!(
            compiler.specialize(&[1, 2, 3, 4]),
            Err(FinishError::SuffixLimit {
                requested: 4,
                limit: 3
            })
        ));
        let table =
            SignatureTable::derive(dfa, LearningBudget::default()).expect("blind separators");
        classifier =
            SignatureClassifier::compile(&mut compiler, table).expect("guarded original finishes");
        assert_eq!(
            compiler.templates().keys().copied().collect::<Vec<_>>(),
            [0, 1, 2, 3]
        );
        for (&length, finish) in compiler.templates() {
            assert_eq!(finish.suffix_slots().len(), length);
            assert!(!finish.access_checks().is_empty() && !finish.terminal_checks().is_empty());
            assert_eq!(
                finish
                    .guards()
                    .iter()
                    .filter(|(at, _)| *at == block)
                    .count(),
                1
            );
        }
        slots = compiler.input_slots().clone();
        let foreign = compiler.specialize(&[0x80, 0x80]).expect("same suffix");
        assert!(foreign.at_remaining(&Solver::new(), 1).is_none());
        let sample = compiler
            .specialize(&[0x80, 0x80])
            .expect("re-use length two");
        assert_eq!(
            sample.result(compiler.solver()),
            Some(classifier.results(compiler.solver()).expect("same arena")[2])
        );
        let Some(Experiment::Certified(checked)) = sample.at_remaining(compiler.solver(), 2) else {
            panic!("not certified")
        };
        assert_eq!(checked.cut(), block);
        assert!(std::ptr::eq(checked.program(), program));
        assert_eq!(checked.suffix(), &[0x80, 0x80]);
        let Some(Experiment::Synthetic { result }) = checked.at_remaining(compiler.solver(), 1) else {
            panic!("a spliced length is not an original continuation")
        };
        assert_eq!(
            result,
            classifier.results(compiler.solver()).expect("same arena")[2]
        );
    }
    assert_eq!(budget.spent().experiments, 8);
    assert!(classifier.defined(&Solver::new()).is_none());
    let code = Executable::new(program.original().function()).expect("L0");
    for (q, &id) in dfa.dfa().access_words.iter().enumerate() {
        let access = arena.get(id).expect("access word");
        let mut prefix = vec![0; 16 - access.len()];
        prefix.extend_from_slice(access);
        assert_eq!(dfa.run(&prefix), StateId(q as u32));
        let reached = reach(&code, &image.elf, &prefix, block, 16).expect("recurrent cut");
        let bindings: Vec<_> = slots
            .iter()
            .map(|(reg, &slot)| {
                let bits = &reached.ram.regs[reg];
                (
                    slot,
                    solver.bv(BvVal::from_le_bytes(
                        &bits.to_le_bytes(),
                        bits.width().bits().into(),
                    )),
                )
            })
            .collect();
        let results = classifier.results(&solver).expect("same arena");
        let concrete = solver.substitute_pairs(results, &bindings);
        let observed: Vec<_> = concrete
            .iter()
            .map(|&x| solver.bool_value(x).expect("ground result"))
            .collect();
        assert_eq!(
            classifier.table().classify(&observed),
            Some(StateId(q as u32))
        );
        let predicates = classifier.class_predicates(&solver).expect("same arena");
        for (i, t) in solver
            .substitute_pairs(predicates, &bindings)
            .into_iter()
            .enumerate()
        {
            assert_eq!(solver.bool_value(t), Some(i == q));
        }
        let defined = classifier.defined(&solver).expect("coverage predicate");
        let covered = solver.substitute_pairs(&[defined], &bindings)[0];
        assert_eq!(solver.bool_value(covered), Some(true));
        for (e, suffix) in classifier.table().experiments().iter().enumerate() {
            let word = [prefix.as_slice(), suffix].concat();
            let original = reach(&code, &image.elf, &word, block, 16).expect("actual prefix");
            for reg in [RegId(32), RegId(33)] {
                assert_eq!(reached.ram.regs[&reg], original.ram.regs[&reg]);
            }
            assert_eq!(execute(&code, &image.elf, &word), observed[e]);
            assert_eq!(dfa.accepts(&word), observed[e]);
        }
    }
    println!(
        "{} states, {} derived suffixes, 4 templates; work {:?}",
        dfa.dfa().state_count(),
        classifier.table().experiments().len(),
        budget.spent()
    );
}

// Unlike the XMM tail, the scalar residual has data-dependent branches and
// revisits its header for each byte. Exercise joined histories and coverage
// on the same six experiments, including early exits to the rejecting sink.
fn scalar_signatures(image: &Image, program: &Program, dfa: &FrozenDfa, arena: &WordArena) {
    let code = Executable::new(program.original().function()).expect("scalar L0");
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
    let mut s = Solver::new();
    let memory = ContinuationMemory {
        cursor: DATA + 1,
        stack_pointer: SP,
        return_slot: SP,
        return_pc: RET,
        readonly: &[],
        padding: PaddingPolicy::NoExtraReads,
    };
    let cut = ContinuationInterface::recover(
        program,
        image.address("scalar_cut"),
        memory,
        3,
        &mut budget,
    )
    .expect("scalar cut");
    let block = cut.cut();
    let slots;
    let classifier;
    {
        let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("compiler");
        let table = SignatureTable::derive(dfa, LearningBudget::default()).expect("distinguishers");
        classifier =
            SignatureClassifier::compile(&mut compiler, table).expect("joined scalar finishes");
        slots = compiler.input_slots().clone();
    }
    assert!(budget.spent().merge_cells > 0);
    for (q, &id) in dfa.dfa().access_words.iter().enumerate() {
        let word = arena.get(id).expect("access word");
        let prefix = if word.is_empty() { &[0][..] } else { word };
        let Some(host) = reach(&code, &image.elf, prefix, block, 1) else {
            assert!(classifier.table().signatures()[q].iter().all(|bit| !bit));
            continue;
        };
        let bindings: Vec<_> = slots
            .iter()
            .map(|(reg, &slot)| {
                let width = s.width(slot);
                (slot, s.bv_u64(host.reg(*reg), width))
            })
            .collect();
        let results = classifier.results(&s).expect("same arena");
        let outcomes = s.substitute_pairs(results, &bindings);
        let observed: Vec<_> = outcomes
            .iter()
            .map(|&t| s.bool_value(t).expect("concrete scalar finish"))
            .collect();
        assert_eq!(
            classifier.table().classify(&observed),
            Some(StateId(q as u32))
        );
    }
}

fn empty_ranges(image: &Image, scalar: &Program) {
    let readonly: &[(u64, &[u8])] = &[(DATA, &[1, 2, 3, 4])];
    let one_byte = PaddingPolicy::CallerProvided {
        readable_after_end: 1,
        treatment: ExtraByteTreatment::Arbitrary,
    };
    for cursor in [SP + 3, DATA + 2] {
        let recover = |limit, padding, budget: &mut AttemptBudget| {
            let memory = ContinuationMemory {
                cursor,
                stack_pointer: SP,
                return_slot: SP,
                return_pc: RET,
                readonly,
                padding,
            };
            ContinuationInterface::recover(
                scalar,
                image.address("scalar_cut"),
                memory,
                limit,
                budget,
            )
        };
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
        let cut =
            recover(0, PaddingPolicy::NoExtraReads, &mut budget).expect("empty range is disjoint");
        let mut s = Solver::new();
        let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("empty compiler");
        compiler.compile(0).expect("no suffix load");
        for (limit, padding) in [(0, one_byte), (1, PaddingPolicy::NoExtraReads)] {
            assert_eq!(
                recover(limit, padding, &mut budget).expect_err("real overlap"),
                FinishError::InvalidLayout
            );
        }
    }
}

fn finish_budgets(image: &Image, program: &Program) {
    let view = LoadedExecutable::Elf(&image.elf).numeric();
    let cut = |budget: &mut AttemptBudget| {
        interface(
            program,
            image,
            view.spans(),
            PaddingPolicy::OwnedZeroedScratch { bytes: 16 },
            budget,
        )
        .expect("original cut")
    };
    let mut baseline = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
    let mut s = Solver::new();
    let mut compiler =
        FinishCompiler::new(cut(&mut baseline), &mut s, &mut baseline).expect("compiler");
    let finish = compiler.compile(1).expect("baseline template");
    let obligations = size_of_val(finish.guards())
        + size_of_val(finish.access_checks())
        + size_of_val(finish.terminal_checks());
    let retained = baseline.peaks().retained_bytes;
    assert!(retained >= obligations as u64);
    let nodes = baseline.spent().expression_nodes;

    // Leave room for the symbolic template but no new specialization nodes.
    // Reusing the interned constant and its descendants cannot erase the debt.
    let mut budget = AttemptBudget::new(
        Work {
            expression_nodes: nodes,
            ..Work::UNLIMITED
        },
        10_000_000,
    );
    let mut s = Solver::new();
    let mut compiler =
        FinishCompiler::new(cut(&mut budget), &mut s, &mut budget).expect("compiler");
    compiler.compile(1).expect("exact node cap for template");
    let before = compiler.solver().len();
    for _ in 0..2 {
        assert_eq!(
            compiler
                .specialize(&[0x43])
                .expect_err("exhausted specialization"),
            FinishError::Exhausted(Exhaustion::BudgetExceeded("expression_nodes"))
        );
    }
    let delta = compiler.solver().len() - before;
    assert!(delta > 0);
    assert_eq!(budget.spent().expression_nodes, nodes + delta as u64);

    // Empty cache, a cap too small for the actual obligations, and enough
    // storage for just one template. Cache hits take no additional space.
    for cap in [0, retained - 1, retained] {
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000).with_peaks(Peaks {
            live_nodes: u64::MAX,
            retained_bytes: cap,
        });
        let mut s = Solver::new();
        let mut compiler =
            FinishCompiler::new(cut(&mut budget), &mut s, &mut budget).expect("compiler");
        let full = cap == retained;
        if full {
            let first = compiler.compile(1).expect("fits once").result();
            assert_eq!(compiler.compile(1).expect("cache hit").result(), first);
        }
        assert_eq!(
            compiler
                .compile(if full { 0 } else { 1 })
                .expect_err("retained cache exceeds cap"),
            FinishError::Exhausted(Exhaustion::BudgetExceeded("retained_bytes"))
        );
        assert_eq!(compiler.templates().len(), usize::from(full));
    }
}

fn scratch_layout(dir: &Path, image: &Image, code: &Executable<'_>) {
    // Check what the real tail load observes, not just the final acceptance
    // bit. Host stack bytes start nonzero; every unused lane must be cleared.
    let word = b"0123456789abcdefABCDEFGHIJKLMNOP";
    for n in 0..16 {
        let mut host = Host::new(&image.elf, &word[..16 + n]);
        let exit = code
            .start(&[])
            .expect("start")
            .run(&mut host, FUEL)
            .expect("original tail");
        assert!(host.check_return(exit));
        let mut expected = [0; 16];
        expected[..n].copy_from_slice(&word[16..16 + n]);
        assert_eq!(host.scratch_load, Some(expected));
    }

    // An initialized *different* scratch layout is legal. The low lane
    // crossing 0x80 flips which word the lifted continuation must accept.
    let image = Image::load(&dir.join("transformed"));
    let program = image.lift("utf8_ssse3", &X86, false);
    let code = Executable::new(program.original().function()).expect("transformed L0");
    let view = LoadedExecutable::Elf(&image.elf).numeric();
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
    let mut s = Solver::new();
    let cut = interface(
        &program,
        &image,
        view.spans(),
        PaddingPolicy::OwnedZeroedScratch { bytes: 16 },
        &mut budget,
    )
    .expect("transformed cut");
    let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget).expect("compiler");
    let outcomes = [0x41, 0xc1].map(|b| {
        let continuation = compiler.specialize(&[b]).expect("initialized private data");
        continuation.result(compiler.solver()).expect("same arena")
    });
    let slots = compiler.input_slots().clone();
    let bindings: Vec<_> = slots
        .values()
        .map(|&slot| {
            let width = s.width(slot);
            (slot, s.bv_zero(width))
        })
        .collect();
    let results = s.substitute_pairs(&outcomes, &bindings);
    for ((b, expected), term) in [(0x41, false), (0xc1, true)].into_iter().zip(results) {
        assert_eq!(execute(&code, &image.elf, &[b]), expected);
        assert_eq!(s.bool_value(term), Some(expected));
    }
}

fn padding_cases(dir: &Path) {
    let arbitrary = PaddingPolicy::CallerProvided {
        readable_after_end: 15,
        treatment: ExtraByteTreatment::Arbitrary,
    };
    for variant in ["padded", "unmasked"] {
        let image = Image::load(&dir.join(variant));
        let program = image.lift("utf8_ssse3", &X86, false);
        let view = LoadedExecutable::Elf(&image.elf).numeric();
        let compile = |policy, mut budget: AttemptBudget| {
            let mut s = Solver::new();
            let cut = interface(&program, &image, view.spans(), policy, &mut budget)?;
            let mut compiler = FinishCompiler::new(cut, &mut s, &mut budget)?;
            let finish = compiler.compile(1)?;
            Ok::<_, FinishError>(finish.arbitrary_inputs().len())
        };
        let budget = || AttemptBudget::new(Work::UNLIMITED, 10_000_000);
        assert!(matches!(
            compile(arbitrary, AttemptBudget::new(Work::UNLIMITED, 1)),
            Err(FinishError::Exhausted(_))
        ));
        for policy in [
            PaddingPolicy::NoExtraReads,
            PaddingPolicy::CallerProvided {
                readable_after_end: 14,
                treatment: ExtraByteTreatment::Zero,
            },
        ] {
            assert!(matches!(
                compile(policy, budget()),
                Err(FinishError::InvalidAccess(_))
            ));
        }
        if variant == "padded" {
            assert!(compile(arbitrary, budget()).expect("masked padding independent") >= 15);
        } else {
            assert_eq!(
                compile(arbitrary, budget()),
                Err(FinishError::DependsOnExtraInput)
            );
            compile(
                PaddingPolicy::CallerProvided {
                    readable_after_end: 15,
                    treatment: ExtraByteTreatment::Zero,
                },
                budget(),
            )
            .expect("caller fixes all extra bytes");
        }
    }
}

fn main() {
    let dir = PathBuf::from(std::env::args_os().nth(1).expect("fixture dir"));
    let image = Image::load(&dir.join("exact"));
    let scalar = image.lift("utf8_scalar", &X86, true);
    let vector = image.lift("utf8_ssse3", &X86, true);
    let scalar_cut = ContinuationInterface::locate(&scalar, image.address("scalar_cut"))
        .expect("scalar back edge");
    println!(
        "scalar cut {scalar_cut:?} at {:#x}",
        image.address("scalar_cut").pc
    );
    assert_eq!(
        ContinuationInterface::locate(&vector, vector.entry()),
        Err(FinishError::InvalidCut)
    );
    let ptest = [0x66, 0x0f, 0x38, 0x17, 0xc1];
    let class = feature::classify_bytes(&ptest, RET).expect("PTEST");
    assert_eq!(class, InstructionClass::Guarded(FeatureReq::Sse4_1));
    assert!(!admitted(&class, true));
    let feature_lifter = FeatureLifter::lossless();
    let denied = feature_lifter
        .lift(Window {
            address: image.elf.entry,
            bytes: &ptest,
        })
        .expect("PTEST guard");
    let mut host = Host::new(&image.elf, &[]);
    let exit = Executable::new(&denied.function)
        .expect("PTEST")
        .start(&[])
        .expect("start")
        .run(&mut host, FUEL)
        .expect("check PTEST");
    assert_eq!(exit, Exit::Trap(feature::TRAP_MISSING_SSE4_1));
    let checked = image.lift("utf8_ssse3", &feature_lifter, false);
    let checked = Executable::new(checked.original().function()).expect("guarded L0");
    assert!(execute(&checked, &image.elf, &[0x41; 33]));
    host.ram
        .regs
        .insert(feature::ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, 0));
    let exit = checked
        .start(&[])
        .expect("start")
        .run(&mut host, FUEL)
        .expect("check SSSE3");
    assert_eq!(exit, Exit::Trap(feature::TRAP_MISSING_SSSE3));
    let mut arena = WordArena::new(8, 4096);
    let mut reference = strict_utf8_dfa(&mut arena).expect("reference");
    reference.distinguishing_suffixes.truncate(1);
    let dfa = FrozenDfa::freeze_with_certificate(17, reference, &arena).expect("frozen");
    let scalar_code = Executable::new(scalar.original().function()).expect("scalar L0");
    let vector_code = Executable::new(vector.original().function()).expect("vector L0");
    scalar_closure(&scalar_code, &image.elf, scalar_cut, &dfa, &arena);
    scalar_signatures(&image, &scalar, &dfa, &arena);
    differential(&image.elf, &scalar_code, &vector_code, &dfa);
    signatures(&image, &vector, &dfa, &arena);
    empty_ranges(&image, &scalar);
    finish_budgets(&image, &vector);
    scratch_layout(&dir, &image, &vector_code);
    padding_cases(&dir);
}
