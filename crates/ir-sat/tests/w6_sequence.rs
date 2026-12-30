#![forbid(unsafe_code)]

// Like discovery_utf8_continuations, link the ELF driver only in the test's
// temporary directory. Recompile this file without --test for its driver half.
#[cfg(test)]
mod build {
    use std::{
        env, fs,
        path::{Path, PathBuf},
        process::{self, Command},
    };

    struct WorkDir(PathBuf);
    impl Drop for WorkDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn run(cmd: &mut Command) {
        let status = cmd.status().expect("start fixture build or replay");
        assert!(status.success(), "{cmd:?} returned {status}");
    }

    #[test]
    fn original_elf_proofs_and_counterexample_replays() -> Result<(), Box<dyn std::error::Error>> {
        let exe = env::current_exe()?;
        let path = exe.with_file_name(format!("w6-sequence-{}", process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&path)?;
        let work = WorkDir(path);
        let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
        let elf = work.0.join("kernels");
        run(
            Command::new(env::var_os("CC").unwrap_or_else(|| "gcc".into()))
                .env("TMPDIR", &work.0)
                .args([
                    "-std=c11",
                    "-O2",
                    "-march=x86-64",
                    "-mno-avx",
                    "-ffreestanding",
                    "-fno-builtin",
                    "-fno-tree-vectorize",
                    "-fno-unroll-loops",
                    "-fno-stack-protector",
                    "-fno-pie",
                    "-fno-align-loops",
                    "-fno-align-jumps",
                    "-fno-align-labels",
                    "-mno-red-zone",
                    "-nostdlib",
                    "-static",
                    "-no-pie",
                    "-Wl,--build-id=none,-e,cmp_xmm",
                ])
                .arg(tests.join("fixtures/w6_sequence.c"))
                .arg("-o")
                .arg(&elf),
        );
        let target = env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| tests.join("../../../target"));
        let libs = target.join("release");
        let mut cargo = Command::new(env!("CARGO"));
        cargo.env("CARGO_TARGET_DIR", &target).args([
            "build",
            "--release",
            "--locked",
            "--offline",
            "--lib",
            "--message-format=json",
        ]);
        let mut rustc = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
        rustc.args(["--edition=2024", "-Dwarnings"]);
        for package in [
            "arch-common",
            "arch-x86",
            "ir-core",
            "ir-eval",
            "ir-image",
            "ir-passes",
            "ir-sat",
        ] {
            cargo.args(["-p", package]);
            let name = package.replace('-', "_");
            let path = libs.join(format!("lib{name}.rlib"));
            rustc
                .arg("--extern")
                .arg(format!("{name}={}", path.display()));
        }
        let artifacts = cargo.output()?;
        assert!(
            artifacts.status.success(),
            "{}",
            String::from_utf8_lossy(&artifacts.stderr)
        );
        // Some Cargo layouts place dependencies in separate build/<crate>
        // directories. Only use this invocation's active library artifacts.
        let mut paths = std::collections::BTreeSet::new();
        if libs.join("deps").is_dir() {
            paths.insert(libs.join("deps"));
        } else {
            for line in std::str::from_utf8(&artifacts.stdout)?.lines() {
                let Some((_, rest)) = line.split_once("\"filenames\":") else {
                    continue;
                };
                // A ']' inside a JSON string is not the end of the array.
                let names = rest
                    .match_indices(']')
                    .find_map(|(end, _)| {
                        ir_analysis::receipt::wire::decode::<Vec<PathBuf>>(&rest.as_bytes()[..=end])
                            .ok()
                    })
                    .expect("Cargo artifact filenames");
                for name in names {
                    if name
                        .extension()
                        .is_some_and(|e| e == "rlib" || e == "so" || e == "rmeta")
                    {
                        paths.insert(name.parent().expect("artifact directory").to_path_buf());
                    }
                }
            }
        }
        assert!(!paths.is_empty(), "missing Cargo library paths");
        for path in paths {
            rustc.arg("-L").arg(path);
        }
        let driver = work.0.join("driver");
        run(rustc
            .arg(tests.join("w6_sequence.rs"))
            .arg("-o")
            .arg(&driver));
        run(Command::new(driver).arg(elf));
        Ok(())
    }
}

#[cfg(not(test))]
fn main() {
    driver::run();
}

#[cfg(not(test))]
mod driver {
    use arch_common::{Lifter, Window, abi::SYSV, registers::x86};
    use arch_x86::{UNDEFINED_FLAGS, UNDEFINED_RESULT, X86};
    use ir_core::{
        ast::{Bits, BlockId, RegId, Term as ExitTerm, TrapReason, Width},
        provenance::{Address, Site},
    };
    use ir_eval::{Event, Executable, Exit, MachineEnv, Step, memory::Ram};
    use ir_image::elf;
    use ir_sat::{
        proof::{
            AttemptBudget, Error, Exhaustion, Judgment, Peaks, QueryKind, QueryOutcome, QueryRun,
            RawExprArena, RawKind, RawOp, Solver, Work,
            export_v2::symbolic::Standalone,
            w6_sequence::{
                CheckedSequence, ComparePoints, Counterexample, LEFT, Outcome, OutputRegionId,
                RETURN_PC, RIGHT, Reduction, SP, Sequence, Violation, check, export,
            },
            with_query_telemetry,
        },
        receipt::{MachineKind, Program},
    };
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
    };

    struct Image {
        checker: Standalone,
        elf: elf::Executable,
        symbols: BTreeMap<String, (u64, u64)>,
    }

    impl Image {
        fn load() -> Self {
            let bytes = fs::read(env::args_os().nth(1).expect("ELF path")).expect("ELF fixture");
            let elf = elf::Executable::load(&bytes, None).expect("fixed x86-64 ELF");
            let symbols = elf::link_symbols(&bytes)
                .expect("symbol table")
                .into_iter()
                .map(|symbol| (symbol.name.to_owned(), (symbol.address, symbol.size)))
                .collect();
            Self {
                elf,
                symbols,
                checker: Standalone::build().expect("standalone checker"),
            }
        }

        fn lift(&self, name: &str, required: &[&str]) -> Program {
            let (pc, size) = self.symbols[name];
            let entry = Address {
                context: x86::LONG,
                pc,
            };
            let end = pc + size;
            assert!(end <= self.elf.code_end(pc).expect("executable mapping"));
            let text = &self.elf.bytes(pc).expect("symbol bytes")[..size as usize];
            let mut pending = vec![entry];
            let mut starts = BTreeSet::new();
            let mut mnemonics = BTreeSet::new();
            while let Some(at) = pending.pop() {
                if !starts.insert(at) {
                    continue;
                }
                assert!((pc..end).contains(&at.pc), "{name}: edge outside symbol");
                let window = Window {
                    address: at,
                    bytes: &text[(at.pc - pc) as usize..],
                };
                let (_, formatted) = X86.format_instruction(window).expect("decoded instruction");
                let mnemonic = formatted.split_whitespace().next().expect("mnemonic");
                mnemonics.insert(mnemonic.to_owned());
                assert!(!formatted.contains("ymm") && !formatted.contains("zmm"));
                if name.ends_with("_scalar") {
                    assert!(!formatted.contains("xmm"));
                }
                let unit = self
                    .elf
                    .decode(at, Some(end), &X86)
                    .expect("L0 lift")
                    .expect("code");
                assert!(
                    !unit
                        .function
                        .blocks
                        .iter()
                        .any(|b| matches!(b.term, ExitTerm::TrapExit(TrapReason::Unimplemented))),
                    "{name}: {at:?} {formatted}"
                );
                let (_, exits) = ir_passes::cfg::window_exits(at, &unit).expect("static edges");
                pending.extend(exits.into_iter().map(|(_, address)| address));
            }
            for &op in required {
                assert!(
                    mnemonics.contains(op),
                    "{name}: missing {op} in {mnemonics:?}"
                );
            }
            let starts: Vec<_> = starts.into_iter().collect();
            Program::linked(
                MachineKind::X86SysVElf64,
                &SYSV,
                &X86,
                pc,
                text,
                entry,
                &starts,
            )
            .expect("linked original")
        }

        fn compare_points(&self, name: &str) -> ComparePoints {
            ComparePoints {
                difference_mask: self.symbols[&format!("{name}_mask")].0,
                chosen_lane: self.symbols[&format!("{name}_lane")].0,
            }
        }

        fn vector(&self, name: &str, op: Reduction) -> Sequence {
            Sequence::Reduce {
                op,
                pairs: Some(self.symbols[&format!("{name}_pairs")].0),
            }
        }
    }

    struct Host {
        ram: Ram,
        left: usize,
        right: usize,
        stores: Vec<(u64, u32)>,
        lane: Option<usize>,
        pairs: Option<u64>,
    }

    impl Host {
        fn eax(&self) -> u32 {
            self.ram.regs[&SYSV.results[0]].low_u64() as u32
        }
        fn word(&self, index: usize) -> u32 {
            let at = RIGHT as usize + 4 * index;
            u32::from_le_bytes(self.ram.bytes[at..at + 4].try_into().expect("output word"))
        }
    }

    impl MachineEnv for Host {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadInput(UNDEFINED_FLAGS | UNDEFINED_RESULT, w) => {
                    return Ok(Some(Bits::from_u64(w, u64::MAX)));
                }
                Event::ReadMem(addr, a) => {
                    let end = addr + u64::from(a.width.bits() / 8);
                    assert!(addr.is_multiple_of(a.align.into()));
                    assert!(
                        (addr == SP && end == SP + 8)
                            || (addr >= LEFT && end <= LEFT + self.left as u64)
                            || (addr >= RIGHT && end <= RIGHT + self.right as u64),
                        "overread {addr:#x}..{end:#x}"
                    );
                }
                Event::WriteMem(addr, a, value) => {
                    assert_eq!(a.width, Width::B32);
                    assert!(addr.is_multiple_of(a.align.into()));
                    // A physically backed canary makes the out-of-contract
                    // store observable without making it a legal output.
                    assert!((RIGHT..=RIGHT + self.right as u64).contains(&addr));
                    self.stores.push((addr, value.low_u64() as u32));
                }
                _ => {}
            }
            self.ram.event(event)
        }
    }

    fn replay(p: &Program, spec: Sequence, left: &[u8], right: &[u8]) -> Host {
        let (n, right_len, probe) = match spec {
            Sequence::Compare { n, points } => {
                assert_eq!(left.len(), usize::from(n));
                assert_eq!(right.len(), left.len());
                (n, right.len(), points.map(|p| p.chosen_lane))
            }
            Sequence::Prefix { n } => {
                assert_eq!(left.len(), 4 * usize::from(n));
                (n, left.len(), None)
            }
            Sequence::Reduce { pairs, .. } => (0, 0, pairs),
        };
        let mut ram = Ram {
            bytes: vec![0xa5; RIGHT as usize + right_len + 4],
            ..Ram::default()
        };
        ram.bytes[SP as usize..][..8].copy_from_slice(&RETURN_PC.to_le_bytes());
        ram.bytes[LEFT as usize..][..left.len()].copy_from_slice(left);
        ram.bytes[RIGHT as usize..][..right.len()].copy_from_slice(right);
        ram.regs
            .extend(x86::BANK.physical().map(|(r, w)| (r, Bits::from_u64(w, 0))));
        for (reg, value) in [
            (x86::RSP, SP),
            (SYSV.args[0], LEFT),
            (SYSV.args[1], RIGHT),
            (SYSV.args[2], n.into()),
        ] {
            ram.regs.insert(reg, Bits::from_u64(Width::B64, value));
        }
        let mut host = Host {
            ram,
            left: left.len(),
            right: right_len,
            stores: Vec::new(),
            lane: None,
            pairs: None,
        };
        let body = p.machine_body().expect("original");
        let code = Executable::new(p.original().function()).expect("executable");
        let mut cpu = code.start(&[]).expect("entry");
        for _ in 0..100_000 {
            if let Some(pc) = probe
                && let Some(Site::Inst(b, 0) | Site::Term(b)) = cpu.site()
                && body
                    .provenance
                    .origin(Site::Term(b))
                    .machine()
                    .is_some_and(|origin| {
                        origin.window_address.pc == pc
                            && origin.original_local_site == Site::Term(BlockId(0))
                    })
                && host.lane.is_none()
                && host.pairs.is_none()
            {
                if matches!(spec, Sequence::Reduce { .. }) {
                    host.pairs = Some(host.ram.regs[&RegId(32)].low_u64());
                } else {
                    host.lane = Some(host.eax() as usize);
                }
            }
            if let Step::Exit(exit) = cpu.step(&mut host).expect("ir-eval step") {
                assert_eq!(
                    exit,
                    Exit::IndirectJump(Address {
                        context: x86::LONG,
                        pc: RETURN_PC
                    })
                );
                assert_eq!(host.ram.regs[&x86::RSP].low_u64(), SP + 8);
                return host;
            }
        }
        panic!("clipped replay");
    }

    struct Counts<'a> {
        image: &'a Image,
        proved: usize,
        obligations: usize,
        rejected: usize,
        emissions: usize,
    }

    fn budget() -> AttemptBudget {
        AttemptBudget::new(Work::UNLIMITED, 1_000_000_000)
    }

    impl<'a> Counts<'a> {
        fn new(image: &'a Image) -> Self {
            Self {
                image,
                proved: 0,
                obligations: 0,
                rejected: 0,
                emissions: 0,
            }
        }
        fn prove(&mut self, p: &Program, spec: Sequence) -> CheckedSequence {
            let start = std::time::Instant::now();
            let outcome = check(p, spec, &mut budget())
                .unwrap_or_else(|e| panic!("{spec:?} at {:?}: {e:?}", p.entry()));
            let Outcome::Proved(proof) = outcome else {
                panic!("{spec:?}: {outcome:?}")
            };
            let bytes = self.image.elf.bytes(p.entry().pc).expect("mapped image");
            let file = &bytes[..p.machine_body().expect("machine").mapped_len as usize];
            self.image
                .checker
                .gate(
                    &format!("W6 {spec:?} @ {:#x}", p.entry().pc),
                    start.elapsed(),
                    || export(p, file, spec),
                )
                .expect("standalone sequence proof");
            self.proved += 1;
            self.obligations += proof.obligations();
            self.emissions += proof.scan().map_or(0, |s| s.emissions().len());
            proof
        }

        fn reject(&mut self, p: &Program, spec: Sequence, kind: Violation) -> Counterexample {
            let outcome = check(p, spec, &mut budget()).expect("decided mutant");
            let Outcome::Refuted(model) = outcome else {
                panic!("accepted {spec:?}: {kind:?}")
            };
            assert!(
                model.violations.contains(&kind),
                "expected {kind:?}: {model:?}"
            );
            self.rejected += 1;
            model
        }

        fn report(&self, track: &str) {
            println!(
                "{track}: {} ELF proofs / {} guarded obligations, {} emissions, {} SAT refutations",
                self.proved, self.obligations, self.emissions, self.rejected
            );
        }
    }

    fn cmp(a: &[u8], b: &[u8]) -> i32 {
        a.iter()
            .zip(b)
            .find(|(a, b)| a != b)
            .map_or(0, |(&x, &y)| i32::from(x) - i32::from(y))
    }

    fn comparisons(image: &Image) {
        let mut counts = Counts::new(image);
        let scalar = image.lift("cmp_scalar", &[]);
        let vector = image.lift("cmp_xmm", &["pcmpeqb", "pmovmskb", "bsf"]);
        let points = Some(image.compare_points("cmp_xmm"));
        for n in 0..=31 {
            let reference = Sequence::Compare { n, points: None };
            let fast = Sequence::Compare { n, points };
            counts.prove(&scalar, reference);
            counts.prove(&vector, fast);
            let b = vec![0x7f; usize::from(n)];
            let mut a = b.clone();
            for i in (0..=a.len()).rev() {
                if i < a.len() {
                    a[i] = if i % 2 == 0 { 0xff } else { 0 };
                }
                let expected = cmp(&a, &b);
                let slow = replay(&scalar, reference, &a, &b);
                let simd = replay(&vector, fast, &a, &b);
                assert_eq!((slow.eax() as i32, simd.eax() as i32), (expected, expected));
                assert_eq!(simd.lane, (n >= 16 && i < 16).then_some(i));
                assert!(slow.stores.is_empty() && simd.stores.is_empty());
            }
        }
        for (name, scan, n, failure) in [
            ("cmp_high", "bsr", 16, Violation::FirstDifference),
            ("cmp_signed", "bsf", 16, Violation::ReturnValue),
            ("cmp_short", "bsf", 17, Violation::ReturnValue),
        ] {
            let p = image.lift(name, &["pcmpeqb", "pmovmskb", scan]);
            let spec = Sequence::Compare {
                n,
                points: Some(image.compare_points(name)),
            };
            let model = counts.reject(&p, spec, failure);
            let mut a = vec![0; usize::from(n)];
            let mut b = a.clone();
            match name {
                "cmp_high" => {
                    a[2] = 9;
                    b[2] = 7;
                    a[11] = 8;
                    b[11] = 3;
                }
                "cmp_signed" => {
                    a[0] = 255;
                    b[0] = 1;
                }
                "cmp_short" => a[16] = 17,
                _ => unreachable!(),
            }
            for (fixed, x, y) in [(false, &model.left, &model.right), (true, &a, &b)] {
                let bad = replay(&p, spec, x, y);
                let expected = cmp(x, y);
                let actual = bad.eax() as i32;
                let good = replay(&vector, Sequence::Compare { n, points }, x, y);
                assert_eq!(good.eax() as i32, expected);
                if failure == Violation::FirstDifference {
                    let wrong = bad.lane.expect("differing byte");
                    assert!(wrong > good.lane.expect("first difference"));
                    assert_ne!(x[wrong], y[wrong]);
                    if fixed {
                        assert_eq!(expected.signum(), actual.signum());
                    }
                }
                if fixed || failure != Violation::FirstDifference {
                    assert_ne!(actual, expected);
                }
                println!(
                    "{name} fixed={fixed} {x:?} vs {y:?}: lanes {:?}->{:?}, {expected}->{actual}",
                    good.lane, bad.lane
                );
            }
        }
        counts.report("W6-A");
    }

    fn bytes(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|x| x.to_le_bytes()).collect()
    }

    fn words(bytes: &[u8]) -> impl Iterator<Item = u32> + '_ {
        bytes
            .chunks_exact(4)
            .map(|w| u32::from_le_bytes(w.try_into().expect("dword")))
    }

    fn reduce(op: Reduction, x: &[u8]) -> u32 {
        match op {
            Reduction::Sum32 => words(x).fold(0, u32::wrapping_add),
            Reduction::Xor32 => words(x).fold(0, |a, b| a ^ b),
            Reduction::Saturating8 | Reduction::Saturating8PairsFit => {
                u32::from(x.iter().copied().fold(0, u8::saturating_add))
            }
        }
    }

    fn reductions(image: &Image) {
        use Reduction::*;
        let mut counts = Counts::new(image);
        let mut lemmas = 0;
        for (op, scalar, vector, instructions) in [
            (Sum32, "sum_scalar", "sum_xmm", ["paddd", "psrldq"]),
            (Xor32, "xor_scalar", "xor_xmm", ["pxor", "psrldq"]),
            (Saturating8, "sat_scalar", "sat_xmm", ["paddusb", "psrldq"]),
        ] {
            let mut raw = RawExprArena::new();
            op.associativity(&mut raw)
                .expect("equation")
                .prove_with_budget(&raw, &mut Solver::new(), &[], &mut budget())
                .expect("fixed-width associativity");
            lemmas += 1;
            let scalar = image.lift(scalar, &[]);
            let spec = Sequence::Reduce { op, pairs: None };
            let fast = image.vector(vector, op);
            let vector = image.lift(vector, &instructions);
            counts.prove(&scalar, spec);
            counts.prove(&vector, fast);
            let samples = if op == Saturating8 {
                vec![
                    vec![0; 4],
                    vec![255, 0, 1, 0],
                    vec![100, 30, 90, 35],
                    vec![255; 4],
                ]
            } else {
                vec![
                    bytes(&[u32::MAX, 1, 2, 3, 4, 5, 6, 7]),
                    bytes(&[0x80000000; 8]),
                    bytes(&[0; 8]),
                ]
            };
            for input in samples {
                let expected = reduce(op, &input);
                assert_eq!(replay(&scalar, spec, &input, &[]).eax(), expected);
                assert_eq!(replay(&vector, fast, &input, &[]).eax(), expected);
            }
        }
        for (name, op, instruction, witness) in [
            (
                "sum_missing",
                Sum32,
                "paddd",
                bytes(&[0, 5, 0, 0, 0, 0, 0, 0]),
            ),
            ("xor_seed", Xor32, "pxor", bytes(&[0; 8])),
            ("sat_mixed", Saturating8, "paddb", vec![255, 0, 1, 0]),
        ] {
            let p = image.lift(name, &[instruction, "psrldq"]);
            let mut spec = image.vector(name, op);
            if op == Saturating8 {
                // Saturation at the root can hide a wrong intermediate pair.
                // Refute and replay BOTH the partition and the result alone.
                let model = counts.reject(&p, spec, Violation::Partition);
                let x = &model.left;
                let host = replay(&p, spec, x, &[]);
                let expected = [x[0].saturating_add(x[2]), x[1].saturating_add(x[3])];
                let actual = (host.pairs.expect("XMM0") as u16).to_le_bytes();
                assert_ne!(actual, expected);
                println!("{name} pairs {x:?}: {expected:?}->{actual:?}");
                spec = Sequence::Reduce { op, pairs: None };
            }
            let model = counts.reject(&p, spec, Violation::ReturnValue);
            for x in [&model.left, &witness] {
                let expected = reduce(op, x);
                let actual = replay(&p, spec, x, &[]).eax();
                assert_ne!(expected, actual);
                println!("{name} {x:?}: {expected}->{actual}");
            }
            if op == Saturating8 {
                let guarded = image.vector(name, Saturating8PairsFit);
                counts.prove(&p, guarded);
                for x in [[255, 255, 0, 0], [130, 125, 70, 75], [0, 1, 2, 3]] {
                    assert!(x[0] <= 255 - x[2] && x[1] <= 255 - x[3]);
                    assert_eq!(replay(&p, guarded, &x, &[]).eax(), reduce(op, &x));
                }
            }
        }
        println!("W6-B: {lemmas} open associativity lemmas");
        counts.report("W6-B");
    }

    fn prefix(x: &[u8]) -> Vec<u32> {
        words(x)
            .scan(0u32, |s, v| {
                *s = s.wrapping_add(v);
                Some(*s)
            })
            .collect()
    }

    fn return_slot_regression(entry: Address) {
        let run = |text: &[u8], spec| {
            let starts: Vec<_> = arch_x86::instruction_starts(text, entry.pc)
                .map(|pc| Address { pc, ..entry })
                .collect();
            let p = Program::linked(
                MachineKind::X86SysVElf64,
                &SYSV,
                &X86,
                entry.pc,
                text,
                entry,
                &starts,
            )
            .expect("linked return test");
            check(&p, spec, &mut budget()).expect("return-slot query")
        };
        // xor eax,eax; test rcx,rcx; jnz ret; add rsp,rcx; ret.
        // The fallthrough RSP equals SP only under its branch condition.
        let guarded = [
            0x31, 0xc0, 0x48, 0x85, 0xc9, 0x75, 3, 0x48, 0x01, 0xcc, 0xc3,
        ];
        for spec in [
            Sequence::Compare { n: 0, points: None },
            Sequence::Prefix { n: 0 },
        ] {
            assert!(matches!(run(&guarded, spec), Outcome::Proved(_)));
            for text in [
                &[0x8a, 0x04, 0x24, 0x31, 0xc0, 0xc3][..], // mov al,[rsp]
                &[0x8b, 0x04, 0x24, 0x31, 0xc0, 0xc3],     // mov eax,[rsp]
                &[0x48, 0x8b, 0x44, 0x24, 1, 0x31, 0xc0, 0xc3], // mov rax,[rsp+1]
            ] {
                let Outcome::Refuted(model) = run(text, spec) else {
                    panic!("accepted {text:x?}")
                };
                assert!(model.violations.contains(&Violation::Access));
            }
        }
    }

    fn scans(image: &Image) {
        let mut counts = Counts::new(image);
        let scalar = image.lift("prefix_scalar", &[]);
        let pair = image.lift("prefix_pair", &[]);
        return_slot_regression(scalar.entry());
        let mut no_storage = budget().with_peaks(Peaks {
            live_nodes: u64::MAX,
            retained_bytes: 0,
        });
        let events = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        let output = events.clone();
        let refused = with_query_telemetry(
            QueryRun::Proof,
            move |event| output.borrow_mut().push(event.clone()),
            || check(&scalar, Sequence::Prefix { n: 1 }, &mut no_storage),
        );
        let reason = Exhaustion::BudgetExceeded("retained_bytes");
        assert!(matches!(refused, Err(Error::Resource(e)) if e == reason));
        let events = events.borrow();
        assert_eq!(events.len(), 1);
        assert_eq!(events[0].site.kind, QueryKind::W6Sequence);
        assert_eq!(events[0].outcome, QueryOutcome::Exhausted(reason));
        assert_eq!(events[0].solver, None);
        // UD2 lifts to both Op::Trap and TrapExit. The first fault ends the path.
        let entry = scalar.entry();
        let trap = Program::lift(
            MachineKind::X86SysVElf64,
            &SYSV,
            &X86,
            entry.pc,
            &[0x0f, 0x0b],
            entry,
        )
        .expect("UD2");
        let Outcome::Refuted(fault) =
            check(&trap, Sequence::Prefix { n: 0 }, &mut budget()).expect("trap query")
        else {
            panic!("accepted UD2")
        };
        assert_eq!(fault.violations, [Violation::Trap, Violation::Coverage]);
        for n in 0..=8 {
            let spec = Sequence::Prefix { n };
            let input = bytes(&[u32::MAX, 2, 3, 4, u32::MAX, 6, 7, 8][..usize::from(n)]);
            let expected = prefix(&input);
            let mut foreign = None;
            for p in [&scalar, &pair] {
                let proof = counts.prove(p, spec);
                let scan = proof.scan().expect("checked emissions");
                let host = replay(p, spec, &input, &[]);
                assert_eq!(host.eax(), expected.last().copied().unwrap_or(0));
                assert_eq!(host.stores.len(), expected.len());
                assert_eq!(scan.emissions().len(), expected.len());
                if let Some(id) = foreign {
                    assert!(scan.derivation(id).is_none());
                }
                let mut previous = None;
                for (i, emission) in scan.emissions().iter().enumerate() {
                    assert_eq!(emission.index, i);
                    assert_eq!(
                        emission.destination,
                        OutputRegionId {
                            base: RIGHT,
                            bytes: input.len() as u64
                        }
                    );
                    let Some(Judgment::TermEq(actual, sum)) = scan.derivation(emission.derivation)
                    else {
                        panic!("unbound emission")
                    };
                    assert_eq!(actual, emission.value);
                    let node = scan.expressions().node(sum).expect("prefix");
                    assert_eq!(node.kind, RawKind::Apply(RawOp::Add));
                    if let Some(prev) = previous {
                        assert_eq!(node.args()[0], prev);
                    }
                    previous = Some(sum);
                    foreign = Some(emission.derivation);
                    assert_eq!(host.stores[i], (RIGHT + 4 * i as u64, expected[i]));
                    assert_eq!(host.word(i), expected[i]);
                }
            }
        }
        let spec = Sequence::Prefix { n: 4 };
        for (name, failure) in [
            ("prefix_wrong", Violation::Emission(1)),
            ("prefix_extra", Violation::OutputBounds),
            ("prefix_overwrite", Violation::Preservation(0)),
        ] {
            let p = image.lift(name, &[]);
            let model = counts.reject(&p, spec, failure);
            assert!(!model.violations.contains(&Violation::ReturnValue));
            assert!(!model.violations.contains(&Violation::Accumulator));
            for x in [&model.left, &bytes(&[u32::MAX, 2, 3, 4])] {
                let expected = prefix(x);
                let host = replay(&p, spec, x, &[]);
                assert_eq!(host.eax(), expected[3], "final reduction must still match");
                let actual: Vec<_> = (0..4).map(|i| host.word(i)).collect();
                match name {
                    "prefix_wrong" => {
                        let differences: Vec<_> =
                            (0..4).filter(|&i| actual[i] != expected[i]).collect();
                        assert_eq!(differences, [1]);
                    }
                    "prefix_extra" => {
                        assert_eq!(actual, expected);
                        assert_eq!(host.stores[4], (RIGHT + 16, expected[3]));
                    }
                    "prefix_overwrite" => {
                        assert_eq!(host.stores[0], (RIGHT, expected[0]));
                        assert_eq!(host.stores[4], (RIGHT, expected[0] ^ 1));
                        assert_ne!(actual[0], expected[0]);
                    }
                    _ => unreachable!(),
                }
                println!(
                    "{name} {x:?}: {expected:?}->{actual:?}, stores={:?}, EAX={}",
                    host.stores,
                    host.eax()
                );
            }
        }
        counts.report("W6-C");
    }

    pub fn run() {
        let image = Image::load();
        comparisons(&image);
        reductions(&image);
        scans(&image);
    }
}
