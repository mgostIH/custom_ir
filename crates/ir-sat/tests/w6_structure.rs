#![forbid(unsafe_code)]

use ir_core::ast::{Bits, Width};
use ir_sat::proof::{Error, Solver, w6_structure::*};

fn atom() -> ProductAtom {
    ProductAtom {
        left: ScalarSource {
            slot: 0,
            width: Width::B8,
            zero_point: -2,
        },
        right: ScalarSource {
            slot: 8,
            width: Width::B8,
            zero_point: 3,
        },
        left_extension: ExtensionKind::SignExtend,
        right_extension: ExtensionKind::ZeroExtend,
        product_width: Width::B32,
    }
}

fn word(n: i32) -> Bits {
    Bits::from_u64(Width::B32, n as u64)
}

fn quantizer() -> Requantize {
    Requantize {
        multiplier: word(3),
        shift: 5,
        rounding: Rounding::NearestTiesUp,
        saturation_width: Width::B8,
    }
}

fn assert_refusal<T: std::fmt::Debug>(
    completed: usize,
    run: impl FnOnce() -> Result<T, Error>,
) -> Error {
    use ir_sat::proof::{QueryKind, QueryOutcome, QueryRun, with_query_telemetry};
    use std::{cell::RefCell, rc::Rc};

    let records = Rc::new(RefCell::new(Vec::new()));
    let output = records.clone();
    let error = with_query_telemetry(
        QueryRun::Proof,
        move |event| {
            assert_eq!(event.site.kind, QueryKind::W6Structure);
            output
                .borrow_mut()
                .push((event.outcome.clone(), event.solver.is_some()));
        },
        run,
    )
    .expect_err("query refused");
    let records = records.borrow();
    assert_eq!(records.len(), completed + 1);
    assert!(records[..completed].iter().all(|(_, checked)| *checked));
    let outcome = if let Error::Resource(reason) = &error {
        QueryOutcome::Exhausted(*reason)
    } else if let Error::Solver(reason) = &error {
        QueryOutcome::Unknown(reason.clone())
    } else {
        panic!("not a resource or solver refusal: {error:?}");
    };
    assert_eq!(records[completed], (outcome, false));
    error
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_sat::proof::{AttemptBudget, Exhaustion, Work};
    use std::{
        env, fs,
        path::{Path, PathBuf},
        process::{self, Command},
    };

    #[test]
    fn bounds_before_expansion_and_checked_coordinates() {
        let bias = [word(11), word(-13)];
        for k in [
            None,
            Some(0),
            Some(usize::MAX),
            Some(MAX_TILE_PRODUCTS / 4 + 1),
        ] {
            assert!(GemmTile::new(2, k, atom(), &bias).is_err());
        }
        let tile = GemmTile::new(2, Some(4), atom(), &bias).expect("fixed tile");
        assert!(tile.panel(2..5).is_err());
        let bad = ProductAtom {
            product_width: Width::B5,
            ..atom()
        };
        assert!(GemmTile::new(2, Some(4), bad, &bias).is_err());
        let mut bad = atom();
        bad.right.slot = usize::MAX;
        assert!(GemmTile::new(2, Some(4), bad, &bias).is_err());
        assert!(RowMajor::new(3, 3, 128, Width::B16, 0, 258).is_err());
        assert!(RowMajor::new(u64::MAX, 1, u64::MAX, Width::B64, 0, 1).is_err());
        assert!(RowMajor::new(1, 2, 2, Width::B64, u64::MAX, 2).is_err());
        let edge = RowMajor::new(2, 2, 254, Width::B8, 0, 256).expect("last valid byte");
        assert_eq!(edge.address(1, 1), Ok(255));
        assert!(edge.address(1, 2).is_err());
    }

    #[test]
    fn canonical_products_wrap_at_each_declared_width() -> Result<(), Error> {
        let byte = |v| Bits::from_u64(Width::B8, v);
        let mut a = atom();
        a.right.slot = 1;
        let reverse = ProductAtom {
            left: a.right,
            right: a.left,
            left_extension: a.right_extension,
            right_extension: a.left_extension,
            ..a
        };
        let scaled = BilinearForm::normalize(byte(9), vec![(reverse, byte(7)), (a, byte(251))])?;
        assert_eq!(scaled.products(), &[(a, byte(2))]);
        assert_eq!(
            scaled.add(&BilinearForm::normalize(byte(247), vec![(a, byte(254))])?)?,
            BilinearForm::normalize(byte(0), vec![])?
        );
        assert!(BilinearForm::normalize(word(0), vec![(a, byte(1))]).is_err());
        let mut s = Solver::new();
        let slots = [s.bv_u64(98, 8), s.bv_u64(5, 8)];
        let short = ProductAtom {
            product_width: Width::B8,
            ..a
        };
        let form = |atom| BilinearForm::normalize(word(0), vec![(atom, word(1))]);
        for (product, expected) in [(a, 200), (short, -56)] {
            let value = form(product)?.lower(&mut s, &slots)?;
            assert_eq!(
                s.bv_value(value).and_then(|v| v.to_u64()),
                Some(expected as u32 as u64)
            );
        }
        let mut quant = quantizer();
        for (x, result) in [(16, 2), (-16, 0), (5000, 255), (i32::MAX, 0)] {
            let acc = s.bv_u64(x as u64, 32);
            let out = quant.lower(&mut s, acc)?;
            assert_eq!(s.bv_value(out).and_then(|v| v.to_u64()), Some(result));
        }
        quant.rounding = Rounding::Floor;
        let acc = s.bv_u64(16, 32);
        let out = quant.lower(&mut s, acc)?;
        assert_eq!(s.bv_value(out).and_then(|v| v.to_u64()), Some(1));
        quant.shift = 32;
        assert!(quant.lower(&mut s, acc).is_err());
        Ok(())
    }

    #[test]
    fn empty_network_charges_quotient_and_ordering() {
        let mut s = Solver::new();
        s.set_exhaustive_limit(0);
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 1_000_000);
        let before = s.len();
        let check = check_network(&mut s, &mut budget, 2, Order::Unsigned, &[]).expect("two wires");
        assert!(check.ordering_violation.is_some());
        assert!(budget.spent().expression_nodes > 0);
        assert_eq!(budget.spent().expression_nodes, (s.len() - before) as u64);

        let limits = Work {
            expression_nodes: 0,
            ..Work::UNLIMITED
        };
        let mut tight = AttemptBudget::new(limits, 1_000_000);
        assert_eq!(
            assert_refusal(0, || check_network(
                &mut s,
                &mut tight,
                2,
                Order::Unsigned,
                &[]
            )),
            Error::Resource(Exhaustion::BudgetExceeded("expression_nodes"))
        );
        s.update_config(|cfg| cfg.term_limit = 0);
        assert!(matches!(
            assert_refusal(0, || check_network(
                &mut s,
                &mut budget,
                2,
                Order::Unsigned,
                &[]
            )),
            Error::Solver(sat_smt::Reason::TermLimit)
        ));
    }

    #[test]
    fn empty_network_reports_refused_ordering_query() {
        let mut s = Solver::new();
        s.set_exhaustive_limit(0);
        let limits = Work {
            expression_nodes: 2, // Only the two lane declarations fit.
            ..Work::UNLIMITED
        };
        let mut budget = AttemptBudget::new(limits, 1_000_000);
        assert_eq!(
            assert_refusal(0, || check_network(
                &mut s,
                &mut budget,
                2,
                Order::Unsigned,
                &[]
            )),
            Error::Resource(Exhaustion::BudgetExceeded("expression_nodes"))
        );
        assert_eq!(s.stats().checks, 0);
    }

    #[test]
    fn network_reports_refused_gate_and_multiset_queries() {
        for (gate, writes, lanes, nodes, completed) in [
            // Two lane declarations exhaust the first allowance. Let the
            // second swap intern its true and false constants as well.
            (Gate::Swap, [1, 0], 2, 2, 0),
            (Gate::Swap, [1, 0], 2, 4, 1),
            // Leave room for both local checks, but not a tag comparison
            // and count increment for every input lane.
            (Gate::CopyFirst, [0, 0], 16, 32, 2),
        ] {
            let mut s = Solver::new();
            s.set_exhaustive_limit(0);
            let reads = [s.declare_bv("x", 32), s.declare_bv("y", 32)];
            let exchange = Exchange {
                wires: [0, 1],
                gate,
                reads,
                writes: writes.map(|i| reads[i]),
            };
            let mut budget = AttemptBudget::new(
                Work {
                    expression_nodes: nodes,
                    ..Work::UNLIMITED
                },
                1_000_000,
            );
            let error = assert_refusal(completed, || {
                check_network(&mut s, &mut budget, lanes, Order::Unsigned, &[exchange])
            });
            assert_eq!(
                error,
                Error::Resource(Exhaustion::BudgetExceeded("expression_nodes"))
            );
            assert_eq!(s.stats().checks, completed as u64);
        }
    }

    #[test]
    fn a_gate_annotation_is_not_an_axiom() {
        let mut s = Solver::new();
        s.set_exhaustive_limit(0);
        let mut budget = AttemptBudget::new(Work::UNLIMITED, 1_000_000);
        let reads = [s.declare_bv("x", 32), s.declare_bv("y", 32)];
        let gate = Exchange {
            wires: [0, 1],
            gate: Gate::Compare(Order::Unsigned),
            reads,
            writes: [reads[0], reads[0]],
        };
        assert!(matches!(
            check_network(&mut s, &mut budget, 2, Order::Unsigned, &[gate]),
            Err(Error::InvalidTransition)
        ));
        let gate = Exchange {
            reads: [reads[0]; 2],
            ..gate
        };
        assert!(matches!(
            check_network(&mut s, &mut budget, 2, Order::Unsigned, &[gate]),
            Err(Error::InvalidTerm)
        ));
    }

    struct WorkDir(PathBuf);
    impl Drop for WorkDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn run(cmd: &mut Command) {
        let status = cmd.status().expect("start fixture build or driver");
        assert!(status.success(), "{cmd:?}: {status}");
    }

    // As in the UTF-8 integration test, keep arch-x86 and ir-image out of
    // ir-sat's dependency graph. This file doubles as the standalone driver.
    #[test]
    fn compiled_originals_and_mutants() -> std::io::Result<()> {
        let dir = env::current_exe()?.with_file_name(format!("w6-structure-{}", process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&dir)?;
        let work = WorkDir(dir);
        let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
        let elf = work.0.join("kernels");
        run(
            Command::new(env::var_os("CC").unwrap_or_else(|| "gcc".into()))
                .env("TMPDIR", &work.0)
                .args([
                    "-std=c11",
                    "-O2",
                    "-march=x86-64",
                    "-mssse3",
                    "-mno-sse4.1",
                    "-mno-avx",
                    "-ffreestanding",
                    "-fno-builtin",
                    "-fno-tree-vectorize",
                    "-fno-stack-protector",
                    "-fwrapv",
                    "-fno-pie",
                    "-no-pie",
                    "-nostdlib",
                    "-static",
                    "-Wl,--build-id=none,-e,permute",
                ])
                .arg(tests.join("fixtures/w6_structure.c"))
                .arg("-o")
                .arg(&elf),
        );
        let target = env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target"));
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
        let packages = [
            "arch-common",
            "arch-x86",
            "ir-core",
            "ir-eval",
            "ir-image",
            "ir-sat",
        ];
        for package in packages {
            cargo.args(["-p", package]);
        }
        // Newer Cargo versions keep dependencies in individual build
        // directories. Use only this invocation's artifacts, never a glob
        // over old build hashes. Decode JSON with the workspace Python.
        let messages = work.0.join("artifacts.jsonl");
        run(cargo.stdout(fs::File::create(&messages)?));
        let paths = Command::new("python3")
            .args([
                "-c",
                r#"
import json, os, sys
names = [pkg.replace('-', '_') for pkg in sys.argv[1:]]
dirs, libs = set(), {}
for m in map(json.loads, sys.stdin):
    if m['reason'] != 'compiler-artifact':
        continue
    name = m['target']['name']
    for path in m['filenames']:
        if path.endswith(('.rlib', '.rmeta', '.so')):
            dirs.add(os.path.dirname(path))
        if path.endswith('.rlib') and name in names:
            if libs.setdefault(name, path) != path:
                sys.exit(f'ambiguous rlib for {name}')
args = [f'--extern={name}={libs[name]}' for name in names]
sys.stdout.write('\0'.join(args + ['-L' + path for path in sorted(dirs)]))
"#,
            ])
            .args(packages)
            .stdin(fs::File::open(&messages)?)
            .output()?;
        assert!(
            paths.status.success(),
            "{}",
            String::from_utf8_lossy(&paths.stderr)
        );
        rustc.args(
            std::str::from_utf8(&paths.stdout)
                .expect("Cargo paths")
                .split('\0'),
        );
        let driver = work.0.join("driver");
        run(rustc
            .arg(tests.join("w6_structure.rs"))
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
    use super::*;
    use arch_common::{Lifter, Window, abi::SYSV, registers::x86};
    use arch_x86::{
        UNDEFINED_FLAGS, X86,
        feature::{self, FeatureReq, InstructionClass},
    };
    use ir_core::{
        ast::{Access, Endian},
        provenance::Address,
    };
    use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
    use ir_image::elf;
    use ir_sat::{
        proof::{
            AttemptBudget, BvVal, Exhaustion, RawExprArena, RawOp, RawSort, Term, Work,
            export_v2::symbolic::{FixedImage, LratProfile, RawMemory, Standalone, fixed},
        },
        receipt::{MachineKind, Program},
    };
    use std::{collections::BTreeMap, fs};

    const SP: u64 = 0x808;
    const RET: u64 = 0x401000;
    const SRC: u64 = 0x1003;
    const DST: u64 = 0x2000;

    struct Image {
        checker: Standalone,
        elf: elf::Executable,
        symbols: BTreeMap<String, (u64, u64)>,
    }

    impl Image {
        fn lift(&self, name: &str) -> Program {
            let (pc, size) = self.symbols[name];
            let text = &self.elf.bytes(pc).expect("mapped text")[..size as usize];
            assert!(size > 0 && pc + size <= self.elf.code_end(pc).expect("code segment"));
            let mut end = pc;
            let mut starts = Vec::new();
            let mut shuffle = false;
            for at in arch_x86::instruction_starts(text, pc) {
                assert_eq!(at, end);
                let address = Address {
                    context: x86::LONG,
                    pc: at,
                };
                let win = Window {
                    address,
                    bytes: &text[(at - pc) as usize..],
                };
                let (len, formatted) = X86.format_instruction(win).expect("decode");
                let (_, class) = feature::classify(win).expect("instruction class");
                if formatted.starts_with("pshufb ") {
                    assert_eq!(class, InstructionClass::Guarded(FeatureReq::Ssse3));
                    shuffle = true;
                } else {
                    assert_eq!(class, InstructionClass::BaselineSafe, "{name}: {formatted}");
                }
                starts.push(address);
                end += len as u64;
            }
            assert_eq!(end, pc + size, "complete symbol");
            assert_eq!(shuffle, name.starts_with("perm"));
            Program::linked(
                MachineKind::X86SysVElf64,
                &SYSV,
                &X86,
                pc,
                text,
                starts[0],
                &starts,
            )
            .unwrap_or_else(|e| panic!("{name}: {e}"))
        }
    }

    fn call(src_len: usize) -> FixedCall {
        FixedCall {
            arguments: [if src_len == 0 { DST } else { SRC }, DST],
            stack: SP,
            return_pc: RET,
        }
    }

    fn offset(at: u64, n: usize, base: u64, len: usize) -> Option<usize> {
        let start = usize::try_from(at.checked_sub(base)?).ok()?;
        (start.checked_add(n)? <= len).then_some(start)
    }

    struct Host<'a> {
        elf: &'a elf::Executable,
        ram: Ram,
        src: usize,
        dst: usize,
        fault: Option<(u64, Width, bool)>,
    }

    impl MachineEnv for Host<'_> {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadInput(UNDEFINED_FLAGS, Width::B16) => {
                    return Ok(Some(Bits::from_u64(Width::B16, 0)));
                }
                Event::ReadMem(at, a) | Event::WriteMem(at, a, _) => {
                    let write = matches!(event, Event::WriteMem(..));
                    let n = usize::from(a.width.bits() / 8);
                    if !write && self.elf.immutable_bytes(at, n) {
                        assert!(at.is_multiple_of(a.align.into()));
                        return Ok(Some(Bits::from_le_bytes(
                            a.width,
                            &self.elf.bytes(at).expect("rodata")[..n],
                        )));
                    }
                    let readable =
                        !write && (offset(at, n, SRC, self.src).is_some() || (at == SP && n == 8));
                    if !readable
                        && offset(at, n, DST, self.dst).is_none()
                        && offset(at, n, SP - 128, 128).is_none()
                    {
                        self.fault = Some((at, a.width, write));
                        return Err("outside mapped objects".into());
                    }
                }
                _ => {}
            }
            self.ram.event(event)
        }
    }

    fn replay(
        elf: &elf::Executable,
        program: &Program,
        src: &[u8],
        dst: &[u8],
    ) -> Result<Vec<u8>, (u64, Width, bool)> {
        let mut ram = Ram {
            bytes: vec![0; DST as usize],
            ..Ram::default()
        };
        ram.bytes[SP as usize..][..8].copy_from_slice(&RET.to_le_bytes());
        ram.bytes[SRC as usize..][..src.len()].copy_from_slice(src);
        ram.bytes.extend_from_slice(dst);
        ram.regs
            .extend(x86::BANK.physical().map(|(r, w)| (r, Bits::from_u64(w, 0))));
        let args = call(src.len()).arguments;
        for (reg, value) in [
            (x86::RSP, SP),
            (SYSV.args[0], args[0]),
            (SYSV.args[1], args[1]),
        ] {
            ram.regs.insert(reg, Bits::from_u64(Width::B64, value));
        }
        let mut host = Host {
            elf,
            ram,
            src: src.len(),
            dst: dst.len(),
            fault: None,
        };
        let exit = Executable::new(program.original().function())
            .expect("verified L0")
            .start(&[])
            .expect("entry")
            .run(&mut host, 100_000);
        if let Some(fault) = host.fault {
            assert!(exit.is_err());
            return Err(fault);
        }
        assert_eq!(
            exit.expect("bounded ir-eval"),
            Exit::IndirectJump(Address {
                context: x86::LONG,
                pc: RET
            })
        );
        assert_eq!(host.ram.regs[&x86::RSP].low_u64(), SP + 8);
        Ok(host.ram.bytes.split_off(DST as usize))
    }

    #[derive(Clone, Copy)]
    struct Touch {
        at: usize,
        write: bool,
        value: Term,
    }

    struct Trace {
        constants: BTreeMap<u64, u8>,
        source: Vec<Term>,
        entry: Vec<Term>,
        output: Vec<Term>,
        touches: Vec<Touch>,
    }

    fn load(s: &mut Solver, bytes: &[Term]) -> Term {
        bytes
            .iter()
            .copied()
            .reduce(|lo, hi| s.concat(hi, lo))
            .expect("whole bytes")
    }

    fn store(s: &mut Solver, data: &mut [Term], value: Term) {
        for (i, dst) in data.iter_mut().enumerate() {
            let bit = 8 * i as u32;
            *dst = s.extract(value, bit + 7, bit);
        }
    }

    // At a cut, replace each destination read by an independent word. The
    // exact access frame and each universally quantified transfer must then
    // be checked before composing them. Counterexample search for GEMM uses
    // exact RAM instead, so no arbitrary intermediate can become a witness.
    enum Reads {
        Exact,
        Cut,
    }
    fn project(
        elf: &elf::Executable,
        program: &Program,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        src: usize,
        dst: usize,
        reads: Reads,
    ) -> Result<Trace, Error> {
        let mut fresh = |n| (0..n).map(|_| s.declare_bv("byte", 8)).collect::<Vec<_>>();
        let source = fresh(src);
        let entry = fresh(dst);
        let mut output = entry.clone();
        let mut stack = fresh(128);
        let mut touches = Vec::new();
        let mut constants = BTreeMap::new();
        call(src).project(program, s, budget, |s, at, a: Access, data| {
            assert_eq!(a.endian, Endian::Little);
            let n = usize::from(a.width.bits() / 8);
            if let Some(i) = offset(at, n, DST, dst) {
                let bytes = &mut output[i..i + n];
                let value = if let Some(value) = data {
                    store(s, bytes, value);
                    value
                } else if matches!(reads, Reads::Cut) {
                    s.declare_bv("cut_read", a.width.bits().into())
                } else {
                    load(s, bytes)
                };
                touches.push(Touch {
                    at: i,
                    write: data.is_some(),
                    value,
                });
                return Ok(data.is_none().then_some(value));
            }
            if let Some(i) = offset(at, n, SP - 128, 128) {
                let bytes = &mut stack[i..i + n];
                if let Some(value) = data {
                    store(s, bytes, value);
                    return Ok(None);
                }
                return Ok(Some(load(s, bytes)));
            }
            if data.is_none() {
                if at == SP && n == 8 {
                    return Ok(Some(s.bv_u64(RET, 64)));
                }
                if let Some(i) = offset(at, n, SRC, src) {
                    return Ok(Some(load(s, &source[i..i + n])));
                }
                if elf.immutable_bytes(at, n) {
                    let bytes = &elf.bytes(at).expect("mapped rodata")[..n];
                    constants.extend(bytes.iter().enumerate().map(|(j, &b)| (at + j as u64, b)));
                    return Ok(Some(
                        s.bv(BvVal::from_le_bytes(bytes, a.width.bits().into())),
                    ));
                }
            }
            Err(Error::OutOfBounds(format!(
                "{} {at:#x}+{n}",
                if data.is_some() { "write" } else { "read" }
            )))
        })?;
        Ok(Trace {
            constants,
            source,
            entry,
            output,
            touches,
        })
    }

    fn solver() -> Solver {
        let mut s = Solver::new();
        s.set_exhaustive_limit(0);
        s.set_tick_limit(Some(30_000_000));
        s
    }

    fn budget() -> AttemptBudget {
        AttemptBudget::new(Work::UNLIMITED, 200_000_000)
    }

    fn eq(s: &mut Solver, left: &[Term], right: &[Term]) -> Term {
        assert_eq!(left.len(), right.len());
        left.iter().zip(right).fold(s.tt(), |ok, (&x, &y)| {
            let equal = s.eq(x, y);
            s.and2(ok, equal)
        })
    }

    fn witness(
        s: &mut Solver,
        b: &mut AttemptBudget,
        trace: &Trace,
        claim: Term,
    ) -> Option<(Vec<u8>, Vec<u8>)> {
        counterexample(s, b, claim)
            .expect("decided miter")
            .map(|model| {
                let bytes = |terms: &[Term]| {
                    terms
                        .iter()
                        .map(|&v| {
                            model
                                .eval_bv(s, v)
                                .and_then(|x| x.to_u64())
                                .expect("model byte") as u8
                        })
                        .collect()
                };
                (bytes(&trace.source), bytes(&trace.entry))
            })
    }

    fn checksums(v: &[u8]) -> (u32, u8) {
        (
            v.iter().map(|&b| u32::from(b)).sum(),
            v.iter().fold(0, |acc, &b| acc ^ b),
        )
    }

    fn portable(
        image: &Image,
        name: &str,
        s: &Solver,
        p: &Program,
        t: &Trace,
        expected: &[Term],
        mut req: FixedImage,
    ) {
        let (pc, size) = image.symbols[name];
        let file = &image.elf.bytes(pc).expect("code")[..size as usize];
        let fixed_call = call(t.source.len());
        req.registers = [
            (SYSV.args[0], fixed_call.arguments[0]),
            (SYSV.args[1], DST),
            (x86::RSP, SP),
        ]
        .into();
        req.reads.extend([
            (SP, 8),
            (SP - 128, 128),
            (SRC, t.source.len() as u64),
            (DST, t.entry.len() as u64),
        ]);
        req.writes
            .extend([(SP - 128, 128), (DST, t.entry.len() as u64)]);
        req.data.extend(
            RET.to_le_bytes()
                .into_iter()
                .enumerate()
                .map(|(i, b)| (SP + i as u64, b)),
        );
        req.data.extend(&t.constants);
        for &at in t.constants.keys() {
            if let Some((base, len)) = req.reads.last_mut()
                && *base + *len == at
            {
                *len += 1;
            } else {
                req.reads.push((at, 1));
            }
        }
        for (base, bytes) in [(SRC, &t.source), (DST, &t.entry)] {
            req.inputs
                .extend(bytes.iter().enumerate().map(|(i, &t)| (base + i as u64, t)));
        }
        if let Some(raw) = &req.raw {
            assert_eq!(
                raw.outputs
                    .iter()
                    .map(|(_, x)| raw.expressions.sort(*x).unwrap().width().unwrap() as usize)
                    .sum::<usize>(),
                t.entry.len() * 8
            );
        } else {
            assert_eq!(expected.len(), t.entry.len());
        }
        req.outputs.extend(
            expected
                .iter()
                .enumerate()
                .map(|(i, &t)| (DST + i as u64, t)),
        );
        let packet = fixed(s, p, file, &req, LratProfile::RupOnly)
            .unwrap_or_else(|e| panic!("{name}: export: {e:?}"));
        image
            .checker
            .lifted(&packet)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        if let Some(raw) = &mut req.raw {
            // A declaration, RAM read and sum needed only by the prover
            // must not change any byte of the external machine theorem.
            let extra = raw.expressions.declare("hint", RawSort::bv(8).unwrap());
            raw.inputs.push((extra, SRC + 37));
            let hint = raw
                .expressions
                .apply(RawOp::Add, &[extra.expr(), extra.expr()])
                .unwrap();
            raw.stores[0].1.push(hint);
            let other = fixed(s, p, file, &req, LratProfile::RupOnly).expect("extra hint");
            assert_eq!(other.expected, packet.expected);
            image
                .checker
                .lifted(&other)
                .expect("same theorem with extra hint");
            req.registers.insert(ir_core::ast::RegId(u16::MAX), 0);
            assert!(fixed(s, p, file, &req, LratProfile::RupOnly).is_err());
            req.registers.remove(&ir_core::ast::RegId(u16::MAX));
            if let Some((&narrow, &width)) = p
                .machine_body()
                .expect("machine")
                .registers
                .iter()
                .find(|(_, w)| w.bits() < 64)
            {
                let prev = req.registers.insert(narrow, 1u64 << width.bits());
                assert!(matches!(
                    fixed(s, p, file, &req, LratProfile::RupOnly),
                    Err(Error::InvalidTerm)
                ));
                if let Some(old) = prev {
                    req.registers.insert(narrow, old);
                } else {
                    req.registers.remove(&narrow);
                }
            }
        }
        println!(
            "W6 {name}: {} bytes, standalone ranked lifted proof",
            packet.certificate.len()
        );
    }

    fn permutations(image: &Image) {
        let mut b = budget();
        let permutation =
            Permutation::new((0..16).map(|i| (i % 4) * 4 + i / 4).collect()).expect("4x4");
        let from = RowMajor::new(3, 3, 128, Width::B16, SRC, 259).expect("input");
        let to = RowMajor::new(3, 3, 4, Width::B16, DST, 11).expect("output");
        assert!(matches!(
            RowMajor::new(3, 3, 2, Width::B16, DST, 11),
            Err(Error::InvalidTerm)
        ));
        assert!(matches!(
            RowMajor::new(3, 3, 128, Width::B8, SRC, 259),
            Err(Error::OutOfBounds(_))
        ));
        for name in [
            "permute",
            "perm_duplicate",
            "perm_checksum",
            "transpose",
            "transpose_alias",
            "transpose_wrap",
            "transpose_tail",
        ] {
            let good = matches!(name, "permute" | "transpose");
            let vector = name.starts_with("perm");
            let (src, dst) = if vector { (16, 16) } else { (259, 11) };
            let program = image.lift(name);
            let mut s = solver();
            let trace = project(&image.elf, &program, &mut s, &mut b, src, dst, Reads::Exact)
                .expect("straight-line transfer");
            let expected = if vector {
                permutation.apply(&trace.source)
            } else {
                from.transpose(to, &trace.source, &trace.entry)
            }
            .expect("snapshot map");
            let claim = eq(&mut s, &trace.output, &expected);
            let model = witness(&mut s, &mut b, &trace, claim);
            assert_eq!(model.is_none(), good, "{name}");
            if good {
                portable(
                    image,
                    name,
                    &s,
                    &program,
                    &trace,
                    &expected,
                    FixedImage::default(),
                );
            }
            let tags: Vec<_> = (0..src).map(|i| (i ^ (i >> 8)) as u8).collect();
            if vector {
                let observed = replay(&image.elf, &program, &tags, &[0; 16]).expect("tag replay");
                let map = Permutation::new(observed.iter().copied().map(usize::from).collect());
                if good {
                    assert_eq!(map.as_ref(), Ok(&permutation));
                } else {
                    assert_eq!(map, Err(Error::InvalidTransition));
                }
                if name == "perm_checksum" {
                    assert_ne!(observed, permutation.apply(&tags).expect("tags"));
                    assert_eq!(checksums(&observed), checksums(&tags));
                    println!(
                        "{name} tagged replay: {tags:?} -> {observed:?}, (sum,xor)={:?}",
                        checksums(&tags)
                    );
                }
            }
            let (input, initial) = model.unwrap_or_else(|| (tags, vec![0xa5; dst]));
            let actual = replay(&image.elf, &program, &input, &initial).expect("machine replay");
            let expected = if vector {
                permutation.apply(&input)
            } else {
                from.transpose(to, &input, &initial)
            }
            .expect("byte map");
            assert_eq!(actual == expected, good, "{name}");
            if !good {
                let nonzero = input
                    .iter()
                    .enumerate()
                    .filter(|(_, x)| **x != 0)
                    .collect::<Vec<_>>();
                println!(
                    "{name} SAT replay: src(nonzero)={nonzero:?}, dst={initial:?}, expected={expected:?}, actual={actual:?}"
                );
            }
        }
        println!("W6-D queries={}", b.spent().checker_work);
    }

    fn sorting(image: &Image) {
        use Order::{Signed, Unsigned};
        let mut b = budget();
        for (name, lanes, actual_order, required, last) in [
            ("sort4", 4, Unsigned, Unsigned, None),
            ("sort6", 6, Signed, Signed, None),
            ("sort_missing", 4, Unsigned, Unsigned, None),
            ("sort_reversed", 4, Unsigned, Unsigned, None),
            ("sort_signed", 4, Signed, Unsigned, None),
            (
                "sort_duplicate",
                4,
                Unsigned,
                Unsigned,
                Some(Gate::CopyFirst),
            ),
            ("sort_permutation", 4, Unsigned, Unsigned, Some(Gate::Swap)),
        ] {
            let program = image.lift(name);
            let mut s = solver();
            let trace = project(
                &image.elf,
                &program,
                &mut s,
                &mut b,
                0,
                4 * lanes,
                Reads::Cut,
            )
            .expect("network transfer");
            let mut exchanges = Vec::new();
            let mut chunks = trace.touches.chunks_exact(4);
            for chunk in &mut chunks {
                let [x, y, lo, hi] = chunk else {
                    unreachable!()
                };
                assert!(!x.write && !y.write && lo.write && hi.write);
                assert_eq!((x.at, y.at), (lo.at, hi.at));
                assert!(x.at.is_multiple_of(4) && y.at.is_multiple_of(4));
                exchanges.push(Exchange {
                    wires: [x.at / 4, y.at / 4],
                    gate: Gate::Compare(actual_order),
                    reads: [x.value, y.value],
                    writes: [lo.value, hi.value],
                });
            }
            assert!(chunks.remainder().is_empty());
            if let Some(gate) = last {
                exchanges.last_mut().expect("extra gate").gate = gate;
            }
            let proof = check_network(&mut s, &mut b, lanes, required, &exchanges)
                .expect("checked local equations");
            assert_eq!(
                proof.multiset_violation.is_some(),
                name == "sort_duplicate",
                "{name}"
            );
            assert_eq!(
                proof.ordering_violation.is_some(),
                !matches!(name, "sort4" | "sort6" | "sort_duplicate"),
                "{name}"
            );
            let model = proof
                .multiset_violation
                .as_ref()
                .or(proof.ordering_violation.as_ref());
            if model.is_none() {
                let mut words: Vec<_> = trace
                    .entry
                    .chunks_exact(4)
                    .map(|a| load(&mut s, a))
                    .collect();
                let mut stores = Vec::new();
                for gate in &exchanges {
                    let [a, b] = gate.wires;
                    let (x, y) = (words[a], words[b]);
                    let swap = match required {
                        Signed => s.bvslt(y, x),
                        Unsigned => s.bvult(y, x),
                    };
                    words[a] = s.ite(swap, y, x);
                    words[b] = s.ite(swap, x, y);
                    stores.extend([(words[a], vec![x, y]), (words[b], vec![x, y])]);
                }
                let mut expected = trace.entry.clone();
                for (bytes, word) in expected.chunks_exact_mut(4).zip(words) {
                    store(&mut s, bytes, word);
                }
                portable(
                    image,
                    name,
                    &s,
                    &program,
                    &trace,
                    &expected,
                    FixedImage {
                        stores,
                        ..FixedImage::default()
                    },
                );
            }
            let sample = [u32::MAX, 1, 0x80000000, 1, 0, 0x7fffffff];
            let input = model.map_or(&sample[..lanes], Vec::as_slice);
            let packed: Vec<_> = input.iter().flat_map(|x| x.to_le_bytes()).collect();
            let bytes = replay(&image.elf, &program, &[], &packed).expect("network replay");
            let result: Vec<_> = bytes
                .chunks_exact(4)
                .map(|b| u32::from_le_bytes(b.try_into().expect("u32")))
                .collect();
            let bag = |words: &[u32]| {
                let mut copy = words.to_vec();
                copy.sort_unstable();
                copy
            };
            let ordered = match required {
                Unsigned => result.is_sorted(),
                Signed => result.is_sorted_by_key(|x| *x as i32),
            };
            assert_eq!(
                bag(input) == bag(&result),
                proof.multiset_violation.is_none()
            );
            assert_eq!(ordered, proof.ordering_violation.is_none());
            assert_eq!(b.spent().exhaustive_points, 0);
            println!(
                "{name} {} gates, replay {input:?} -> {result:?}, ordered={ordered}, conserved={}",
                exchanges.len(),
                bag(input) == bag(&result)
            );
        }
        println!("W6-E queries={}", b.spent().checker_work);
    }

    fn reference_gemm(src: &[u8]) -> ([i32; 4], [u8; 4]) {
        let acc = std::array::from_fn(|lane| {
            let (i, j) = (lane / 2, lane % 2);
            let mut sum = [11, -13][j];
            for k in 0..4 {
                sum += (i32::from(src[4 * i + k] as i8) + 2) * (i32::from(src[8 + 2 * k + j]) - 3);
            }
            sum
        });
        (acc, acc.map(|v| ((v * 3 + 16) >> 5).clamp(0, 255) as u8))
    }

    // Keep centering and the accumulator ring in the raw statement. The
    // live solver may distribute a centered product and reassociate it.
    fn raw_gemm() -> Result<RawMemory, Error> {
        use RawOp::*;
        let mut raw = RawExprArena::new();
        let byte = RawSort::bv(8)?;
        let inputs: Vec<_> = (0..16)
            .map(|i| (raw.declare("tile", byte), SRC + i))
            .collect();
        let [zero, two, three, five, half, max] =
            [0, 2, 3, 5, 16, 255].map(|n| raw.bv(BvVal::from_u64(n, 32)));
        let mut outputs = vec![];
        let mut stores = vec![];
        let mut tails = vec![];
        let mut quantized = vec![];
        for lane in 0..4 {
            let (i, j) = (lane / 2, lane % 2);
            let bias = raw.bv(BvVal::from_u64([11, (-13i32) as u32 as u64][j], 32));
            let mut acc = bias;
            for k in 0..4 {
                let a = raw.apply(Sext(24), &[inputs[i * 4 + k].0.expr()])?;
                let b = raw.apply(Zext(24), &[inputs[8 + k * 2 + j].0.expr()])?;
                let x = raw.apply(Add, &[a, two])?;
                let y = raw.apply(Sub, &[b, three])?;
                let product = raw.apply(Mul, &[x, y])?;
                acc = raw.apply(Add, &[acc, product])?;
                if k == 1 {
                    stores.push((acc, vec![]));
                }
            }
            tails.push((acc, vec![]));
            let scaled = raw.apply(Mul, &[acc, three])?;
            let nearest = raw.apply(Add, &[scaled, half])?;
            let value = raw.apply(AShr, &[nearest, five])?;
            let low = raw.apply(Slt, &[value, zero])?;
            let high = raw.apply(Slt, &[max, value])?;
            let cap = raw.apply(Ite, &[high, max, value])?;
            let clamp = raw.apply(Ite, &[low, zero, cap])?;
            let result = raw.apply(Extract { hi: 7, lo: 0 }, &[clamp])?;
            outputs.extend([
                (DST + lane as u64 * 4, acc),
                (DST + 16 + lane as u64, result),
            ]);
            quantized.push((result, vec![acc]));
        }
        stores.extend(tails);
        stores.extend(quantized);
        Ok(RawMemory {
            expressions: raw,
            inputs,
            outputs,
            stores,
        })
    }
    fn gemm(image: &Image) {
        let mut b = budget();
        let bias = [word(11), word(-13)];
        let tile = GemmTile::new(2, Some(4), atom(), &bias).expect("2x2x4");
        let first = tile.panel(0..2).expect("K panel 0");
        let second = tile.panel(2..4).expect("K panel 1");
        let whole = tile.panel(0..4).expect("packed transfer");
        for i in 0..4 {
            assert_eq!(first[i].add(&second[i]).expect("composed"), whole[i]);
            assert_eq!(whole[i].products().len(), 4);
        }
        for name in [
            "gemm",
            "gemm_extension",
            "gemm_missing",
            "gemm_duplicate",
            "gemm_lane",
            "gemm_zero",
            "gemm_round",
            "gemm_saturate",
            "gemm_edge",
        ] {
            let program = image.lift(name);
            let mut s = solver();
            let reads = if name == "gemm" {
                Reads::Cut
            } else {
                Reads::Exact
            };
            let trace = project(&image.elf, &program, &mut s, &mut b, 16, 20, reads);
            if name == "gemm_edge" {
                assert!(
                    matches!(&trace, Err(Error::OutOfBounds(msg)) if msg == &format!("read {:#x}+1", SRC+16))
                );
                let fault = replay(&image.elf, &program, &[0; 16], &[0; 20])
                    .expect_err("unmapped tile-edge read");
                assert_eq!(fault, (SRC + 16, Width::B8, false));
                println!("{name} rejected and replayed: zero input, byte read at src+16");
                continue;
            }
            let trace = trace.expect("bounded tile");
            let mut expected = Vec::new();
            for i in 0..4 {
                let a = first[i].lower(&mut s, &trace.source).expect("first panel");
                let b2 = second[i]
                    .lower(&mut s, &trace.source)
                    .expect("second panel");
                let acc = if name == "gemm" {
                    // 4 initial stores, 4 read/modify/write pairs, then 4
                    // quantizer read/write pairs. No intervening aliases.
                    assert_eq!(trace.touches.len(), 20);
                    let touch = |n: usize, at, width, write| {
                        let t = trace.touches[n];
                        assert_eq!((t.at, s.width(t.value), t.write), (at, width, write));
                        t.value
                    };
                    let start = touch(i, 4 * i, 32, true);
                    let reload = touch(4 + 2 * i, 4 * i, 32, false);
                    let finish = touch(5 + 2 * i, 4 * i, 32, true);
                    let final_read = touch(12 + 2 * i, 4 * i, 32, false);
                    touch(13 + 2 * i, 16 + i, 8, true);
                    let next = s.bvadd(reload, b2);
                    for (panel, (actual, term)) in
                        [(start, a), (finish, next)].into_iter().enumerate()
                    {
                        let claim = s.eq(actual, term);
                        assert!(
                            counterexample(&mut s, &mut b, claim)
                                .unwrap_or_else(|e| panic!("cell {i} panel {panel}: {e:?}"))
                                .is_none()
                        );
                    }
                    final_read
                } else {
                    s.bvadd(a, b2)
                };
                expected.push(quantizer().lower(&mut s, acc).expect("quantize"));
            }
            let claim = eq(&mut s, &trace.output[16..], &expected);
            let model = witness(&mut s, &mut b, &trace, claim);
            assert_eq!(model.is_none(), name == "gemm", "{name}");
            if name == "gemm" {
                let req = FixedImage {
                    raw: Some(raw_gemm().expect("pre-rewrite GEMM")),
                    ..FixedImage::default()
                };
                portable(image, name, &s, &program, &trace, &[], req);
            }
            let (input, initial) = model.unwrap_or_else(|| {
                (
                    vec![0, 255, 1, 128, 127, 7, 10, 8, 2, 4, 0, 9, 180, 4, 1, 200],
                    vec![0xa5; 20],
                )
            });
            let bytes = replay(&image.elf, &program, &input, &initial).expect("GEMM replay");
            let (acc, expected) = reference_gemm(&input);
            let actual = &bytes[16..];
            if name == "gemm" {
                assert_eq!(actual, expected);
                assert_eq!(bytes[..16], acc.map(i32::to_le_bytes).concat());
            } else {
                assert_ne!(
                    actual, expected,
                    "{name}: quantized output must differ on replay"
                );
            }
            println!("{name} replay: src={input:?}, expected={expected:?}, actual={actual:?}");
        }
        println!("W6-F queries={}", b.spent().checker_work);
    }

    fn projection_guards() {
        let ret = Program::lift(
            MachineKind::X86SysVElf64,
            &SYSV,
            &X86,
            RET,
            &[0xc3],
            Address {
                context: x86::LONG,
                pc: RET,
            },
        )
        .expect("ordinary ret");
        let project = |limits, fail_read, over_limit, cancel_at_ret| {
            let mut s = solver();
            if over_limit {
                s.tt();
                s.update_config(|cfg| cfg.term_limit = 0);
            }
            let mut b = AttemptBudget::new(limits, u64::MAX);
            let cancel = b.cancellation();
            let mut read = false;
            let error = assert_refusal(0, || {
                call(0).project(&ret, &mut s, &mut b, |s, _, _, _| {
                    read = true;
                    let pc = s.bv_u64(RET, 64);
                    if cancel_at_ret {
                        cancel.store(true, std::sync::atomic::Ordering::Relaxed);
                    }
                    if fail_read {
                        return Err(Error::Resource(Exhaustion::BudgetExceeded("transfer")));
                    }
                    Ok(Some(pc))
                })
            });
            assert_eq!(s.stats().checks, 0);
            (error, read)
        };
        let resource = |name| Error::Resource(Exhaustion::BudgetExceeded(name));
        let no_nodes = Work {
            expression_nodes: 0,
            ..Work::UNLIMITED
        };
        let no_steps = Work {
            ir_steps: 0,
            ..Work::UNLIMITED
        };
        assert!(matches!(
            project(Work::UNLIMITED, false, true, false),
            (Error::Solver(_), false)
        ));
        assert_eq!(
            project(no_nodes, false, false, false),
            (resource("expression_nodes"), false)
        );
        assert_eq!(
            project(no_steps, false, false, false),
            (resource("ir_steps"), false)
        );
        assert_eq!(
            project(Work::UNLIMITED, true, false, false),
            (resource("transfer"), true)
        );
        // Cancel during the return read. The step's node charge takes
        // precedence even when the transfer also failed: one refusal.
        for fail_read in [false, true] {
            assert_eq!(
                project(Work::UNLIMITED, fail_read, false, true),
                (Error::Resource(Exhaustion::Cancelled), true)
            );
        }

        // test edi,edi; jz other; loop: dec edi; jnz loop; ret
        // other: inc edi; inc edi; ret. The untaken arm leaves enough
        // blocks for two iterations to fit the old block-count bound.
        let text = [
            0x85, 0xff, 0x74, 5, 0xff, 0xcf, 0x75, 0xfc, 0xc3, 0xff, 0xc7, 0xff, 0xc7, 0xc3,
        ];
        let starts: Vec<_> = arch_x86::instruction_starts(&text, RET)
            .map(|pc| Address {
                context: x86::LONG,
                pc,
            })
            .collect();
        let program = Program::linked(
            MachineKind::X86SysVElf64,
            &SYSV,
            &X86,
            RET,
            &text,
            starts[0],
            &starts,
        )
        .expect("loop with statically reachable side exit");
        let run = |arg, stack, fail_read| {
            let mut s = solver();
            let mut b = budget();
            let before = s.len();
            let call = FixedCall {
                arguments: [arg, DST],
                stack,
                return_pc: RET,
            };
            let result = call.project(&program, &mut s, &mut b, |s, at, a, data| {
                assert_eq!((at, a.width, data), (stack, Width::B64, None));
                if fail_read {
                    let _ = s.declare_bv("partial_read", 64);
                    return Err(Error::InvalidTerm);
                }
                Ok(Some(s.bv_u64(RET, 64)))
            });
            assert_eq!(b.spent().expression_nodes, (s.len() - before) as u64);
            result
        };
        assert_eq!(run(1, SP, false), Ok(()));
        assert_eq!(run(2, SP, false), Err(Error::InvalidTransition));
        assert_eq!(run(1, SP, true), Err(Error::InvalidTerm));
        assert!(matches!(
            run(1, 0x0000_7fff_ffff_fff8, false),
            Err(Error::Footprint(_))
        ));
    }

    pub fn run() {
        let bytes = fs::read(std::env::args_os().nth(1).expect("ELF path")).expect("read ELF");
        let elf = elf::Executable::load(&bytes, None).expect("x86-64 ELF");
        let symbols = elf::link_symbols(&bytes)
            .expect("symbols")
            .into_iter()
            .map(|symbol| (symbol.name.to_owned(), (symbol.address, symbol.size)))
            .collect();
        let image = Image {
            elf,
            symbols,
            checker: Standalone::build().expect("standalone checker"),
        };
        projection_guards();
        permutations(&image);
        sorting(&image);
        gemm(&image);
    }
}
