//! Portable constraints and opt-in ELF path exploration with independently verified winners.
use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    text::parse,
};
use ir_sdk::{
    ByteLen, Elf64, GuestSpan, Program, Register, X86Reg,
    concolic::{
        ConcolicLimits, ConcolicOutcome::*, ConcolicTarget as Target, SearchLimitation,
        StandaloneConcolicSpec as Options, SymRamSpec, VerifiedSeed, execute_concolic_ir,
    },
};
use std::{collections::BTreeSet, path::PathBuf};
fn benchmarks_dir() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var("CUSTOM_IR_BENCHMARKS_DIR")
        && !dir.is_empty()
    {
        let path = PathBuf::from(dir);
        if path.is_dir() {
            return Some(path);
        }
        panic!(
            "CUSTOM_IR_BENCHMARKS_DIR={} does not exist or is not a directory",
            path.display()
        );
    }
    if std::env::var("CUSTOM_IR_REQUIRE_LIVE").as_deref() == Ok("1") {
        panic!("CUSTOM_IR_REQUIRE_LIVE=1 requires CUSTOM_IR_BENCHMARKS_DIR to be set");
    }
    eprintln!("skipping concolic_benchmarks: CUSTOM_IR_BENCHMARKS_DIR unset");
    None
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        #[cfg(unix)]
        use std::os::unix::fs::{DirBuilderExt, MetadataExt};

        let dir = std::env::temp_dir().join(format!(
            "custom_ir_concolic_{tag}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        let builder = &mut std::fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        builder
            .create(&dir)
            .expect("create concolic test directory");
        let guard = Self(dir);
        #[cfg(unix)]
        assert_eq!(
            guard
                .0
                .metadata()
                .expect("scratch directory metadata")
                .mode()
                & 0o777,
            0o700
        );
        guard
    }

    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
const IR0: &str = "fn @find_trap(%x: bv32) -> bv32 {
        entry:
            %ok: bv1 = eq %x, 0xdeadbeef:bv32
            br_if %ok, bad, good
        bad:
            trap[5]
            trap_exit[5]
        good:
            ret 0:bv32
    }\n";
const IR1: &str = "fn @mul_clip(%x: bv32, %y: bv32) -> bv32 {
        entry:
            %p: bv32 = mul %x, %y
            %ok: bv1 = eq %p, 0x17f1a123:bv32
            br_if %ok, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
    }\n";
const IR2: &str = "fn @fixed_mem() -> bv8 {
        entry:
            %b: bv8 = read_mem[bv8, le, align=1] 0x100:bv64
            %ok: bv1 = eq %b, 1:bv8
            br_if %ok, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }\n";
const IR3: &str = "fn @adj_mem() -> bv16 {
        entry:
            %w: bv16 = read_mem[bv16, le, align=1] 0x100:bv64
            %ok: bv1 = eq %w, 0xab42:bv16
            br_if %ok, hit, miss
        hit:
            ret %w
        miss:
            ret 0:bv16
    }\n";
const IR4: &str = "fn @reg_target() -> bv32 {
        entry:
            %x: bv32 = read_reg[2, bv32]
            %k: bv32 = read_reg[3, bv32]
            %sum: bv32 = add %x, %k
            %ok: bv1 = eq %sum, 0x1005:bv32
            br_if %ok, hit, miss
        hit:
            ret %sum
        miss:
            ret 0:bv32
    }\n";
const IR5: &str = "fn @join_prune(%a: bv1, %b: bv1) -> bv8 {
        entry:
            br_if %a, left, right
        left:
            jump join
        right:
            jump join
        join:
            br_if %b, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }\n";
const IR6: &str = "fn @t(%x: bv16) -> bv16 { entry:\n %m: bv1 = eq %x, 0x4242:bv16\n br_if %m, bad, ok\n bad:\n trap[7]\n trap_exit[7]\n ok:\n ret 0:bv16\n }\n";
type Test = Result<(), Box<dyn std::error::Error>>;
#[test]
fn portable_standalone_ir_and_budget_clipping() -> Test {
    let trap = Options {
        target: Some(Target::Trap),
        verify_winner: true,
        ..Default::default()
    };
    let reach = Options {
        target: Some(Target::Block(BlockId(1))),
        ..trap.clone()
    };
    for (ir, value) in [(IR0, 0xdeadbeef), (IR6, 0x4242)] {
        let f = parse(ir)?;
        let report = execute_concolic_ir(&f, trap.clone())?;
        assert_eq!(report.outcome, Reached);
        assert_eq!(
            report.winner().ok_or("no trap")?.inputs.params[0].low_u64(),
            value
        );
    }
    let seeded = execute_concolic_ir(
        &parse(IR0)?,
        Options {
            seed_params: vec![Bits::from_u64(Width::B32, 0xdeadbeef)],
            ..trap.clone()
        },
    )?;
    assert_eq!(seeded.outcome, Reached);
    assert_eq!(seeded.runs, 1);
    let clip = execute_concolic_ir(
        &parse(IR1)?,
        Options {
            limits: ConcolicLimits {
                max_ticks: 2,
                max_gates: 16,
                ..Default::default()
            },
            ..reach.clone()
        },
    )?;
    assert_eq!(clip.outcome, Unknown);
    assert!(clip.solver.clipped_queries > 0);
    let fixed = execute_concolic_ir(
        &parse(IR2)?,
        Options {
            mem: vec![(0x100, vec![0])],
            ..reach.clone()
        },
    )?;
    assert_eq!((fixed.outcome, fixed.runs), (NotReached, 1));
    let adjacent = execute_concolic_ir(
        &parse(IR3)?,
        Options {
            mem: vec![(0x101, vec![0xab])],
            sym_ram: vec![SymRamSpec {
                start: 0x100,
                len: 1,
            }],
            ..reach.clone()
        },
    )?;
    let memory = &adjacent
        .winner()
        .ok_or("no adjacent RAM witness")?
        .inputs
        .memory;
    assert_eq!(memory.get(&0x100), Some(&0x42));
    assert!(!memory.contains_key(&0x101));
    let reg = execute_concolic_ir(
        &parse(IR4)?,
        Options {
            regs: [(RegId(3), Bits::from_u64(Width::B32, 5))].into(),
            sym_regs: [RegId(2)].into(),
            ..reach
        },
    )?;
    assert_eq!(
        reg.winner().ok_or("no register witness")?.inputs.registers[&RegId(2)].low_u64(),
        0x1000
    );
    let pruned = execute_concolic_ir(&parse(IR5)?, trap)?;
    assert_eq!(pruned.outcome, Unknown);
    assert!(pruned.has_limitation(SearchLimitation::CoveragePruned));
    Ok(())
}
#[test]
fn portable_ir_validation() -> Test {
    let f = parse(IR0)?;
    let sym = |start, len| SymRamSpec { start, len };
    for spans in [
        vec![sym(0, 0)],
        vec![sym(0, 5000)],
        vec![sym(u64::MAX, 1)],
        vec![sym(u64::MAX, 2)],
        vec![sym(0x100, 2), sym(0x101, 2)],
    ] {
        assert!(
            execute_concolic_ir(
                &f,
                Options {
                    sym_ram: spans,
                    ..Default::default()
                }
            )
            .is_err()
        );
    }
    for mem in [
        vec![(u64::MAX, vec![1, 2])],
        vec![(0x100, vec![1, 2]), (0x101, vec![3])],
    ] {
        assert!(
            execute_concolic_ir(
                &f,
                Options {
                    mem,
                    ..Default::default()
                }
            )
            .is_err()
        );
    }
    assert!(
        execute_concolic_ir(
            &f,
            Options {
                sym_regs: (0..65).map(RegId).collect(),
                ..Default::default()
            }
        )
        .is_err()
    );
    Ok(())
}
fn gates(path: &std::path::Path, symbol: &str, hit: u64, expected: Option<u64>) -> Test {
    let p = Program::<Elf64>::open_elf(path)?;
    let f = p.function_by_name(symbol)?;
    for trap in [false, true] {
        if trap && expected.is_none() {
            continue;
        }
        let mut request = f.concolic();
        let mut replay = f.eval();
        let sym = match symbol {
            "magic_and_bounds" => vec![X86Reg::RDI, X86Reg::RSI, X86Reg::RDX],
            "crc32c_gate" => vec![X86Reg::RDI, X86Reg::RSI],
            _ => {
                request = request
                    .reg_u64(X86Reg::RDI, 0x200000)?
                    .sym_ram(GuestSpan::new(0x200000, ByteLen(8)))?;
                replay = replay.reg_u64(X86Reg::RDI, 0x200000)?;
                if symbol == "parse_packet" {
                    request = request.reg_u64(X86Reg::RSI, 8)?.inline_depth(2)?;
                    replay = replay.reg_u64(X86Reg::RSI, 8)?;
                    vec![X86Reg::RDX]
                } else {
                    vec![]
                }
            }
        };
        for &reg in &sym {
            request = request.sym_reg(reg)?;
        }
        let report = if trap {
            request.sink_trap()?
        } else {
            request.reach_pc(ir_core::provenance::Address {
                pc: hit,
                ..f.address()
            })?
        }
        .run()?;
        assert_eq!(report.outcome, Reached, "{symbol}: {report:?}");
        assert_eq!(report.failures_count, 0);
        let win = report.winner().ok_or("no winner")?;
        assert_eq!(win.replay_status, ir_sdk::ReplayStatus::TargetVerified);
        if trap {
            // parse_packet tail-calls decode_payload, which owns the cold UD2.
            let owner = if symbol == "parse_packet" { "decode_payload" } else { symbol };
            let cold = p.function_by_name(&format!("{owner}.cold"))?.address();
            assert_eq!(win.trap.as_ref().and_then(|t| t.pc), Some(cold));
            if symbol == "magic_and_bounds" {
                assert_eq!(win.inputs.registers[&X86Reg::RDX.id()].low_u64(), 0x2a);
            }
        }
        for reg in sym {
            if let Some(value) = win.inputs.registers.get(&reg.id()) {
                replay = replay.reg(reg, value.clone())?;
            }
        }
        for (&at, &byte) in &win.inputs.memory {
            replay = replay.memory(at, vec![byte]);
        }
        let result = replay.run()?;
        if trap {
            assert!(matches!(
                result.stop,
                ir_sdk::eval::EvalStop::Trapped { .. }
            ));
        } else {
            assert!(result.stop.is_returned());
            if let Some(rax) = expected {
                assert_eq!(result.register(X86Reg::RAX).ok_or("rax")?.low_u64(), rax);
            }
        }
        if symbol == "crc32c_gate" {
            assert_eq!(
                result.register(X86Reg::RDI).ok_or("rdi")?.low_u64(),
                if trap { 0xedcb5678 } else { 0xf3ed4b20 }
            );
        }
    }
    Ok(())
}
#[test]
fn live_concolic_easy_benchmarks_and_seed_roundtrip() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    let elf = root.join("concolic/bin/concolic_easy.elf");
    gates(&elf, "magic_and_bounds", 0x4011ec, Some(0x100))?;
    gates(&elf, "buf_validator", 0x401277, Some(0x7777))?;
    let p = Program::<Elf64>::open_elf(&elf)?;
    let tmp = TempDirGuard::new("seeds");
    let magic = p.function_by_name("magic_and_bounds")?;
    let request = || {
        magic
            .concolic()
            .sym_reg(X86Reg::RDI)?
            .sym_reg(X86Reg::RSI)?
            .sym_reg(X86Reg::RDX)
    };
    let at = |pc| ir_core::provenance::Address {
        pc,
        ..magic.address()
    };
    for (name, request, pc) in [
        ("magic", request()?, 0x4011e3),
        (
            "buffer",
            p.function_by_name("buf_validator")?
                .concolic()
                .reg_u64(X86Reg::RDI, 0x200000)?
                .sym_ram(GuestSpan::new(0x200000, ByteLen(8)))?,
            0x401271,
        ),
    ] {
        let path = tmp.join(name);
        let r = request.reach_pc(at(pc))?.emit_seed(&path).run()?;
        assert_eq!(r.outcome, Reached);
        let bytes = std::fs::read(path)?;
        VerifiedSeed::replay_json(magic.code(), &bytes, 10_000)?;
    }
    let bad = tmp.join("bad");
    for q in [
        request()?.reach_pc(at(0x4011e3))?.include_initial_data(),
        request()?.reach_pc(at(0x4011ec))?,
        request()?.reach_block(BlockId(0))?,
    ] {
        assert!(q.emit_seed(&bad).run().is_err());
        assert!(!bad.exists());
    }
    let dispatch = p
        .function_by_name("dispatch_cmd")?
        .concolic()
        .sym_reg(X86Reg::RDI)?
        .reg_u64(X86Reg::RSI, 0x10)?
        .max_runs(16)
        .indirect_targets(16)
        .run()?;
    assert_eq!(dispatch.failures_count, 0);
    assert!(dispatch.indirect_complete);
    assert_eq!(dispatch.runs, 8);
    let targets: BTreeSet<_> = dispatch
        .indirect_targets
        .iter()
        .map(|t| t.address.pc)
        .collect();
    for pc in [
        0x4012c8, 0x4012d0, 0x4012e0, 0x4012e8, 0x4012f0, 0x401300, 0x401308,
    ] {
        assert!(targets.contains(&pc));
    }
    Ok(())
}
#[test]
fn live_concolic_medium_and_hard_and_bonus_benchmarks() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    gates(
        &root.join("concolic/bin/concolic_medium.elf"),
        "parse_packet",
        0x401252,
        Some(0x20a7),
    )?;
    let hard = root.join("concolic/bin/concolic_hard.elf");
    gates(&hard, "crc32c_gate", 0x401270, Some(0x9001))?;
    gates(&hard, "crc32c_framed_packet", 0x4012da, None)?;
    let p = Program::<Elf64>::open_elf(&hard)?;
    let vm = p
        .function_by_name("state_vm_dispatch")?
        .concolic()
        .sym_reg(X86Reg::RDI)?
        .reg_u64(X86Reg::RSI, 10)?
        .reg_u64(X86Reg::RDX, 5)?
        .max_runs(16)
        .indirect_targets(16)
        .run()?;
    assert_eq!(vm.failures_count, 0);
    assert!(
        vm.indirect_complete
            && vm.undefined_flags_reads > 0
            && vm.has_limitation(SearchLimitation::X86UndefinedFlagsFixedZero)
    );
    assert_eq!(
        vm.indirect_targets
            .iter()
            .map(|t| t.address.pc)
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([0x401210, 0x401220, 0x401230, 0x401240])
    );
    let obf = Program::<Elf64>::open_elf(root.join("bin/obf_easy.elf"))?;
    let opaque = obf
        .function_by_name("opaque_parity_branch")?
        .concolic()
        .sym_reg(X86Reg::RDI)?
        .reg_u64(X86Reg::RSI, 0)?
        .max_runs(16)
        .run()?;
    assert_eq!(opaque.failures_count, 0);
    assert_eq!(opaque.solver.unsat, 1);
    let p = Program::<Elf64>::open_elf(root.join("bin/c_sys_easy.elf"))?;
    let tlv = p
        .function_by_name("tlv_feed_byte")?
        .concolic()
        .reg_u64(X86Reg::RDI, 0x200000)?
        .sym_ram(GuestSpan::new(0x200000, ByteLen(16)))?
        .sym_reg(X86Reg::RSI)?
        .include_initial_data()
        .max_runs(16)
        .run()?;
    assert_eq!(tlv.failures_count, 0);
    assert_eq!(tlv.undefined_flags_reads, 0);
    assert!(tlv.runs > 1 && tlv.branches_covered > 1 && tlv.indirect_targets.len() > 1);
    let fsm = p
        .function_by_name("step_global_fsm")?
        .concolic()
        .sym_reg(X86Reg::RDI)?
        .include_initial_data()
        .max_runs(16)
        .run()?;
    assert_eq!(fsm.failures_count, 0);
    assert!(fsm.branches_covered >= 4);
    assert!(
        fsm.indirect_targets
            .iter()
            .any(|t| t.address.pc == 0x4011e0)
    );
    Ok(())
}
