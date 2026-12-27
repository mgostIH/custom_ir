//! VEX, SSE and AVX2 semantics on in-memory instructions and both benchmark builds.
use ir_sdk::{Elf64, Program, target::X86Reg};
#[path = "eval_support/elf.rs"]
#[allow(dead_code, reason = "shared executable fixture variants")]
mod fixture;

use arch_common::registers::x86::LONG;
use arch_common::{Lifter, Window};
use ir_core::{
    ast::{Bits, Op, RegId, Term, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::path::PathBuf;

fn modern_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../ir_benchmarks/x64_modern/bin")
}
#[test]
fn self_contained_vex256_fma3_and_vzeroupper_semantics() {
    let lifter = arch_x86::X86;
    let addr = Address {
        context: LONG,
        pc: 0x401000,
    };
    let xmm_w = Width::new(128).expect("128");

    // vzeroupper (C5 F8 77) must write 0 to all 16 ymm0h..15h and touch zero xmm0..15.
    let vzu = lifter
        .lift(Window {
            address: addr,
            bytes: &[0xc5, 0xf8, 0x77],
        })
        .expect("vzeroupper");
    let vzu_writes: Vec<RegId> = vzu
        .function
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| {
            if let Op::WriteReg(r, _) = i.op {
                Some(r)
            } else {
                None
            }
        })
        .collect();
    assert!((48..64).all(|id| vzu_writes.contains(&RegId(id))));
    assert!(!(32..48).any(|id| vzu_writes.contains(&RegId(id))));

    // vzeroall (C5 FC 77) must write 0 to all 16 xmm0..15 AND all 16 ymm0h..15h.
    let vza = lifter
        .lift(Window {
            address: addr,
            bytes: &[0xc5, 0xfc, 0x77],
        })
        .expect("vzeroall");
    let vza_writes: Vec<RegId> = vza
        .function
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| {
            if let Op::WriteReg(r, _) = i.op {
                Some(r)
            } else {
                None
            }
        })
        .collect();
    assert!((32..64).all(|id| vza_writes.contains(&RegId(id))));

    // vfmadd231ps ymm0, ymm1, ymm2 (C4 E2 75 B8 C2) must emit FpKind::Fma (never Mul+Add).
    let fma = lifter
        .lift(Window {
            address: addr,
            bytes: &[0xc4, 0xe2, 0x75, 0xb8, 0xc2],
        })
        .expect("vfmadd231ps");
    let fma_count = fma
        .function
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| matches!(i.op, Op::Fp(fp) if fp.kind == ir_core::ast::FpKind::Fma))
        .count();
    assert_eq!(fma_count, 8, "vfmadd231ps ymm must emit 8 fused Fma ops");

    // Legacy `paddd xmm0, xmm1` preserves ymm0h; VEX.128 `vpaddd xmm0, xmm1, xmm0` zeros ymm0h.
    struct Env(Ram);
    impl MachineEnv for Env {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            self.0.event(e)
        }
    }
    let sentinel = Bits::from_le_bytes(xmm_w, &[0xa5; 16]);
    let init_env = || {
        let mut ram = Ram::default();
        ram.regs.insert(RegId(32), Bits::from_u64(xmm_w, 1));
        ram.regs.insert(RegId(33), Bits::from_u64(xmm_w, 2));
        ram.regs.insert(RegId(48), sentinel.clone());
        ram.regs.insert(RegId(49), sentinel.clone());
        Env(ram)
    };
    let sse = lifter
        .lift(Window {
            address: addr,
            bytes: &[0x66, 0x0f, 0xfe, 0xc1],
        })
        .expect("paddd");
    let mut env1 = init_env();
    let sse_exec = Executable::new(&sse.function).expect("sse exec");
    let mut sse_state = sse_exec.start(&[]).expect("sse start");
    assert!(matches!(
        sse_state.run(&mut env1, 64).expect("sse run"),
        Exit::IndirectJump(_)
    ));
    assert_eq!(
        env1.0.regs[&RegId(48)],
        sentinel,
        "legacy SSE paddd must preserve ymm0h"
    );

    let vex = lifter
        .lift(Window {
            address: addr,
            bytes: &[0xc5, 0xf1, 0xfe, 0xc0],
        })
        .expect("vpaddd");
    assert!(!vex.function.blocks.iter().any(|b| matches!(
        b.term,
        Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
    )));
    let mut env2 = init_env();
    let vex_exec = Executable::new(&vex.function).expect("vex exec");
    let mut vex_state = vex_exec.start(&[]).expect("vex start");
    assert!(matches!(
        vex_state.run(&mut env2, 64).expect("vex run"),
        Exit::IndirectJump(_)
    ));
    assert_eq!(
        env2.0.regs[&RegId(48)],
        Bits::from_u64(xmm_w, 0),
        "VEX.128 vpaddd must zero ymm0h"
    );

    // vinserti128 ymm0, ymm1, xmm2, 1 (C4 E3 75 38 C2 01) must NOT read unused ymm1h (RegId(49)).
    let vins = lifter
        .lift(Window {
            address: addr,
            bytes: &[0xc4, 0xe3, 0x75, 0x38, 0xc2, 0x01],
        })
        .expect("vinserti128");
    let vins_reads: Vec<RegId> = vins
        .function
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| {
            if let Op::ReadReg(r, _) = i.op {
                Some(r)
            } else {
                None
            }
        })
        .collect();
    assert!(
        vins_reads.contains(&RegId(33)),
        "vinserti128 imm=1 must read xmm1"
    );
    assert!(
        vins_reads.contains(&RegId(34)),
        "vinserti128 imm=1 must read xmm2"
    );
    assert!(
        !vins_reads.contains(&RegId(49)),
        "vinserti128 imm=1 must NOT read unused ymm1h"
    );

    let read_regs = |bytes: &[u8]| -> Vec<RegId> {
        let lifted = lifter
            .lift(Window {
                address: addr,
                bytes,
            })
            .expect("lift");
        lifted
            .function
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| {
                if let Op::ReadReg(r, _) = i.op {
                    Some(r)
                } else {
                    None
                }
            })
            .collect()
    };
    // vperm2i128 ymm0, ymm1, ymm2, 0x20 -> only xmm1 (33) and xmm2 (34).
    let vp2 = read_regs(&[0xc4, 0xe3, 0x75, 0x46, 0xc2, 0x20]);
    assert!(vp2.contains(&RegId(33)) && vp2.contains(&RegId(34)));
    assert!(!vp2.contains(&RegId(49)) && !vp2.contains(&RegId(50)));
    // vpermq ymm0, ymm1, 0x00 -> only xmm1 (33).
    let vpq = read_regs(&[0xc4, 0xe3, 0xfd, 0x00, 0xc1, 0x00]);
    assert!(vpq.contains(&RegId(33)) && !vpq.contains(&RegId(49)));
    // vpblendd ymm0, ymm1, ymm2, 0xf0 -> only xmm1 (33) and ymm2h (50).
    let vpbd = read_regs(&[0xc4, 0xe3, 0x75, 0x02, 0xc2, 0xf0]);
    assert!(vpbd.contains(&RegId(33)) && vpbd.contains(&RegId(50)));
    assert!(!vpbd.contains(&RegId(49)) && !vpbd.contains(&RegId(34)));
    // vblendps ymm0, ymm1, ymm2, 0xf0 -> only xmm1 (33) and ymm2h (50).
    let vbps = read_regs(&[0xc4, 0xe3, 0x75, 0x0c, 0xc2, 0xf0]);
    assert!(vbps.contains(&RegId(33)) && vbps.contains(&RegId(50)));
    assert!(!vbps.contains(&RegId(49)) && !vbps.contains(&RegId(34)));
}

#[test]
fn eval_rflags_validation_and_conflict_checks() {
    let p = Program::<Elf64>::from_elf_bytes(fixture::image()).expect("machine");
    let f = p.function_by_name("opaque").expect("opaque");
    let valid = f
        .eval()
        .rflags(0x246)
        .expect("valid RFLAGS")
        .run()
        .expect("emulate");
    assert_eq!(
        valid.initial_regs[&arch_common::registers::x86::ZF].low_u64(),
        1
    );
    for invalid in [0, 2, 0x200, 0x302, 0x10000 | 0x202] {
        assert!(f.eval().rflags(invalid).is_err());
    }
    assert!(
        f.eval()
            .rflags(0x246)
            .expect("valid")
            .reg_u64(X86Reg::ZF, 0)
            .is_err()
    );
    assert!(
        f.eval()
            .reg_u64(X86Reg::ZF, 0)
            .expect("valid")
            .rflags(0x246)
            .is_err()
    );
}
#[test]
fn x64_bmi_vex128_and_avx2_fma_lift_cleanly() {
    let dir = modern_dir();
    let bmi = dir.join("x64_bmi_vex128.elf");
    let avx2 = dir.join("x64_avx2_fma.elf");
    if !bmi.is_file() || !avx2.is_file() {
        eprintln!("skipping external x64_modern AVX2/FMA test: fixtures absent");
        return;
    }
    for (path, rsi, rdx) in [
        (&avx2, 0x49, 0x459454f77290d411),
        (&bmi, 0xfefcfef8fefc8883, 0x759f99feb7af5978),
    ] {
        let p = Program::<Elf64>::open_elf(path).expect("modern image");
        let output = p
            .function_by_name("main")
            .expect("entry")
            .eval()
            .reg_u64(X86Reg::MXCSR, 0x1f80)
            .expect("controls")
            .max_steps(50000)
            .expect("budget")
            .run()
            .expect("driver");
        assert!(
            matches!(
                output.stop,
                ir_sdk::eval::EvalStop::UnmappedRead { addr: 0x403000, .. }
            ),
            "{:?}",
            output.stop
        );
        assert_eq!(output.register(X86Reg::RSI).expect("rsi").low_u64(), rsi);
        assert_eq!(output.register(X86Reg::RDX).expect("rdx").low_u64(), rdx);
        for name in if path == &avx2 {
            &["avx2_memchr_kernel"][..]
        } else {
            &["vex128_scalar_packed", "vex128_vs_sse_upper_half"]
        } {
            let f = p.function_by_name(name).expect("kernel");
            let image = p.image();
            let memory = ir_workbench::claim::MachineMemory::new(image, None).expect("memory");
            let s = ir_workbench::claim::prepare_machine(
                image,
                ir_workbench::claim::MachinePreparation::new(&memory, f.address()),
            )
            .expect("lift");
            assert!(
                !s.prepared.function().blocks.iter().any(|b| matches!(
                    b.term,
                    Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                )),
                "{name}"
            );
        }
        let stripped =
            Program::<Elf64>::open_elf(path.with_extension("stripped.elf")).expect("stripped");
        assert!(
            !ir_sdk::index::IndexBuildRequest::new(&stripped)
                .build()
                .expect("index")
                .artifact
                .functions
                .is_empty()
        );
    }
}
mod r72 {
    #[test]
    fn self_contained_vex_refusal_and_tier1_pipeline_invariants() {
        // Runs unconditionally even on clean checkouts without external `ir_benchmarks`.
        use arch_common::{Lifter, Window};
        use ir_core::{ast::Term, provenance::Address};

        let lifter = arch_x86::X86;
        let addr = Address {
            context: arch_common::registers::x86::LONG,
            pc: 0x401000,
        };

        // VEX.128 `vaddps xmm0, xmm1, xmm2` (C5 F0 58 C2) MUST lift cleanly and zero ymm0h (`RegId(48)`).
        let vex_vec = lifter
            .lift(Window {
                address: addr,
                bytes: &[0xc5, 0xf0, 0x58, 0xc2],
            })
            .expect("lift vaddps");
        assert!(
            !vex_vec.function.blocks.iter().any(|b| {
                matches!(
                    b.term,
                    Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                )
            }),
            "VEX.128 vaddps must lift cleanly in R73"
        );
        assert!(
        vex_vec.function.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
            matches!(inst.op, ir_core::ast::Op::WriteReg(ir_core::ast::RegId(48), w) if w.bits() == 128)
        }),
        "VEX.128 vaddps targeting xmm0 must write ymm0h (RegId(48)) to zero upper half"
    );

        // BMI1 `andn rax, rcx, rdx` (C4 E2 F0 F2 C2) MUST lift cleanly (no Unimplemented).
        let bmi_andn = lifter
            .lift(Window {
                address: addr,
                bytes: &[0xc4, 0xe2, 0xf0, 0xf2, 0xc2],
            })
            .expect("lift andn");
        assert!(
            !bmi_andn.function.blocks.iter().any(|b| {
                matches!(
                    b.term,
                    Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                )
            }),
            "BMI1 andn must lift cleanly"
        );

        // `syscall` (0F 05) MUST remain strictly trap-only TrapExit(Unimplemented)
        // with ZERO Barrier or Havoc ops (separate track).
        let sys = lifter
            .lift(Window {
                address: addr,
                bytes: &[0x0f, 0x05],
            })
            .expect("lift syscall");
        assert_eq!(
            sys.function.blocks.len(),
            1,
            "syscall must lift to a single trap block"
        );
        assert!(
            matches!(
                sys.function.blocks[0].term,
                Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
            ),
            "syscall must terminate in TrapExit(Unimplemented)"
        );
        assert!(
            sys.function.blocks[0].insts.iter().all(|inst| {
                !matches!(
                    inst.op,
                    ir_core::ast::Op::Barrier(_) | ir_core::ast::Op::Havoc(_)
                )
            }),
            "syscall must not emit Barrier or Havoc ops"
        );

        // `prefetcht0 [r8]` (41 0F 18 08) MUST be a pure architectural no-op (zero ReadReg / ReadMem).
        let pref = lifter
            .lift(Window {
                address: addr,
                bytes: &[0x41, 0x0f, 0x18, 0x08],
            })
            .expect("lift prefetcht0");
        assert!(
            pref.function
                .blocks
                .iter()
                .flat_map(|b| b.insts.iter())
                .all(|inst| {
                    !matches!(
                        inst.op,
                        ir_core::ast::Op::ReadReg(..) | ir_core::ast::Op::ReadMem(_)
                    )
                }),
            "prefetcht0 must not read address registers or memory"
        );

        // `movss xmm0, xmm1` via 0F 11 reg-to-reg encoding (F3 0F 11 C8) MUST preserve upper 96 bits of xmm0!
        let movss_0f11 = lifter
            .lift(Window {
                address: addr,
                bytes: &[0xf3, 0x0f, 0x11, 0xc8],
            })
            .expect("lift movss 0F 11 reg-reg");
        let xmm0_id = ir_core::ast::RegId(32);
        assert!(
            movss_0f11
                .function
                .blocks
                .iter()
                .flat_map(|b| b.insts.iter())
                .any(|inst| { matches!(inst.op, ir_core::ast::Op::ReadReg(r, _) if r == xmm0_id) }),
            "movss 0F 11 reg-to-reg must read destination xmm0 to preserve upper 96 bits"
        );

        // `popfq` (9D) MUST trap Unimplemented if unmodeled user-writable RFLAGS bits (ID/TF/AC) are set.
        let popfq = lifter
            .lift(Window {
                address: addr,
                bytes: &[0x9d],
            })
            .expect("lift popfq");
        assert!(
            popfq.function.blocks.iter().any(|b| {
                matches!(
                    b.term,
                    Term::TrapExit(ir_core::ast::TrapReason::Unimplemented)
                )
            }),
            "popfq must guard unmodeled user-writable RFLAGS bits with TrapExit(Unimplemented)"
        );
    }

    #[test]
    fn self_contained_r72_sol_soundness_edge_cases() {
        use arch_common::{
            Lifter, Window,
            registers::x86::{AF, CF, DF, LONG, OF, PF, RSP, SF, ZF},
        };
        use ir_core::{
            ast::{Bits, RegId, TrapReason, Width},
            provenance::Address,
        };
        use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
        use std::collections::BTreeMap;

        struct TinyHost {
            regs: BTreeMap<RegId, Bits>,
            mem: BTreeMap<u64, u8>,
        }
        impl TinyHost {
            fn new() -> Self {
                Self {
                    regs: BTreeMap::new(),
                    mem: BTreeMap::new(),
                }
            }
            fn set_u64(&mut self, r: RegId, v: u64) {
                self.regs.insert(r, Bits::from_u64(Width::B64, v));
            }
            fn set_u128(&mut self, r: RegId, v: u128) {
                self.regs.insert(
                    r,
                    Bits::from_le_bytes(Width::new(128).expect("128"), &v.to_le_bytes()),
                );
            }
            fn set_flag(&mut self, r: RegId, v: bool) {
                self.regs.insert(r, Bits::from_u64(Width::B1, u64::from(v)));
            }
            fn write_bytes(&mut self, addr: u64, bytes: &[u8]) {
                for (i, &b) in bytes.iter().enumerate() {
                    self.mem.insert(addr + i as u64, b);
                }
            }
        }
        impl MachineEnv for TinyHost {
            fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
                match event {
                    Event::ReadReg(id, width) => {
                        let v = self
                            .regs
                            .get(&id)
                            .cloned()
                            .ok_or_else(|| format!("missing reg {id:?}"))?;
                        assert_eq!(v.width(), width);
                        Ok(Some(v))
                    }
                    Event::WriteReg(id, val) => {
                        self.regs.insert(id, val.clone());
                        Ok(None)
                    }
                    Event::ReadMem(addr, access) => {
                        let n = usize::from(access.width.bits() / 8);
                        let mut buf = Vec::with_capacity(n);
                        for i in 0..n {
                            let Some(&b) = self.mem.get(&addr.wrapping_add(i as u64)) else {
                                return Err("unmapped read".into());
                            };
                            buf.push(b);
                        }
                        Ok(Some(Bits::from_le_bytes(access.width, &buf)))
                    }
                    Event::WriteMem(addr, access, val) => {
                        let n = usize::from(access.width.bits() / 8);
                        let bytes = val.to_le_bytes();
                        for (i, &b) in bytes.iter().take(n).enumerate() {
                            self.mem.insert(addr.wrapping_add(i as u64), b);
                        }
                        Ok(None)
                    }
                    Event::Trap(_) | Event::Barrier(_) => Ok(None),
                    other @ (Event::ReadInput(..)
                    | Event::DeviceRead(..)
                    | Event::DeviceWrite(..)) => Err(format!("unexpected event {other:?}")),
                }
            }
        }

        let run_fn = |func: &ir_core::ast::Function, host: &mut TinyHost| -> Result<Exit, String> {
            let compiled = Executable::new(func)?;
            let mut m = compiled.start(&[])?;
            for _ in 0..200 {
                match m.step(host)? {
                    Step::Advanced(_) => {}
                    Step::Exit(exit) => return Ok(exit),
                }
            }
            Err("step limit".into())
        };

        let lifter = arch_x86::X86;
        let addr = Address {
            context: LONG,
            pc: 0x401000,
        };

        // 1. `0F 11` reg-to-reg `movss xmm0, xmm1` & `movsd xmm0, xmm1` preserve upper XMM bits.
        let xmm0 = RegId(32);
        let xmm1 = RegId(33);
        for (bytes, mask_keep, expected) in [
            (
                &[0xf3u8, 0x0f, 0x11, 0xc8][..], // movss xmm0, xmm1 (0F 11)
                !0xffff_ffffu128,
                0xdead_beef_cafe_babe_1122_3344_aabb_ccdd_u128,
            ),
            (
                &[0xf2u8, 0x0f, 0x11, 0xc8][..], // movsd xmm0, xmm1 (0F 11)
                !0xffff_ffff_ffff_ffffu128,
                0xdead_beef_cafe_babe_5566_7788_aabb_ccdd_u128,
            ),
        ] {
            let lifted = lifter
                .lift(Window {
                    address: addr,
                    bytes,
                })
                .expect("lift 0F 11 movs*");
            let mut host = TinyHost::new();
            host.set_u128(xmm0, 0xdead_beef_cafe_babe_1122_3344_9999_8888);
            host.set_u128(xmm1, 0x0000_0000_0000_0000_5566_7788_aabb_ccdd);
            let exit = run_fn(&lifted.function, &mut host).expect("eval 0F 11");
            assert!(
                matches!(exit, Exit::IndirectJump(_)),
                "unexpected exit: {exit:?}"
            );
            let got =
                u128::from_le_bytes(host.regs[&xmm0].to_le_bytes().try_into().expect("16 bytes"));
            assert_eq!(got, expected, "upper bits clobbered (mask {mask_keep:#x})");
        }

        // 2. `popfq` with ID=1 (0x200202) or NT=1 (0x4202) traps Unimplemented BEFORE modifying
        //    RSP or flags; `popfq` with modeled bits (0x00000246) commits RSP and ZF=1/PF=1.
        let popfq = lifter
            .lift(Window {
                address: addr,
                bytes: &[0x9d],
            })
            .expect("lift popfq");
        for bad_rflags in [0x0020_0202u64, 0x0000_4202u64] {
            let mut host = TinyHost::new();
            host.set_u64(RSP, 0x7000);
            host.set_flag(ZF, false);
            host.write_bytes(0x7000, &bad_rflags.to_le_bytes());
            let exit = run_fn(&popfq.function, &mut host).expect("eval popfq unmodeled bit");
            assert_eq!(
                exit,
                Exit::Trap(TrapReason::Unimplemented),
                "expected trap for rflags={bad_rflags:#x}"
            );
            assert_eq!(
                host.regs[&RSP].low_u64(),
                0x7000,
                "RSP must stay uncommitted on trap"
            );
            assert_eq!(
                host.regs[&ZF].low_u64(),
                0,
                "ZF must stay uncommitted on trap"
            );
        }
        {
            let mut host = TinyHost::new();
            host.set_u64(RSP, 0x7000);
            host.write_bytes(0x7000, &0x0000_0246u64.to_le_bytes()); // ZF=1, PF=1
            let exit = run_fn(&popfq.function, &mut host).expect("eval popfq ok");
            assert!(matches!(exit, Exit::IndirectJump(_)));
            assert_eq!(host.regs[&RSP].low_u64(), 0x7008);
            assert_eq!(host.regs[&ZF].low_u64(), 1);
            assert_eq!(host.regs[&PF].low_u64(), 1);
            assert_eq!(host.regs[&CF].low_u64(), 0);
            assert_eq!(host.regs[&AF].low_u64(), 0);
            assert_eq!(host.regs[&SF].low_u64(), 0);
            assert_eq!(host.regs[&DF].low_u64(), 0);
            assert_eq!(host.regs[&OF].low_u64(), 0);
        }

        // 3. `repe scasb` (F3 AE): byte 0 matches AL, byte 1 faults (unmapped).
        //    Per Intel SDM, RCX/RDI advance for iteration 0 while entry ZF=0 is preserved!
        let repe_scasb = lifter
            .lift(Window {
                address: addr,
                bytes: &[0xf3, 0xae],
            })
            .expect("lift repe scasb");
        {
            let mut host = TinyHost::new();
            host.set_u64(RegId(0), 0x41); // RAX/AL = 'A'
            host.set_u64(RegId(1), 2); // RCX = 2
            host.set_u64(RegId(7), 0x5000); // RDI = 0x5000
            host.set_flag(DF, false);
            host.set_flag(ZF, false); // Entry ZF = 0!
            host.write_bytes(0x5000, &[0x41]); // byte 0 matches 'A'; byte 1 (0x5001) is unmapped -> fault!
            let res = run_fn(&repe_scasb.function, &mut host);
            assert_eq!(res, Err("unmapped read".into()), "iteration 2 must fault");
            assert_eq!(
                host.regs[&RegId(1)].low_u64(),
                1,
                "RCX must retain iteration 1 progress"
            );
            assert_eq!(
                host.regs[&RegId(7)].low_u64(),
                0x5001,
                "RDI must retain iteration 1 progress"
            );
            assert_eq!(
                host.regs[&ZF].low_u64(),
                0,
                "entry ZF=0 must remain untouched on mid-loop fault"
            );
        }

        // 4. `prefetcht0 [r8]` with completely unseeded `r8` evaluates cleanly!
        let pref = lifter
            .lift(Window {
                address: addr,
                bytes: &[0x41, 0x0f, 0x18, 0x08],
            })
            .expect("lift prefetch");
        let mut host = TinyHost::new();
        let exit = run_fn(&pref.function, &mut host).expect("eval prefetch with unseeded r8");
        assert!(matches!(exit, Exit::IndirectJump(_)));

        // 5. `repne scasb` (F2 AE) with RCX = 0 and completely unseeded RAX, RDI, and DF
        //    must reach fallthrough cleanly without reading RAX or DF!
        let repne_scasb = lifter
            .lift(Window {
                address: addr,
                bytes: &[0xf2, 0xae],
            })
            .expect("lift repne scasb");
        let mut host = TinyHost::new();
        host.set_u64(RegId(1), 0); // RCX = 0 only; RAX, RDI, DF unseeded!
        let exit = run_fn(&repne_scasb.function, &mut host).expect("eval zero-count repne scasb");
        assert!(
            matches!(exit, Exit::IndirectJump(_)),
            "expected fallthrough: {exit:?}"
        );
        assert_eq!(host.regs[&RegId(1)].low_u64(), 0);
    }
}
