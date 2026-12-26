#![allow(clippy::unwrap_used, reason = "unit test assertions")]
use arch_common::{Lifter, Window};
use arch_x86::feature::{
    ENV_CPUID_0_EAX, ENV_CPUID_0_EBX, ENV_CPUID_0_ECX, ENV_CPUID_0_EDX, ENV_CPUID_1_EAX, ENV_CPUID_1_EBX,
    ENV_CPUID_1_ECX, ENV_CPUID_1_EDX, ENV_CPUID_7_0_EAX, ENV_CPUID_7_0_EBX, ENV_CPUID_7_0_ECX, ENV_CPUID_7_0_EDX,
    ENV_REGS, ENV_REG_BASE, ENV_XCR0, FeatureLifter, FeatureReq, InstructionClass, TRAP_CPUID_LEAF7_EXCEEDS_MAX,
    TRAP_MISSING_AVX, TRAP_MISSING_AVX2, TRAP_MISSING_BMI1, TRAP_MISSING_BMI2, TRAP_MISSING_CPUID_LEAF7,
    TRAP_MISSING_FMA, TRAP_MISSING_OSXSAVE, TRAP_MISSING_POPCNT, TRAP_MISSING_SSE3, TRAP_MISSING_SSE4_1,
    TRAP_MISSING_XSAVE, TRAP_UNSUPPORTED_CPUID_LEAF, TRAP_UNSUPPORTED_XGETBV_INDEX, ViolationKind, classify,
    classify_bytes,
};
use iced_x86::{CpuidFeature, Decoder, DecoderOptions};
use ir_core::{
    ast::{Bits, RegId, Width},
    provenance::Address,
    verify::verify,
};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use std::collections::BTreeMap;

const BASE_PC: u64 = 0x1000;

fn decode_one(bytes: &[u8]) -> iced_x86::Instruction {
    let mut dec = Decoder::with_ip(64, bytes, BASE_PC, DecoderOptions::NONE);
    let inst = dec.decode();
    assert!(!inst.is_invalid(), "invalid encoding: {bytes:02x?}");
    assert_eq!(inst.len(), bytes.len(), "trailing bytes in {bytes:02x?}");
    inst
}

fn eval_lifted(
    lifted: &arch_common::Lifted,
    mut regs: BTreeMap<RegId, Bits>,
) -> (Result<Exit, ir_core::ast::TrapReason>, BTreeMap<RegId, Bits>) {
    verify(&lifted.function).expect("lifted IR verifies");
    let exe = Executable::new(&lifted.function).expect("executable");
    let mut m = exe.start(&[]).expect("start");
    struct Env<'a> {
        regs: &'a mut BTreeMap<RegId, Bits>,
        last_trap: Option<ir_core::ast::TrapReason>,
    }
    impl MachineEnv for Env<'_> {
        fn havoc(&mut self, _w: Width) -> Result<Bits, String> {
            Err("unexpected havoc".into())
        }
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadReg(r, w) => Ok(Some(
                    self.regs.get(&r).cloned().unwrap_or_else(|| Bits::from_u64(w, 0)),
                )),
                Event::WriteReg(r, v) => {
                    self.regs.insert(r, v.clone());
                    Ok(None)
                }
                Event::Trap(reason) => {
                    self.last_trap = Some(reason);
                    Err(format!("TRAP:{reason:?}"))
                }
                Event::ReadMem(..)
                | Event::WriteMem(..)
                | Event::ReadInput(..)
                | Event::Barrier(_)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..) => Err(format!("unexpected event: {event:?}")),
            }
        }
    }
    let mut env = Env { regs: &mut regs, last_trap: None };
    let exit = loop {
        match m.step(&mut env) {
            Ok(ir_eval::Step::Advanced(_)) => {}
            Ok(ir_eval::Step::Exit(e)) => break Ok(e),
            Err(msg) if msg.starts_with("TRAP:") => {
                break Err(env.last_trap.expect("recorded trap"));
            }
            Err(e) => panic!("eval failed: {e}"),
        }
    };
    (exit, regs)
}

#[test]
fn env_lanes_are_disjoint_from_arch_bank_and_rflags() {
    const { assert!(ENV_REG_BASE >= 64) };
    for (id, width, name) in ENV_REGS {
        assert!(id.0 >= 64 && id.0 < u16::MAX, "collision on {name}");
        assert!(arch_common::registers::x86::BANK.register(id).is_none(), "{name} in x86 BANK");
        let desc = FeatureLifter::lossless().register(id).expect("env descriptor");
        assert_eq!((desc.id, desc.width, desc.name), (id, width, name));
    }
    assert!(arch_x86::X86.register(ENV_CPUID_0_EAX).is_none());
}

#[test]
fn classifies_exact_encodings_and_matches_iced_cpuid_features() {
    // Dispatch instructions
    let cpuid = decode_one(&[0x0f, 0xa2]);
    assert_eq!(classify(&cpuid), InstructionClass::Cpuid);
    assert_eq!(cpuid.cpuid_features(), &[CpuidFeature::CPUID]);

    let xgetbv = decode_one(&[0x0f, 0x01, 0xd0]);
    assert_eq!(classify(&xgetbv), InstructionClass::Xgetbv);
    assert_eq!(xgetbv.cpuid_features(), &[CpuidFeature::XSAVE]);

    // CRC32 (SSE4.2)
    let crc32_r32_r8 = decode_one(&[0xf2, 0x0f, 0x38, 0xf0, 0xc1]); // crc32 eax, cl
    let crc32_r64_r64 = decode_one(&[0xf2, 0x48, 0x0f, 0x38, 0xf1, 0xc7]); // crc32 rax, rdi
    assert_eq!(classify(&crc32_r32_r8), InstructionClass::Guarded(FeatureReq::Sse4_2));
    assert_eq!(classify(&crc32_r64_r64), InstructionClass::Guarded(FeatureReq::Sse4_2));
    assert!(crc32_r32_r8.cpuid_features().contains(&CpuidFeature::SSE4_2));
    assert!(crc32_r64_r64.cpuid_features().contains(&CpuidFeature::SSE4_2));

    // Legacy PCLMULQDQ
    let pclmul = decode_one(&[0x66, 0x0f, 0x3a, 0x44, 0xc1, 0x00]); // pclmulqdq xmm0, xmm1, 0
    assert_eq!(classify(&pclmul), InstructionClass::Guarded(FeatureReq::Pclmulqdq));
    assert!(pclmul.cpuid_features().contains(&CpuidFeature::PCLMULQDQ));

    // Legacy PMADDUBSW (XMM = SSSE3; MMX fails closed!)
    let pmaddubsw_xmm = decode_one(&[0x66, 0x0f, 0x38, 0x04, 0xc1]); // pmaddubsw xmm0, xmm1
    assert_eq!(classify(&pmaddubsw_xmm), InstructionClass::Guarded(FeatureReq::Ssse3));
    assert!(pmaddubsw_xmm.cpuid_features().contains(&CpuidFeature::SSSE3));

    let pmaddubsw_mm = decode_one(&[0x0f, 0x38, 0x04, 0xc1]); // pmaddubsw mm0, mm1
    assert!(
        matches!(classify(&pmaddubsw_mm), InstructionClass::UnsupportedFeature { .. }),
        "MMX pmaddubsw must fail closed"
    );

    // VEX VPMADDUBSW 128-bit (AVX) vs 256-bit (AVX2)
    let vpmadd_128 = decode_one(&[0xc4, 0xe2, 0x71, 0x04, 0xc2]); // vpmaddubsw xmm0, xmm1, xmm2
    let vpmadd_256 = decode_one(&[0xc4, 0xe2, 0x75, 0x04, 0xc2]); // vpmaddubsw ymm0, ymm1, ymm2
    assert_eq!(classify(&vpmadd_128), InstructionClass::Guarded(FeatureReq::Avx));
    assert_eq!(classify(&vpmadd_256), InstructionClass::Guarded(FeatureReq::Avx2));
    assert!(vpmadd_128.cpuid_features().contains(&CpuidFeature::AVX));
    assert!(vpmadd_256.cpuid_features().contains(&CpuidFeature::AVX2));

    // VEX VPADDD 128-bit (AVX) vs 256-bit (AVX2)
    let vpaddd_128 = decode_one(&[0xc5, 0xf1, 0xfe, 0xc2]); // vpaddd xmm0, xmm1, xmm2
    let vpaddd_256 = decode_one(&[0xc5, 0xf5, 0xfe, 0xc2]); // vpaddd ymm0, ymm1, ymm2
    assert_eq!(classify(&vpaddd_128), InstructionClass::Guarded(FeatureReq::Avx));
    assert_eq!(classify(&vpaddd_256), InstructionClass::Guarded(FeatureReq::Avx2));
    assert!(vpaddd_128.cpuid_features().contains(&CpuidFeature::AVX));
    assert!(vpaddd_256.cpuid_features().contains(&CpuidFeature::AVX2));

    // Baseline-safe legacy instructions
    for bytes in [
        &[0x31, 0xc0][..],             // xor eax, eax
        &[0x53][..],                   // push rbx
        &[0x5b][..],                   // pop rbx
        &[0xc3][..],                   // ret
        &[0x66, 0x0f, 0xfe, 0xc1][..], // paddd xmm0, xmm1 (SSE2)
    ] {
        assert_eq!(classify_bytes(bytes, BASE_PC).unwrap(), InstructionClass::BaselineSafe, "{bytes:02x?}");
    }

    // FMA3 is separate from both AVX and AVX2.
    let fma = decode_one(&[0xc4, 0xe2, 0xf1, 0x98, 0xc2]); // vfmadd132pd xmm0, xmm1, xmm2
    assert_eq!(classify(&fma), InstructionClass::Guarded(FeatureReq::Fma));
    assert!(fma.cpuid_features().contains(&CpuidFeature::FMA));

    // Unknown feature-bearing encodings MUST fail closed (never BaselineSafe!).
    // AVX-512F: vaddps zmm0, zmm1, zmm2
    let avx512 = decode_one(&[0x62, 0xf1, 0x74, 0x48, 0x58, 0xc2]);
    assert!(matches!(classify(&avx512), InstructionClass::UnsupportedFeature { .. }));
    assert!(avx512.cpuid_features().contains(&CpuidFeature::AVX512F));

    // SHA: sha256msg1 xmm0, xmm1
    let sha = decode_one(&[0x0f, 0x38, 0xcc, 0xc1]);
    assert!(matches!(classify(&sha), InstructionClass::UnsupportedFeature { .. }));
    assert!(sha.cpuid_features().contains(&CpuidFeature::SHA));

    // VEX VPCLMULQDQ 128-bit (not the legacy encoding!) must fail closed
    let vpclmul = decode_one(&[0xc4, 0xe3, 0x71, 0x44, 0xc2, 0x00]);
    assert!(matches!(classify(&vpclmul), InstructionClass::UnsupportedFeature { .. }));
    assert!(vpclmul.cpuid_features().contains(&CpuidFeature::VPCLMULQDQ)
        || vpclmul.cpuid_features().contains(&CpuidFeature::PCLMULQDQ));

    // Extended CPUID, privileged, trapping and UMIP encodings are not baseline.
    for bytes in [
        &[0xf3, 0x0f, 0xbd, 0xc1][..], // lzcnt eax, ecx
        &[0x9f][..],             // lahf
        &[0x9e][..],             // sahf
        &[0xf4][..],             // hlt
        &[0x0f, 0x0b][..],       // ud2
        &[0xcc][..],             // int3
        &[0xfa][..],             // cli
        &[0xfb][..],             // sti
        &[0x0f, 0x08][..],       // invd
        &[0x0f, 0x09][..],       // wbinvd
        &[0x0f, 0x20, 0xc0][..], // mov rax, cr0
        &[0x0f, 0x01, 0xf0][..], // lmsw ax
        &[0x0f, 0x01, 0x07][..], // sgdt [rdi]
        &[0x0f, 0x01, 0x0f][..], // sidt [rdi]
    ] {
        assert!(
            matches!(classify_bytes(bytes, BASE_PC).unwrap(), InstructionClass::UnsupportedFeature { .. }),
            "must fail closed: {bytes:02x?}"
        );
    }
}

#[test]
fn lock_cannot_bypass_a_feature_or_dispatch_guard() {
    for bytes in [
        &[0x0f, 0xa2][..],             // cpuid
        &[0x0f, 0x01, 0xd0],           // xgetbv
        &[0x66, 0x0f, 0x38, 0x17, 1], // ptest xmm0, [rcx]
        &[0xc5, 0xf8, 0x77],           // vzeroupper
        &[0xc4, 0xe2, 0x70, 0xf2, 2], // andn eax, ecx, [rdx]
    ] {
        let mut inst = decode_one(bytes);
        inst.set_has_lock_prefix(true);
        assert!(matches!(classify(&inst), InstructionClass::UnsupportedFeature { .. }));
        let locked = [&[0xf0][..], bytes].concat();
        assert!(classify_bytes(&locked, BASE_PC).is_err(), "{locked:02x?}");
    }
}

#[test]
fn missing_features_trap_before_memory_flags_or_register_writes() {
    let address = Address { context: arch_common::registers::x86::LONG, pc: BASE_PC };
    for (bytes, trap) in [
        (&[0xf2, 0x0f, 0x12, 1][..], TRAP_MISSING_SSE3),        // movddup
        (&[0x66, 0x0f, 0x38, 0x17, 1], TRAP_MISSING_SSE4_1),    // ptest
        (&[0xf3, 0x0f, 0xb8, 1], TRAP_MISSING_POPCNT),           // popcnt
        (&[0xf3, 0x0f, 0xbc, 1], TRAP_MISSING_BMI1),             // tzcnt
        (&[0xc4, 0xe2, 0x70, 0xf2, 2], TRAP_MISSING_BMI1),       // andn
        (&[0xc4, 0xe2, 0x73, 0xf7, 2], TRAP_MISSING_BMI2),       // shrx
        (&[0xc4, 0xe2, 0x71, 0x98, 2], TRAP_MISSING_FMA),        // vfmadd132ps
        (&[0xc5, 0xfe, 0x6f, 1], TRAP_MISSING_AVX),              // vmovdqu
        (&[0xc5, 0xfd, 0x7f, 1], TRAP_MISSING_AVX),              // vmovdqa
        (&[0xc5, 0xf8, 0x77], TRAP_MISSING_AVX),                 // vzeroupper
        (&[0xc5, 0xfc, 0x77], TRAP_MISSING_AVX),                 // vzeroall
    ] {
        let lifted = FeatureLifter::lossless().lift(Window { address, bytes }).unwrap();
        let ecx = if trap == TRAP_MISSING_AVX { 0x0c00_0000 } else { 0x1c00_0000 };
        let mut env = BTreeMap::from([
            (ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 7)),
            (ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, ecx)),
            (ENV_XCR0, Bits::from_u64(Width::B64, 6)),
        ]);
        let (exit, out) = eval_lifted(&lifted, env.clone());
        assert_eq!(exit, Err(trap), "{bytes:02x?}");
        assert_eq!(out, env, "unexpected write before {trap:?}");
        assert_eq!(ViolationKind::from_trap_reason(trap).unwrap().trap_reason(), trap);
        if matches!(trap, TRAP_MISSING_BMI1 | TRAP_MISSING_BMI2) {
            env.insert(ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 6));
            env.insert(ENV_CPUID_7_0_EBX, Bits::from_u64(Width::B32, 0x108));
            assert_eq!(eval_lifted(&lifted, env).0, Err(TRAP_MISSING_CPUID_LEAF7));
        }
    }
}

#[test]
fn cpuid_and_xgetbv_enforce_clobbers_zero_ext_flags_and_guards() {
    let lifter = FeatureLifter::lossless();
    let addr = Address { context: arch_common::registers::x86::LONG, pc: BASE_PC };
    let cpuid_ir = lifter.lift(Window { address: addr, bytes: &[0x0f, 0xa2] }).unwrap();

    let base_env = || {
        BTreeMap::from([
            (ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 7)),
            (ENV_CPUID_0_EBX, Bits::from_u64(Width::B32, 0x756e_6547)),
            (ENV_CPUID_0_ECX, Bits::from_u64(Width::B32, 0x6c65_746e)),
            (ENV_CPUID_0_EDX, Bits::from_u64(Width::B32, 0x4965_6e69)),
            (ENV_CPUID_1_EAX, Bits::from_u64(Width::B32, 0x0003_06c3)),
            (ENV_CPUID_1_EBX, Bits::from_u64(Width::B32, 0x0010_0800)),
            (ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, 0x1c00_0000)),
            (ENV_CPUID_1_EDX, Bits::from_u64(Width::B32, 0xbfeb_fbff)),
            (ENV_CPUID_7_0_EAX, Bits::from_u64(Width::B32, 0)),
            (ENV_CPUID_7_0_EBX, Bits::from_u64(Width::B32, 0x20)),
            (ENV_CPUID_7_0_ECX, Bits::from_u64(Width::B32, 0)),
            (ENV_CPUID_7_0_EDX, Bits::from_u64(Width::B32, 0)),
            (ENV_XCR0, Bits::from_u64(Width::B64, 0x0000_0001_0000_0007)),
        ])
    };

    // Leaf 7.0 with max_leaf = 7 succeeds, zero-extends RAX..RDX, and preserves ZF.
    let mut regs = base_env();
    regs.insert(RegId(0), Bits::from_u64(Width::B64, 0xffff_ffff_0000_0007)); // RAX
    regs.insert(RegId(1), Bits::from_u64(Width::B64, 0xffff_ffff_0000_0000)); // RCX
    regs.insert(RegId(2), Bits::from_u64(Width::B64, 0xffff_ffff_ffff_ffff)); // RDX
    regs.insert(RegId(3), Bits::from_u64(Width::B64, 0xffff_ffff_ffff_ffff)); // RBX
    regs.insert(arch_common::registers::x86::ZF, Bits::from_u64(Width::B1, 1));
    let (exit, out) = eval_lifted(&cpuid_ir, regs);
    assert!(matches!(exit, Ok(Exit::IndirectJump(_))));
    assert_eq!(out[&RegId(0)].low_u64(), 0);
    assert_eq!(out[&RegId(3)].low_u64(), 0x20);
    assert_eq!(out[&RegId(1)].low_u64(), 0);
    assert_eq!(out[&RegId(2)].low_u64(), 0);
    assert_eq!(out[&arch_common::registers::x86::ZF].low_u64(), 1);

    // Leaf 7.0 with max_leaf = 6 traps.
    let mut regs = base_env();
    regs.insert(ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 6));
    regs.insert(RegId(0), Bits::from_u64(Width::B64, 7));
    regs.insert(RegId(1), Bits::from_u64(Width::B64, 0));
    let (exit, _) = eval_lifted(&cpuid_ir, regs);
    assert_eq!(exit, Err(TRAP_CPUID_LEAF7_EXCEEDS_MAX));

    // Unsupported leaf 0x80000001 and leaf 7.1 trap.
    for (eax, ecx) in [(0x8000_0001u64, 0u64), (2, 0), (7, 1)] {
        let mut regs = base_env();
        regs.insert(RegId(0), Bits::from_u64(Width::B64, eax));
        regs.insert(RegId(1), Bits::from_u64(Width::B64, ecx));
        let (exit, _) = eval_lifted(&cpuid_ir, regs);
        assert_eq!(exit, Err(TRAP_UNSUPPORTED_CPUID_LEAF), "eax={eax:#x} ecx={ecx}");
    }

    // XGETBV index 0 splits XCR0 into zero-extended EAX/EDX and preserves RBX/RCX/ZF.
    let xgetbv_ir = lifter.lift(Window { address: addr, bytes: &[0x0f, 0x01, 0xd0] }).unwrap();
    let mut regs = base_env();
    regs.insert(RegId(0), Bits::from_u64(Width::B64, 0xffff_ffff_ffff_ffff));
    regs.insert(RegId(1), Bits::from_u64(Width::B64, 0));
    regs.insert(RegId(2), Bits::from_u64(Width::B64, 0xffff_ffff_ffff_ffff));
    regs.insert(RegId(3), Bits::from_u64(Width::B64, 0x1234_5678_9abc_def0));
    let (exit, out) = eval_lifted(&xgetbv_ir, regs);
    assert!(matches!(exit, Ok(Exit::IndirectJump(_))));
    assert_eq!(out[&RegId(0)].low_u64(), 0x0000_0007);
    assert_eq!(out[&RegId(2)].low_u64(), 0x0000_0001);
    assert_eq!(out[&RegId(3)].low_u64(), 0x1234_5678_9abc_def0);
    assert_eq!(out[&RegId(1)].low_u64(), 0);

    // XGETBV index != 0, missing OSXSAVE, missing XSAVE each trap distinctly.
    let mut regs = base_env();
    regs.insert(RegId(1), Bits::from_u64(Width::B64, 1));
    assert_eq!(eval_lifted(&xgetbv_ir, regs).0, Err(TRAP_UNSUPPORTED_XGETBV_INDEX));

    let mut regs = base_env();
    regs.insert(ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, 1 << 26));
    assert_eq!(eval_lifted(&xgetbv_ir, regs).0, Err(TRAP_MISSING_OSXSAVE));

    let mut regs = base_env();
    regs.insert(ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, 1 << 27));
    assert_eq!(eval_lifted(&xgetbv_ir, regs).0, Err(TRAP_MISSING_XSAVE));

    // Intel SDM fault precedence: OSXSAVE/XSAVE (#UD) precede ECX != 0 (#GP(0)).
    let mut regs = base_env();
    regs.insert(ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, 0));
    regs.insert(RegId(1), Bits::from_u64(Width::B64, 1));
    assert_eq!(eval_lifted(&xgetbv_ir, regs).0, Err(TRAP_MISSING_OSXSAVE));

    // Guarded vpaddd ymm traps when AVX2 bit is clear, and executes cleanly when all prereqs hold.
    let vpaddd_ir = lifter.lift(Window { address: addr, bytes: &[0xc5, 0xf5, 0xfe, 0xc2] }).unwrap();
    let mut regs = base_env();
    regs.insert(ENV_CPUID_7_0_EBX, Bits::from_u64(Width::B32, 0));
    assert_eq!(eval_lifted(&vpaddd_ir, regs).0, Err(TRAP_MISSING_AVX2));
    let mut regs = base_env();
    regs.insert(ENV_CPUID_0_EAX, Bits::from_u64(Width::B32, 6));
    assert_eq!(eval_lifted(&vpaddd_ir, regs).0, Err(arch_x86::feature::TRAP_MISSING_CPUID_LEAF7));
    let mut regs = base_env();
    regs.insert(ENV_XCR0, Bits::from_u64(Width::B64, 0x3));
    assert_eq!(eval_lifted(&vpaddd_ir, regs).0, Err(arch_x86::feature::TRAP_MISSING_XCR0_AVX));
    let mut regs = base_env();
    regs.insert(ENV_CPUID_1_ECX, Bits::from_u64(Width::B32, (1 << 26) | (1 << 27)));
    assert_eq!(eval_lifted(&vpaddd_ir, regs).0, Err(arch_x86::feature::TRAP_MISSING_AVX));
    let (exit, _) = eval_lifted(&vpaddd_ir, base_env());
    assert!(matches!(exit, Ok(Exit::IndirectJump(_))));

    // Repeated identical CPUID and XGETBV queries return identical values.
    let (e1, r1) = eval_lifted(&cpuid_ir, {
        let mut r = base_env();
        r.insert(RegId(0), Bits::from_u64(Width::B64, 1));
        r
    });
    let (e2, r2) = eval_lifted(&cpuid_ir, {
        let mut r = base_env();
        r.insert(RegId(0), Bits::from_u64(Width::B64, 1));
        r.insert(RegId(1), Bits::from_u64(Width::B64, 99)); // subleaf ignored for leaf 1
        r
    });
    assert!(matches!(e1, Ok(Exit::IndirectJump(_))) && matches!(e2, Ok(Exit::IndirectJump(_))));
    assert_eq!(r1[&RegId(1)].low_u64(), r2[&RegId(1)].low_u64());
    assert_eq!(r1[&RegId(3)].low_u64(), r2[&RegId(3)].low_u64());
}
