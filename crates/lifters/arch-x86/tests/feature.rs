#![allow(clippy::unwrap_used, reason = "unit test assertions")]
use arch_common::{Lifter, Window};
use arch_x86::feature::{
    ENV_CPUID_0_EAX, ENV_CPUID_0_EBX, ENV_CPUID_0_ECX, ENV_CPUID_0_EDX, ENV_CPUID_1_EAX, ENV_CPUID_1_EBX,
    ENV_CPUID_1_ECX, ENV_CPUID_1_EDX, ENV_CPUID_7_0_EAX, ENV_CPUID_7_0_EBX, ENV_CPUID_7_0_ECX, ENV_CPUID_7_0_EDX,
    ENV_REGS, ENV_REG_BASE, ENV_XCR0, FeatureLifter, FeatureReq, InstructionClass, TRAP_CPUID_LEAF7_EXCEEDS_MAX,
    TRAP_MISSING_AVX, TRAP_MISSING_AVX2, TRAP_MISSING_BMI1, TRAP_MISSING_BMI2, TRAP_MISSING_CPUID_LEAF7,
    TRAP_MISSING_FMA, TRAP_MISSING_OSXSAVE, TRAP_MISSING_POPCNT, TRAP_MISSING_SSE3, TRAP_MISSING_SSE4_1,
    TRAP_MISSING_XSAVE, TRAP_UNSUPPORTED_CPUID_LEAF, TRAP_UNSUPPORTED_FEATURE, TRAP_UNSUPPORTED_XGETBV_INDEX,
    ViolationKind, classify, classify_bytes,
};
use iced_x86::{Code, CpuidFeature, Decoder, DecoderOptions};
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
    let address = Address { context: arch_common::registers::x86::LONG, pc: BASE_PC };
    use InstructionClass::{Cpuid, Guarded, Xgetbv};
    for (bytes, expected, feature) in [
        (&[0x0f, 0xa2][..], Cpuid, CpuidFeature::CPUID),
        (&[0x0f, 0x01, 0xd0], Xgetbv, CpuidFeature::XSAVE),
        (&[0xf2, 0x0f, 0x38, 0xf0, 0xc1], Guarded(FeatureReq::Sse4_2), CpuidFeature::SSE4_2),
        (&[0xf2, 0x48, 0x0f, 0x38, 0xf1, 0xc7], Guarded(FeatureReq::Sse4_2), CpuidFeature::SSE4_2),
        (&[0x66, 0x0f, 0x3a, 0x44, 0xc1, 0], Guarded(FeatureReq::Pclmulqdq), CpuidFeature::PCLMULQDQ),
        (&[0x66, 0x0f, 0x38, 0x04, 0xc1], Guarded(FeatureReq::Ssse3), CpuidFeature::SSSE3),
        // VPMADDUBSW and VPADDD each require AVX for XMM but AVX2 for YMM.
        (&[0xc4, 0xe2, 0x71, 0x04, 0xc2], Guarded(FeatureReq::Avx), CpuidFeature::AVX),
        (&[0xc4, 0xe2, 0x75, 0x04, 0xc2], Guarded(FeatureReq::Avx2), CpuidFeature::AVX2),
        (&[0xc5, 0xf1, 0xfe, 0xc2], Guarded(FeatureReq::Avx), CpuidFeature::AVX),
        (&[0xc5, 0xf5, 0xfe, 0xc2], Guarded(FeatureReq::Avx2), CpuidFeature::AVX2),
        (&[0xc4, 0xe2, 0xf1, 0x98, 0xc2], Guarded(FeatureReq::Fma), CpuidFeature::FMA),
    ] {
        let inst = decode_one(bytes);
        assert_eq!(classify(Window { address, bytes }).unwrap(), (inst.code(), expected), "{inst}");
        assert_eq!(inst.cpuid_features(), &[feature], "{inst}");
    }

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

    // Check iced's metadata independently of the proof allowlist.
    for (bytes, feature) in [
        (&[0x62, 0xf1, 0x74, 0x48, 0x58, 0xc2][..], CpuidFeature::AVX512F),
        (&[0x0f, 0x38, 0xcc, 0xc1], CpuidFeature::SHA),
        (&[0xc4, 0xe3, 0x71, 0x44, 0xc2, 0], CpuidFeature::PCLMULQDQ),
    ] {
        let inst = decode_one(bytes);
        assert!(matches!(classify_bytes(bytes, BASE_PC).unwrap(), InstructionClass::UnsupportedFeature { .. }));
        assert!(inst.cpuid_features().contains(&feature)
            || (feature == CpuidFeature::PCLMULQDQ && inst.cpuid_features().contains(&CpuidFeature::VPCLMULQDQ)));
    }

    // MMX, extended CPUID, privileged, trapping and UMIP encodings are not baseline.
    for bytes in [
        &[0x0f, 0x38, 0x04, 0xc1][..], // pmaddubsw mm0, mm1
        &[0xf3, 0x0f, 0xbd, 0xc1], // lzcnt eax, ecx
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
fn scalar_vex_length_is_checked_before_isa_guards_and_effects() {
    let address = Address { context: arch_common::registers::x86::LONG, pc: BASE_PC };
    let lifter = FeatureLifter::lossless();
    for (canonical, alias, req) in [
        (&[0xc5, 0xfb, 0x58, 0xc0][..], &[0xc5, 0xff, 0x58, 0xc0][..], FeatureReq::Avx),
        (&[0xc4, 0xe1, 0x7b, 0x58, 0xc0], &[0xc4, 0xe1, 0x7f, 0x58, 0xc0], FeatureReq::Avx),
        // WIG, with segment/address overrides and a memory source.
        (&[0x64, 0x67, 0xc4, 0xe1, 0xfb, 0x58, 1], &[0x64, 0x67, 0xc4, 0xe1, 0xff, 0x58, 1], FeatureReq::Avx),
        (&[0x67, 0xc5, 0xfa, 0x10, 1], &[0x67, 0xc5, 0xfe, 0x10, 1], FeatureReq::Avx),
        (&[0xc4, 0xe2, 0xf1, 0x99, 0xc2], &[0xc4, 0xe2, 0xf5, 0x99, 0xc2], FeatureReq::Fma),
    ] {
        assert_eq!(decode_one(canonical).code(), decode_one(alias).code());
        assert_eq!(classify_bytes(canonical, BASE_PC).unwrap(), InstructionClass::Guarded(req));
        assert!(matches!(classify_bytes(alias, BASE_PC).unwrap(), InstructionClass::UnsupportedFeature { .. }));
        for (bytes, trap) in [(canonical, TRAP_MISSING_OSXSAVE), (alias, TRAP_UNSUPPORTED_FEATURE)] {
            let lifted = lifter.lift(Window { address, bytes }).unwrap();
            assert_eq!(eval_lifted(&lifted, BTreeMap::new()), (Err(trap), BTreeMap::new()), "{bytes:02x?}");
        }
    }
}

#[test]
fn vzero_length_selects_the_operation_and_w_is_ignored_but_rex_is_forbidden() {
    let address = Address { context: arch_common::registers::x86::LONG, pc: BASE_PC };
    for (bytes, code) in [
        (&[0xc5, 0xf8, 0x77][..], Code::VEX_Vzeroupper),
        (&[0xc5, 0xfc, 0x77], Code::VEX_Vzeroall),
        (&[0xc4, 0xe1, 0x78, 0x77], Code::VEX_Vzeroupper),
        (&[0xc4, 0xe1, 0x7c, 0x77], Code::VEX_Vzeroall),
        (&[0xc4, 0xe1, 0xf8, 0x77], Code::VEX_Vzeroupper),
        (&[0xc4, 0xe1, 0xfc, 0x77], Code::VEX_Vzeroall),
    ] {
        assert_eq!(classify(Window { address, bytes }).unwrap(), (code, InstructionClass::Guarded(FeatureReq::Avx)));
        let hidden_rex = [&[0x40, 0x67][..], bytes].concat();
        assert_eq!(decode_one(&hidden_rex).code(), code);
        assert!(matches!(classify_bytes(&hidden_rex, BASE_PC).unwrap(), InstructionClass::UnsupportedFeature { .. }));
        let lifted = FeatureLifter::lossless().lift(Window { address, bytes: &hidden_rex }).unwrap();
        assert_eq!(eval_lifted(&lifted, BTreeMap::new()).0, Err(TRAP_UNSUPPORTED_FEATURE));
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
