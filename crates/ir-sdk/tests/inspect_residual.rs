//! Residual-vs-native checks run on the same admitted bytes and guest contract.
mod fixture {
    include!("inspect_support/eval_elf.rs");
    pub fn relro_with_external_function() -> Vec<u8> {
        let mut image = eager_relro(24, 0, false);
        let dynamic = 64 + 4 * 56;
        for field in [32, 40] {
            u64_at(&mut image, dynamic + field, 0xa0);
        }
        u64_at(&mut image, 0x2098, RODATA + 0x300);
        for (i, (tag, value)) in [(6, RODATA + 0x400), (5, RODATA + 0x440), (10, 3), (11, 24)]
            .into_iter()
            .enumerate()
        {
            u64_at(&mut image, 0x20d0 + 16 * i, tag);
            u64_at(&mut image, 0x20d8 + 16 * i, value);
        }
        image[0x2110..0x2120].fill(0);
        u64_at(&mut image, 0x2300, RODATA + 0x70);
        u64_at(&mut image, 0x2308, (1 << 32) | 6); // R_X86_64_GLOB_DAT.
        u32_at(&mut image, 0x2418, 1);
        image[0x241c] = 0x12; // Global undefined STT_FUNC.
        image[0x2440..0x2443].copy_from_slice(b"\0f\0");
        image
    }
}

use Optimization::*;
use ir_core::ast::{Bits, Width};
use ir_sdk::{
    Elf64, Gba, Program,
    eval::{EvalResult, EvalStop, Guest, GuestEvalSpec, eval_image_ir, execute_eval},
    inspect::*,
};
type Test<T = ()> = Result<T, Box<dyn std::error::Error>>;
#[derive(Copy, Clone)]
enum Optimization {
    Open,
    Closed,
    Inline,
    Saturated,
    Stack,
}
fn options(mode: Optimization) -> InspectionOptions<'static> {
    let mut query = Specialization::default();
    query.closed_image = !matches!(mode, Open);
    query.inline_leaves = matches!(mode, Inline | Saturated);
    query.saturate = matches!(mode, Stack | Saturated);
    InspectionOptions {
        format: InspectionFormat::Ir,
        specialize: Some(query),
        ..Default::default()
    }
}
fn spec(image: &AdmittedImage, entry: Address, inputs: &[(&str, u64)]) -> Test<GuestEvalSpec> {
    let guest = Guest::new(image, None)?;
    let mut spec = GuestEvalSpec {
        entry,
        ..Default::default()
    };
    for &(name, val) in inputs {
        let reg = guest.register(name)?;
        spec.registers
            .insert(reg.id, Bits::from_u64(reg.width, val));
    }
    Ok(spec)
}
fn compare(image: &AdmittedImage, spec: GuestEvalSpec, ir: &str) -> Test<EvalResult> {
    let native = execute_eval(image, spec.clone(), None)?;
    let replay = eval_image_ir(image, spec, ir, Default::default())?;
    assert_eq!(native.stop, replay.stop, "{ir}");
    assert_eq!(
        native.defined_registers(),
        replay.defined_registers(),
        "{ir}"
    );
    Ok(native)
}
fn x86(
    p: &Program<Elf64>,
    entry: u64,
    mode: Optimization,
    inputs: &[(&str, u64)],
) -> Test<(EvalResult, String)> {
    let spec = spec(p.image(), p.function(entry)?.address(), inputs)?;
    let ir = inspect_image(p.image(), spec.entry, &options(mode))?;
    Ok((compare(p.image(), spec, &ir)?, ir))
}
fn fault(result: &EvalResult, pc: u64) {
    assert!(
        matches!(result.stop,EvalStop::UnmodeledEvent{pc:Some(at),..} if at.pc==pc),
        "{:?}",
        result.stop
    );
}
fn register(p: &Program<Elf64>, result: &EvalResult, name: &str, val: u64) -> Test {
    let id = Guest::new(p.image(), None)?.register(name)?.id;
    assert_eq!(result.registers[&id], Bits::from_u64(Width::B64, val));
    Ok(())
}
#[test]
fn unbound_specialization_retains_the_pre_fault_register_snapshot() -> Test {
    let mut bytes = fixture::image();
    // mov eax,42; mov eax,[rdi]; ret
    bytes[0x1370..0x1378].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0x8b, 7, 0xc3]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    let (result, _) = x86(&p, 0x401370, Open, &[("rdi", 0x900000)])?;
    assert!(matches!(result.stop, EvalStop::UnmappedRead { .. }));
    register(&p, &result, "rax", 42)
}
#[test]
fn cached_undefined_flags_trap_at_the_read_even_when_dead() -> Test {
    for (code, pc, reg) in [
        // mul ecx; setp al; mov eax,7; ret
        (
            &[0xf7, 0xe1, 0x0f, 0x9a, 0xc0, 0xb8, 7, 0, 0, 0, 0xc3][..],
            0x401372,
            "rcx",
        ),
        // imul eax,edi; mov ebx,42; sete al; ret
        (
            &[0x0f, 0xaf, 0xc7, 0xbb, 42, 0, 0, 0, 0x0f, 0x94, 0xc0, 0xc3][..],
            0x401378,
            "rdi",
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(code);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        for mode in [Open, Saturated] {
            let (result, _) = x86(&p, 0x401370, mode, &[("rax", 2), (reg, 3)])?;
            assert!(matches!(result.stop,EvalStop::Trapped{pc:Some(at),..} if at.pc==pc));
            if pc == 0x401378 {
                register(&p, &result, "rbx", 42)?;
            }
        }
    }
    Ok(())
}
#[test]
fn uncached_register_fault_observes_prior_commits_at_the_read_pc() -> Test {
    let mut bytes = fixture::image();
    // mov r10d,42; mov eax,edi; ret
    bytes[0x1370..0x1379].copy_from_slice(&[0x41, 0xba, 42, 0, 0, 0, 0x89, 0xf8, 0xc3]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    for mode in [Closed, Saturated] {
        let (result, _) = x86(&p, 0x401370, mode, &[])?;
        fault(&result, 0x401376);
        register(&p, &result, "r10", 42)?;
    }
    Ok(())
}
#[test]
fn zeroing_idioms_have_no_register_input_but_prior_reads_still_fault() -> Test {
    for prefix in [&[][..], &[0x89, 0xf8][..]] {
        // [mov eax,edi;] pxor xmm0,xmm0; xor edi,edi; mov eax,edi; ret
        let code = [
            prefix,
            &[0x66, 0x0f, 0xef, 0xc0, 0x31, 0xff, 0x89, 0xf8, 0xc3],
        ]
        .concat();
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(&code);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        let (result, _) = x86(&p, 0x401370, Saturated, &[])?;
        if prefix.is_empty() {
            assert_eq!(result.stop, EvalStop::Returned);
        } else {
            fault(&result, 0x401370);
        }
    }
    Ok(())
}
#[test]
fn precise_joins_do_not_speculate_unbound_registers() -> Test {
    for (code, reg) in [
        // test edi,edi; jz join; mov edx,7; join: mov eax,edx; ret
        (
            &[0x85, 0xff, 0x74, 5, 0xba, 7, 0, 0, 0, 0x89, 0xd0, 0xc3][..],
            1,
        ),
        // test rdi,rdi; jz early; cmp edi,1; je join; mov edx,7;
        // join: mov eax,edx; ret; early: mov eax,7; ret
        (
            &[
                0x48, 0x85, 0xff, 0x74, 13, 0x83, 0xff, 1, 0x74, 5, 0xba, 7, 0, 0, 0, 0x89, 0xd0,
                0xc3, 0xb8, 7, 0, 0, 0, 0xc3,
            ][..],
            0,
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1390..0x1390 + code.len()].copy_from_slice(code);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        for mode in [Open, Closed] {
            let (result, _) = x86(&p, 0x401390, mode, &[("rdi", reg)])?;
            assert_eq!(result.stop, EvalStop::Returned);
            register(&p, &result, "rax", 7)?;
        }
    }
    Ok(())
}
#[test]
fn leaf_cannot_fold_an_opaque_spill_into_a_register_copy() -> Test {
    for (prefix, leaf) in [
        // push rbx; mov ecx,0; mov esi,0. Reload into rcx; lea rax,[rcx+rsi].
        (
            &[0x53, 0xb9, 0, 0, 0, 0, 0xbe, 0, 0, 0, 0][..],
            [0x48, 0x8b, 0x4c, 0x24, 8, 0x48, 0x8d, 4, 0x31, 0xc3],
        ),
        // mov r10d,0; mov ecx,0; push rbx. Reload into r10; lea rax,[r10+rcx].
        (
            &[0x41, 0xba, 0, 0, 0, 0, 0xb9, 0, 0, 0, 0, 0x53][..],
            [0x4c, 0x8b, 0x54, 0x24, 8, 0x49, 0x8d, 4, 0x0a, 0xc3],
        ),
    ] {
        let mut bytes = fixture::image();
        let call = 0x1390 + prefix.len();
        bytes[0x1390..call].copy_from_slice(prefix);
        bytes[call] = 0xe8;
        bytes[call + 1..call + 5].copy_from_slice(&(0x1150 - (call + 5) as i32).to_le_bytes());
        bytes[call + 5..call + 12].copy_from_slice(&[0x5b, 0xb8, 7, 0, 0, 0, 0xc3]);
        bytes[0x1150..0x115a].copy_from_slice(&leaf);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        for mode in [Inline, Saturated] {
            fault(&x86(&p, 0x401390, mode, &[])?.0, 0x401155);
        }
    }
    Ok(())
}
#[test]
fn leaf_copy_to_scratch_register_keeps_callers_opaque_use_fault() -> Test {
    let mut bytes = fixture::image();
    // call 401180; xor r10,rbx; ret. The leaf copies RBX to R10.
    bytes[0x1370..0x1379].copy_from_slice(&[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0x49, 0x31, 0xda, 0xc3]);
    bytes[0x1180..0x1184].copy_from_slice(&[0x49, 0x89, 0xda, 0xc3]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    for mode in [Inline, Saturated] {
        fault(&x86(&p, 0x401370, mode, &[])?.0, 0x401375);
    }
    Ok(())
}
#[test]
fn leaf_identity_cleanup_cannot_elide_an_opaque_use() -> Test {
    let mut bytes = fixture::image();
    // mov ecx,0; call 401150; mov eax,7; ret
    bytes[0x1370..0x1380].copy_from_slice(&[
        0xb9, 0, 0, 0, 0, 0xe8, 0xd6, 0xfd, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3,
    ]);
    // lea rax,[rbx+rcx]; ret
    bytes[0x1150..0x1155].copy_from_slice(&[0x48, 0x8d, 0x04, 0x0b, 0xc3]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    for mode in [Inline, Saturated] {
        fault(&x86(&p, 0x401370, mode, &[])?.0, 0x401150);
    }
    Ok(())
}
#[test]
fn leaf_return_observes_opaque_results_before_caller_overwrites_them() -> Test {
    for (caller, leaf, pc) in [
        // call 401180; mov eax,7; ret. The leaf copies RBX to RAX.
        (
            &[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3][..],
            &[0x48, 0x89, 0xd8, 0xc3][..],
            0x401183,
        ),
        // The same opaque result is already in RAX at the call.
        (
            &[
                0x48, 0x89, 0xd8, 0xe8, 8, 0xfe, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3,
            ][..],
            &[0xc3][..],
            0x401180,
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1180..0x1180 + leaf.len()].copy_from_slice(leaf);
        bytes[0x1370..0x1370 + caller.len()].copy_from_slice(caller);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        fault(&x86(&p, 0x401370, Inline, &[])?.0, pc);
    }
    Ok(())
}
#[test]
fn unverified_bytes_in_a_leaf_prevent_both_summary_and_splice() -> Test {
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[16] = 2; // ET_EXEC
        bytes[0x2300..0x2308].copy_from_slice(&(0x401180u64 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // IRELATIVE inside mov rax,rdi
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0xc3]);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        let (result, ir) = x86(&p, 0x401370, Inline, &[])?;
        assert!(
            ir.contains("summarized_calls=0") && ir.contains("    call "),
            "{ir}"
        );
        assert!(
            matches!(result.stop, EvalStop::Trapped { pc: Some(at), .. } if at.pc == 0x401180),
            "{:?}",
            result.stop
        );
    }
    Ok(())
}
#[test]
fn unscoped_ir_inspection_rejects_unverified_byte_overlaps() -> Test {
    use ir_sdk::inspect::{InspectionFormat, InspectionOptions, inspect_image};
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[16] = 2; // ET_EXEC
        bytes[0x2300..0x2308].copy_from_slice(&(0x401180u64 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // IRELATIVE inside mov rax,rdi
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0xc3]);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        let entry = p.function(0x401180)?.address();
        let listing = inspect_image(
            p.image(),
            entry,
            &InspectionOptions {
                format: InspectionFormat::Ir,
                ..Default::default()
            },
        )?;
        assert!(
            listing.contains("DecodeFailed(\"instruction overlaps unverified loader bytes\")")
                && !listing.contains("fn @"),
            "unexpected unscoped IR listing for offset {offset}:\n{listing}"
        );
    }
    Ok(())
}
#[test]
fn root_input_binding_does_not_leak_into_native_callee() -> Test {
    let mut bytes = fixture::image();
    // Native leaf at 0x401280: bsf eax, ecx; ret (reads UNDEFINED_RESULT input 1 on ecx == 0).
    bytes[0x1280..0x1284].copy_from_slice(&[0x0f, 0xbc, 0xc1, 0xc3]);
    // Root at 0x401370: call 0x401280; ret
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xff, 0xff, 0xff, 0xc3]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    let (result, ir) = x86(&p, 0x401370, Inline, &[("rcx", 0)])?;
    fault(&result, 0x401280);
    let spec = spec(p.image(), p.function(0x401370)?.address(), &[("rcx", 0)])?;
    let injected = eval_image_ir(
        p.image(),
        spec,
        &ir,
        [(1, Bits::from_u64(Width::B64, 0x123))].into(),
    );
    assert!(
        injected
            .expect_err("root cannot bind opaque inputs of a called function")
            .to_string()
            .contains("unknown root input")
    );
    fault(&x86(&p, 0x401280, Closed, &[("rcx", 0)])?.0, 0x401280);
    Ok(())
}
#[test]
fn inline_and_native_frames_share_status_validity_in_both_directions() -> Test {
    for (redefine, intervening_write) in [(true, false), (false, false), (false, true)] {
        let mut bytes = fixture::image();
        // The first native leaf invalidates ZF. Either redefine it in
        // the root and read it in another leaf, or read it immediately.
        bytes[0x1280..0x1284].copy_from_slice(&[0x0f, 0xaf, 0xc7, 0xc3]); // imul eax,edi; ret
        let read = [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]; // sete al; movzx eax,al; ret
        bytes[0x1150..0x1157].copy_from_slice(&read);
        bytes[0x1370..0x1377].copy_from_slice(&[0x39, 0xff, 0xe8, 0x09, 0xff, 0xff, 0xff]); // cmp edi,edi; call 401280
        if redefine {
            bytes[0x1377..0x137f]
                .copy_from_slice(&[0x39, 0xff, 0xe8, 0xd2, 0xfd, 0xff, 0xff, 0xc3]); // cmp edi,edi; call 401150; ret
        } else if intervening_write {
            bytes[0x1377..0x137c].copy_from_slice(&[0xbb, 42, 0, 0, 0]); // mov ebx,42
            bytes[0x137c..0x1383].copy_from_slice(&read);
        } else {
            bytes[0x1377..0x137e].copy_from_slice(&read);
        }
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        let (result, _) = x86(&p, 0x401370, Saturated, &[("rax", 3), ("rdi", 2)])?;
        if redefine {
            assert_eq!(result.stop, EvalStop::Returned);
            register(&p, &result, "rax", 1)?;
        } else {
            let pc = if intervening_write {
                0x40137c
            } else {
                0x401377
            };
            assert!(matches!(result.stop,EvalStop::Trapped{pc:Some(at),..} if at.pc==pc));
        }
    }
    Ok(())
}
#[test]
fn leaf_admission_observes_dead_arithmetic_and_status_uses() -> Test {
    for (body, pc, kind) in [
        // xor ecx,ecx; lea rdx,[rbx+rcx]; mov edx,0; ret
        (
            &[0x31, 0xc9, 0x48, 0x8d, 0x14, 0x0b, 0xba, 0, 0, 0, 0, 0xc3][..],
            2,
            "UnmodeledEvent",
        ),
        // mov eax,1; shl eax,2; cmovo eax,eax; ret
        (
            &[0xb8, 1, 0, 0, 0, 0xc1, 0xe0, 2, 0x0f, 0x40, 0xc0, 0xc3][..],
            8,
            "Trapped",
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0xdb, 0xfd, 0xff, 0xff, 0xc3]);
        bytes[0x1150..0x1150 + body.len()].copy_from_slice(body);
        let p = Program::<Elf64>::from_elf_bytes(bytes)?;
        for entry in [0x401370, 0x401150] {
            for mode in [Open, Saturated] {
                let (result, body) = x86(&p, entry, mode, &[])?;
                if kind == "UnmodeledEvent" {
                    fault(&result, 0x401150 + pc);
                    if entry == 0x401370 {
                        assert!(body.contains("    call "));
                    }
                } else {
                    assert!(
                        matches!(result.stop,EvalStop::Trapped{pc:Some(at),..} if at.pc==0x401150+pc)
                    );
                }
            }
        }
    }
    Ok(())
}
#[test]
fn guarded_leaf_with_defined_status_still_inlines() -> Test {
    let mut bytes = fixture::image();
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0xdb, 0xfd, 0xff, 0xff, 0xc3]);
    // test edi,edi; jz zero; mov eax,1; ret; zero: xor eax,eax; ret
    bytes[0x1150..0x115d].copy_from_slice(&[
        0x85, 0xff, 0x74, 6, 0xb8, 1, 0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ]);
    let p = Program::<Elf64>::from_elf_bytes(bytes)?;
    for arg in [0, 1] {
        let (result, body) = x86(&p, 0x401370, Inline, &[("rdi", arg)])?;
        assert_eq!(result.stop, EvalStop::Returned);
        assert!(
            body.contains("inlined_calls=1") && !body.contains("    call "),
            "{body}"
        );
    }
    Ok(())
}
#[test]
fn thumb_rom_load_and_paired_call_replay_from_the_first_halfword() -> Test {
    let mut image = vec![0; 0x100];
    // push {r4,lr}; ldr r0,[r0]; bl +8; pop {r4,pc}; ...; adds r0,#1; bx lr
    image.extend(
        [
            0xb510u16, 0x6800, 0xf000, 0xf804, 0xbd10, 0, 0, 0, 0x3001, 0x4770, 0x5678, 0x1234,
        ]
        .into_iter()
        .flat_map(u16::to_le_bytes),
    );
    let p =
        Program::<Gba>::from_gba_bytes(image, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let at = p.thumb_function(0x08000100)?.address();
    let mut opts = options(Closed);
    opts.specialize
        .as_mut()
        .expect("specialization options")
        .add("r0=0x08000114")?;
    let body = inspect_image(p.image(), at, &opts)?;
    assert!(body.contains("pruned_reads=1"));
    assert!(
        body.contains("summarized_calls=1") && body.contains("0x8000104/ctx1"),
        "{body}"
    );
    let native = compare(
        p.image(),
        spec(p.image(), at, &[("r0", 0x08000114)])?,
        &body,
    )?;
    assert_eq!(native.stop, EvalStop::Returned);
    assert_eq!(
        native.registers[&ir_core::ast::RegId(0)],
        Bits::from_u64(Width::B32, 0x12345679)
    );
    Ok(())
}
#[test]
fn thumb_slot_forwarding_cannot_cancel_opaque_xor() -> Test {
    let mut image = vec![0; 0x100];
    // push {r4}; pop {r0}; eors r0,r4; bx lr
    image.extend(
        [0xb410u16, 0xbc01, 0x4060, 0x4770]
            .into_iter()
            .flat_map(u16::to_le_bytes),
    );
    let p =
        Program::<Gba>::from_gba_bytes(image, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let at = p.thumb_function(0x08000100)?.address();
    let body = inspect_image(p.image(), at, &options(Stack))?;
    let result = compare(p.image(), spec(p.image(), at, &[])?, &body)?;
    fault(&result, 0x08000104);
    let result = compare(p.image(), spec(p.image(), at, &[("r4", 42)])?, &body)?;
    assert_eq!(result.stop, EvalStop::Returned);
    Ok(())
}
