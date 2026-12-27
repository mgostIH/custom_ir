//! Example 10: Materialize dynamically decoded x86-64 code, inspect it, and
//! verify conditional equivalence against a reference function without mutating
//! static image authority.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 10_dynamic_materialize
//! ```

#![forbid(unsafe_code)]

use ir_core::ast::Op;
use ir_sdk::{
    Program,
    error::{Result, SdkError},
    frozen::{FrozenCode, FrozenCompareVerdict, FrozenDecision, SnapshotOriginView, materialize},
    options::{ByteLen, GuestSpan, PseudoStyle, StackLayout},
    target::{Elf64, Gba, N64, X86Reg},
};

const TEXT_BASE: u64 = 0x401000;
const RO_BASE: u64 = 0x402000;
const OUT_BASE: u64 = 0x500000;
const CIPHER_BASE: u64 = 0x550000;

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn build_loader_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let ro_file = 0x2000usize;
    let ro_size = 0x100usize;
    let shoff = ro_file + ro_size + 0x100;
    let symtab_off = shoff + 6 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let mut image = vec![0u8; shstrtab_off + 0x100];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 2, 0, 64, 0, 6, 0, 5, 0]);

    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    let p2 = 64 + 56;
    u32_at(&mut image, p2, 1);
    u32_at(&mut image, p2 + 4, 4);
    u64_at(&mut image, p2 + 8, ro_file as u64);
    u64_at(&mut image, p2 + 16, RO_BASE);
    u64_at(&mut image, p2 + 24, RO_BASE);
    u64_at(&mut image, p2 + 32, ro_size as u64);
    u64_at(&mut image, p2 + 40, ro_size as u64);
    u64_at(&mut image, p2 + 48, 0x1000);

    let mut strtab = vec![0u8];
    let mut syms = Vec::new();
    for &(addr, name, bytes) in functions {
        let off = (addr - TEXT_BASE) as usize;
        image[text_file + off..text_file + off + bytes.len()].copy_from_slice(bytes);
        let name_off = strtab.len() as u32;
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
        syms.push((name_off, addr, bytes.len() as u64));
    }
    image[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    for (idx, &(name_off, addr, size)) in syms.iter().enumerate() {
        let base = symtab_off + (idx + 1) * 24;
        u32_at(&mut image, base, name_off);
        image[base + 4] = 0x12;
        image[base + 6..base + 8].copy_from_slice(&1u16.to_le_bytes());
        u64_at(&mut image, base + 8, addr);
        u64_at(&mut image, base + 16, size);
    }

    let shstr = b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    image[shstrtab_off..shstrtab_off + shstr.len()].copy_from_slice(shstr);
    let mut sh = |idx: usize,
                  name: u32,
                  kind: u32,
                  flags: u64,
                  addr: u64,
                  off: usize,
                  size: usize,
                  link: u32,
                  info: u32,
                  entsize: u64| {
        let base = shoff + idx * 64;
        u32_at(&mut image, base, name);
        u32_at(&mut image, base + 4, kind);
        u64_at(&mut image, base + 8, flags);
        u64_at(&mut image, base + 16, addr);
        u64_at(&mut image, base + 24, off as u64);
        u64_at(&mut image, base + 32, size as u64);
        u32_at(&mut image, base + 40, link);
        u32_at(&mut image, base + 44, info);
        u64_at(&mut image, base + 48, 1);
        u64_at(&mut image, base + 56, entsize);
    };
    sh(1, 1, 1, 6, TEXT_BASE, text_file, text_size, 0, 0, 0);
    sh(2, 7, 1, 2, RO_BASE, ro_file, ro_size, 0, 0, 0);
    sh(3, 15, 2, 0, 0, symtab_off, (syms.len() + 1) * 24, 4, 1, 24);
    sh(4, 23, 3, 0, 0, strtab_off, strtab.len(), 0, 0, 0);
    sh(5, 31, 3, 0, 0, shstrtab_off, shstr.len(), 0, 0, 0);
    image
}

const UNPACK_AND_FIXUP: &[u8] = &[
    0x45, 0x31, 0xc9, // xor r9d, r9d
    0x49, 0x39, 0xd1, // loop: cmp r9, rdx
    0x73, 0x15, // jae done
    0x42, 0x0f, 0xb6, 0x04, 0x0e, // movzx eax, byte ptr [rsi + r9]
    0x31, 0xc8, // xor eax, ecx
    0x42, 0x88, 0x04, 0x0f, // mov byte ptr [rdi + r9], al
    0xd0, 0xc1, // rol cl, 1
    0x80, 0xc1, 0x1d, // add cl, 0x1d
    0x49, 0xff, 0xc1, // inc r9
    0xeb, 0xe6, // jmp loop
    0x44, 0x89, 0x47, 0x09, // done: mov dword ptr [rdi + 9], r8d
    0xc3, // ret
];

const PAYLOAD_TEMPLATE: &[u8] = &[
    0x89, 0xf8, 0x8d, 0x04, 0x40, 0x83, 0xf0, 0x5a, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3,
];

const REF_COMPUTE: &[u8] = &[
    0x89, 0xf8, 0x8d, 0x04, 0x40, 0x83, 0xf0, 0x5a, 0x05, 0x07, 0x00, 0x00, 0x00, 0xc3,
];

fn encrypt_stream(plain: &[u8], seed: u8) -> Vec<u8> {
    let mut key = seed;
    plain
        .iter()
        .map(|&b| {
            let c = b ^ key;
            key = key.rotate_left(1).wrapping_add(0x1d);
            c
        })
        .collect()
}

fn main() -> Result<()> {
    let elf = build_loader_elf(&[
        (TEXT_BASE, "unpack_and_fixup", UNPACK_AND_FIXUP),
        (TEXT_BASE + 0x100, "ref_compute", REF_COMPUTE),
    ]);
    let prog = Program::<Elf64>::from_elf_bytes(elf)?;
    let cipher = encrypt_stream(PAYLOAD_TEMPLATE, 0xa7);

    // 1. Run unpacker in the bounded sandbox and extract the fully initialized span.
    let frozen = materialize(&prog, prog.function_by_name("unpack_and_fixup")?)?
        .output_span(GuestSpan::new(
            OUT_BASE,
            ByteLen::new(PAYLOAD_TEMPLATE.len()),
        ))
        .memory(CIPHER_BASE, cipher)
        .reg_u64(X86Reg::RDI, OUT_BASE)?
        .reg_u64(X86Reg::RSI, CIPHER_BASE)?
        .reg_u64(X86Reg::RDX, PAYLOAD_TEMPLATE.len() as u64)?
        .reg_u64(X86Reg::RCX, 0xa7)?
        .reg_u64(X86Reg::R8, 7)?
        .run()?;
    assert!(frozen.origin().is_sandbox_evaluated());
    assert_eq!(frozen.bytes(), REF_COMPUTE);

    // 2. Disassemble, lift, render pseudo-C, check reachability, and compare.
    let f = frozen.entry_function()?;
    let disasm = f.disasm()?;
    let lifted = f.lift()?;
    let pseudo = lifted.pseudo_listing(PseudoStyle::BestEffort)?;
    assert_eq!(disasm.instructions.len(), 5);
    assert!(!pseudo.text.trim().is_empty());

    let reach = f.check().ordinary_ram().reach("bb0").run_one()?;
    assert!(matches!(reach.decision(), FrozenDecision::Witnessed(_)));
    let bound = f
        .check()
        .ordinary_ram()
        .assert("return", "reg0 < 0x100000000")
        .run_one()?;
    assert!(matches!(bound.decision(), FrozenDecision::Conditional(_)));

    let cmp = f
        .compare_against_program(prog.function_by_name("ref_compute")?)
        .private_stack(X86Reg::RSP, StackLayout::new(256, 16, 8))
        .register(X86Reg::RAX)
        .run()?;
    let FrozenCompareVerdict::Conditional(eq) = cmp else {
        return Err(SdkError::analysis(format!(
            "expected conditional equivalence, got {cmp:?}"
        )));
    };
    assert_eq!(eq.left_premise().digest(), frozen.key());

    // 3. Demonstrate GBA Thumb and N64 RDRAM snapshot isolation.
    let thumb = FrozenCode::<Gba>::from_thumb_bytes(0x0300_0000, [0x05u8, 0x30, 0x70, 0x47])?;
    let mips_bytes: Vec<u8> = [0x2482_0009u32, 0x03e0_0008, 0x2442_0001]
        .into_iter()
        .flat_map(u32::to_be_bytes)
        .collect();
    let mips = FrozenCode::<N64>::from_fr0_bytes(0xffff_ffff_8010_0000, mips_bytes)?;
    assert!(matches!(
        thumb.origin().view(),
        SnapshotOriginView::DetachedBytes { .. }
    ));
    assert!(
        mips.fr0_function(0xffff_ffff_8010_0000)?
            .disasm()?
            .instructions
            .iter()
            .any(|i| i.delay_slot)
    );

    // 4. Negative control: data loads targeting frozen code bytes remain dynamic.
    let self_load = FrozenCode::<Elf64>::from_bytes(
        OUT_BASE,
        [
            0x8b, 0x05, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x44, 0x33, 0x22, 0x11,
        ],
    )?;
    let self_lift = self_load.entry_function()?.lift()?;
    let self_insts: Vec<_> = self_lift
        .function()
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .collect();
    let target_addr = OUT_BASE + 7;
    assert!(self_insts.iter().any(|inst| {
        matches!(
            inst.op,
            Op::ReadMem(access) if access.width == ir_core::ast::Width::B32
        ) && inst.args.iter().any(|arg| match arg {
            ir_core::ast::Operand::Imm(bits) => bits.low_u64() == target_addr,
            ir_core::ast::Operand::Value(id) => self_insts.iter().any(|def| {
                matches!(&def.op, Op::Const(bits) if bits.low_u64() == target_addr)
                    && def.results.iter().any(|r| r.id == *id)
            }),
        })
    }));
    assert!(!self_insts.iter().any(|inst| {
        matches!(&inst.op, Op::Const(bits) if bits.low_u64() == 0x1122_3344)
            || inst.args.iter().any(|arg| {
                matches!(arg, ir_core::ast::Operand::Imm(bits) if bits.low_u64() == 0x1122_3344)
            })
    }));

    println!(
        "10_dynamic_materialize OK: key={} insts={} pseudo_len={} premise_base={:#x}",
        frozen.key(),
        disasm.instructions.len(),
        pseudo.text.len(),
        eq.left_premise().base(),
    );
    Ok(())
}
