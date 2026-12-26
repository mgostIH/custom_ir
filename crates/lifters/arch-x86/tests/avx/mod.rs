//! 32-byte AVX/AVX2/FMA3 native differential oracle runner.
//!
//! Kept separate from the legacy `movdqu` SSE runner so every YMM test case
//! captures all 16 full 256-bit registers (`xmm0..15` + `ymm0h..15h`) with
//! independently randomized non-zero upper-half sentinels and a 128-byte,
//! 32-byte-aligned memory sandbox.

use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    path::Path,
    process::Command,
};

use arch_common::{
    Lifter, Window,
    registers::x86::{AF, CF, DF, FS_BASE, GS_BASE, LONG, MXCSR, OF, PF, RIP, SF, ZF},
};
use arch_x86::{UNDEFINED_FLAGS, UNDEFINED_RESULT, X86, assume_canonical_memory_and_control_targets};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const GPRS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
const YMMS: [&str; 16] = [
    "ymm0", "ymm1", "ymm2", "ymm3", "ymm4", "ymm5", "ymm6", "ymm7", "ymm8", "ymm9", "ymm10",
    "ymm11", "ymm12", "ymm13", "ymm14", "ymm15",
];
const C: u64 = 1 << 0;
const P: u64 = 1 << 2;
const A: u64 = 1 << 4;
const Z: u64 = 1 << 6;
const S: u64 = 1 << 7;
const D: u64 = 1 << 10;
const O: u64 = 1 << 11;
const STATUS: u64 = C | P | A | Z | S | O;
const FLAGS: [(RegId, u64); 7] = [(CF, C), (PF, P), (AF, A), (ZF, Z), (SF, S), (DF, D), (OF, O)];

const XMM_WIDTH: Width = Width::new(128).expect("valid XMM width");
const PC: u64 = 0x1000;
const SANDBOX: u64 = 0x2000_0000;
const NATIVE_GS_BASE: u64 = SANDBOX + 16;
const YMM: usize = 16 * 8;
const RFLAGS: usize = YMM + 16 * 32;
const CSR: usize = RFLAGS + 8;
const MEM: usize = CSR + 8;
const MEM_BYTES: usize = 128;
const STATE: usize = MEM + MEM_BYTES;
const STUB: usize = 32;
const SEED: u64 = 0x73c0_a7f2_51e9_3b4d;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("eight bytes"))
}

fn put(bytes: &mut [u8], at: usize, n: u64) {
    bytes[at..at + 8].copy_from_slice(&n.to_le_bytes());
}

fn fp_values(format: FpFormat) -> &'static [u64] {
    match format {
        FpFormat::F32 => &[
            0x0000_0000, // +0.0
            0x8000_0000, // -0.0
            0x3f80_0000, // +1.0
            0xbf80_0000, // -1.0
            0x4000_0000, // +2.0
            0x4040_0000, // +3.0
            0x3fc0_0000, // +1.5
            0x3380_0000, // 2^-24 (rounding tie / precision)
            0x0000_0001, // smallest +subnormal
            0x8000_0001, // smallest -subnormal
            0x007f_ffff, // largest +subnormal
            0x0080_0000, // smallest +normal
            0x7f7f_ffff, // max finite
            0x7f80_0000, // +inf
            0xff80_0000, // -inf
            0x7fc0_0001, // +qNaN
            0xffc0_0002, // -qNaN
            0x7f80_0001, // +sNaN
            0xff80_0002, // -sNaN
        ],
        FpFormat::F64 => &[
            0x0000_0000_0000_0000, // +0.0
            0x8000_0000_0000_0000, // -0.0
            0x3ff0_0000_0000_0000, // +1.0
            0xbff0_0000_0000_0000, // -1.0
            0x4000_0000_0000_0000, // +2.0
            0x4008_0000_0000_0000, // +3.0
            0x3ff8_0000_0000_0000, // +1.5
            0x3ca0_0000_0000_0000, // 2^-53
            0x0000_0000_0000_0001, // smallest +subnormal
            0x8000_0000_0000_0001, // smallest -subnormal
            0x000f_ffff_ffff_ffff, // largest +subnormal
            0x0010_0000_0000_0000, // smallest +normal
            0x7fef_ffff_ffff_ffff, // max finite
            0x7ff0_0000_0000_0000, // +inf
            0xfff0_0000_0000_0000, // -inf
            0x7ff8_0000_0000_0001, // +qNaN
            0xfff8_0000_0000_0002, // -qNaN
            0x7ff0_0000_0000_0001, // +sNaN
            0xfff0_0000_0000_0002, // -sNaN
        ],
    }
}

fn fp_put(bytes: &mut [u8], at: usize, format: FpFormat, bits: u64) {
    match format {
        FpFormat::F32 => bytes[at..at + 4].copy_from_slice(&(bits as u32).to_le_bytes()),
        FpFormat::F64 => bytes[at..at + 8].copy_from_slice(&bits.to_le_bytes()),
    }
}

#[derive(Clone, Copy)]
pub(super) enum AvxInput {
    Random,
    PackedFp { format: FpFormat, width_bits: u16, unary: bool, mem_op: Option<u32> },
    Fma { format: FpFormat, width_bits: u16, mem_op2: bool },
    PackedInt { width_bits: u16 },
    Pmaddubsw,
    Shuffle,
}

pub(super) struct AvxOp {
    pub(super) family: &'static str,
    pub(super) asm: String,
    pub(super) input: AvxInput,
    pub(super) samples: usize,
    pub(super) mem_offset: usize,
}

fn avx_op(family: &'static str, mnemonic: &str, operands: &str, input: AvxInput, samples: usize) -> AvxOp {
    AvxOp {
        family,
        asm: if operands.is_empty() { mnemonic.into() } else { format!("{mnemonic} {operands}") },
        input,
        samples,
        mem_offset: 0,
    }
}

fn randomize_state(rng: &mut Rng, bytes: &mut [u8; STATE], mem_offset: usize) {
    for id in 0..16 {
        put(bytes, id * 8, rng.next());
    }
    put(bytes, 15 * 8, SANDBOX + mem_offset as u64);
    for id in 0..16 {
        let off = YMM + id * 32;
        put(bytes, off, rng.next());
        put(bytes, off + 8, rng.next());
        // Independently randomize non-zero ymmNh sentinels so missing ZeroUpper
        // or clobbered Preserve is caught immediately.
        let h0 = rng.next() | 1;
        let h1 = rng.next() | 0x0100_0000_0000_0000;
        put(bytes, off + 16, h0);
        put(bytes, off + 24, h1);
    }
    let flags = (rng.next() & (STATUS | D)) | 0x0202;
    put(bytes, RFLAGS, flags);
    let rc = (rng.next() & 3) << 13;
    let sticky = rng.next() & 0x3f;
    put(bytes, CSR, 0x1f80 | rc | sticky);
    for off in (0..MEM_BYTES).step_by(8) {
        put(bytes, MEM + off, rng.next());
    }
}

fn sample(op: &AvxOp, n: usize, rng: &mut Rng, bytes: &mut [u8; STATE]) {
    randomize_state(rng, bytes, op.mem_offset);
    match op.input {
        AvxInput::Random => {}
        AvxInput::PackedInt { width_bits } => {
            if n == 0 {
                // Distinct byte patterns across all 4 qwords of ymm0..ymm3.
                for r in 0..4 {
                    for q in 0..4 {
                        put(bytes, YMM + r * 32 + q * 8, 0x0102_0304_0506_0708u64.wrapping_mul((r * 4 + q + 1) as u64));
                    }
                }
            } else if n == 1 && width_bits == 256 {
                // Edge indices for vperm*/vpsllv*/vpshufb.
                for q in 0..4 {
                    put(bytes, YMM + 2 * 32 + q * 8, 0x800f_0701_0003_0507u64.wrapping_add(q as u64));
                }
            }
        }
        AvxInput::Pmaddubsw => {
            if n == 0 || n == 1 {
                const A: [u8; 16] = [255, 255, 255, 255, 255, 191, 255, 1, 254, 255, 255, 129, 255, 255, 255, 255];
                const B: [u8; 16] = [127, 127, 0x80, 0x80, 127, 2, 0x80, 0x80, 127, 2, 0x80, 0xff, 127, 0x80, 0xff, 0xff];
                let (lo_a, lo_b, hi_a, hi_b) = if n == 0 { (A, B, B, A) } else { (B, A, A, B) };
                bytes[YMM + 32..YMM + 48].copy_from_slice(&lo_a);
                bytes[YMM + 48..YMM + 64].copy_from_slice(&hi_a);
                let rhs = if op.mem_offset != 0 { MEM + op.mem_offset } else { YMM + 64 };
                bytes[rhs..rhs + 16].copy_from_slice(&lo_b);
                bytes[rhs + 16..rhs + 32].copy_from_slice(&hi_b);
            }
        }
        AvxInput::Shuffle => {
            if n.is_multiple_of(4) {
                // Mix in-lane and negative (bit-7) bytes for vpshufb/vpblendvb.
                for q in 0..4 {
                    put(bytes, YMM + 2 * 32 + q * 8, 0x810f_0007_8002_0e05u64.wrapping_add(q as u64 * 0x0101_0101_0101_0101));
                    put(bytes, YMM + 3 * 32 + q * 8, 0x8000_0000_0000_8000u64.rotate_left((q * 11) as u32));
                }
            }
        }
        AvxInput::PackedFp { format, width_bits, unary, mem_op } => {
            let vals = fp_values(format);
            let lane_bytes = usize::from(format.width().bits() / 8);
            let lanes = usize::from(width_bits / format.width().bits());
            let row = n / 4;
            if n == op.samples - 1 && !unary && mem_op != Some(2) {
                // Explicit distinct-NaN pair (+qNaN, -sNaN) in lane 0 (checked before row < vals.len()).
                let (qn, sn) = (vals[vals.len() - 4], vals[vals.len() - 1]);
                let lhs_off = if mem_op == Some(99) { YMM } else { YMM + 32 };
                let rhs_off = if mem_op == Some(99) { YMM + 32 } else { YMM + 2 * 32 };
                fp_put(bytes, lhs_off, format, qn);
                fp_put(bytes, rhs_off, format, sn);
                put(bytes, CSR, 0x1f80);
            } else if row < vals.len() {
                for l in 0..lanes {
                    let a = vals[(row + l * 3) % vals.len()];
                    let b = vals[(row * 5 + l * 7 + 1) % vals.len()];
                    if mem_op == Some(99) {
                        // Legacy 2-operand SSE `addps xmm0, xmm1` reads xmm0 and xmm1.
                        fp_put(bytes, YMM + l * lane_bytes, format, a);
                        fp_put(bytes, YMM + 32 + l * lane_bytes, format, b);
                    } else {
                        if !unary {
                            fp_put(bytes, YMM + 32 + l * lane_bytes, format, a);
                        }
                        let rhs_off = if mem_op.is_some() { MEM + op.mem_offset } else { YMM + 2 * 32 };
                        fp_put(bytes, rhs_off + l * lane_bytes, format, b);
                    }
                }
                put(bytes, CSR, 0x1f80 | (((n & 3) as u64) << 13));
            }
        }
        AvxInput::Fma { format, width_bits, mem_op2 } => {
            let vals = fp_values(format);
            let lane_bytes = usize::from(format.width().bits() / 8);
            let lanes = usize::from(width_bits / format.width().bits());
            let row = n / 4;
            if n == op.samples - 1 {
                // Directed Intel SDM FMA case: (+0) * (+inf) + qNaN must leave IE (bit 0) clear!
                let (zero_b, inf_b, qnan_b) = match format {
                    FpFormat::F32 => (0u64, 0x7f80_0000, 0x7fc0_0001),
                    FpFormat::F64 => (0u64, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0001),
                };
                // Works for vfmadd213* (dst=a, src1=m, src2=c) and also stresses other orders.
                let op2_off = if mem_op2 { MEM + op.mem_offset } else { YMM + 2 * 32 };
                fp_put(bytes, YMM, format, zero_b);
                fp_put(bytes, YMM + 32, format, inf_b);
                fp_put(bytes, op2_off, format, qnan_b);
                put(bytes, CSR, 0x1f80);
            } else if n == op.samples - 2 {
                // Reverse factor order: (+inf) * (+0) + qNaN must also leave IE clear.
                let (zero_b, inf_b, qnan_b) = match format {
                    FpFormat::F32 => (0u64, 0x7f80_0000, 0x7fc0_0001),
                    FpFormat::F64 => (0u64, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0001),
                };
                let op2_off = if mem_op2 { MEM + op.mem_offset } else { YMM + 2 * 32 };
                fp_put(bytes, YMM, format, inf_b);
                fp_put(bytes, YMM + 32, format, zero_b);
                fp_put(bytes, op2_off, format, qnan_b);
                put(bytes, CSR, 0x1f80);
            } else if row < vals.len() {
                for l in 0..lanes {
                    let a = vals[(row + l * 2) % vals.len()];
                    let b = vals[(row * 3 + l * 5 + 1) % vals.len()];
                    let c = vals[(row * 7 + l * 3 + 2) % vals.len()];
                    fp_put(bytes, YMM + l * lane_bytes, format, a);
                    fp_put(bytes, YMM + 32 + l * lane_bytes, format, b);
                    let op2_off = if mem_op2 { MEM + op.mem_offset } else { YMM + 2 * 32 };
                    fp_put(bytes, op2_off + l * lane_bytes, format, c);
                }
                put(bytes, CSR, 0x1f80 | (((n & 3) as u64) << 13));
            }
        }
    }
}

fn assembly(ops: &[AvxOp], count: usize) -> String {
    let mut asm = format!(
        r#"
.intel_syntax noprefix
.global _start
.text
_start:
    # Verify XCR0[2:1] == 0b11 (OS XSAVE enabled for XMM and YMM) before running YMM ops.
    xor ecx, ecx
    xgetbv
    and eax, 6
    cmp eax, 6
    je .Lxcr0_ok
    mov edi, 97
    mov eax, 60
    syscall
.Lxcr0_ok:
    mov [rip+.Lstack], rsp
    lea rax, [rip+.Linputs]
    mov [rip+.Lin], rax
    lea rax, [rip+.Loutputs]
    mov [rip+.Lout], rax
.Lnext:
    mov rdi, [rip+.Lin]
    mov rax, [rdi]
    shl rax, {shift}
    lea rdx, [rip+.Lstubs]
    add rdx, rax
    mov [rip+.Ltarget], rdx
    add rdi, 8
    lea rax, [rdi+{STATE}]
    mov [rip+.Lin], rax
"#,
        shift = STUB.trailing_zeros()
    );
    for off in (0..MEM_BYTES).step_by(32) {
        writeln!(asm, "    vmovdqu ymm0, [rdi+{}]\n    vmovdqu [rip+.Lsandbox+{off}], ymm0", MEM + off)
            .expect("write");
    }
    writeln!(asm, "    ldmxcsr [rdi+{CSR}]\n    push qword ptr [rdi+{RFLAGS}]\n    popfq").expect("write");
    for (n, reg) in YMMS.iter().enumerate() {
        writeln!(asm, "    vmovdqu {reg}, [rdi+{}]", YMM + 32 * n).expect("write");
    }
    for (n, reg) in GPRS.iter().enumerate() {
        if *reg != "rdi" {
            writeln!(asm, "    mov {reg}, [rdi+{}]", 8 * n).expect("write");
        }
    }
    asm.push_str(
        "    mov rdi, [rdi+56]\n    jmp [rip+.Ltarget]\n.Lcapture:\n    xchg rdi, [rip+.Lout]\n",
    );
    for (n, reg) in GPRS.iter().enumerate() {
        if *reg != "rdi" {
            writeln!(asm, "    mov [rdi+{}], {reg}", 8 * n).expect("write");
        }
    }
    for (n, reg) in YMMS.iter().enumerate() {
        writeln!(asm, "    vmovdqu [rdi+{}], {reg}", YMM + 32 * n).expect("write");
    }
    write!(
        asm,
        r#"
    mov rax, [rip+.Lout]
    mov [rdi+56], rax
    mov rsp, [rip+.Lstack]
    pushfq
    pop qword ptr [rdi+{RFLAGS}]
    stmxcsr [rdi+{CSR}]
"#
    )
    .expect("write");
    for off in (0..MEM_BYTES).step_by(32) {
        writeln!(asm, "    vmovdqu ymm0, [rip+.Lsandbox+{off}]\n    vmovdqu [rdi+{}], ymm0", MEM + off)
            .expect("write");
    }
    write!(
        asm,
        r#"
    add rdi, {STATE}
    mov [rip+.Lout], rdi
    lea rax, [rip+.Loutputs_end]
    cmp rdi, rax
    jne .Lnext

    vzeroupper
    lea rsi, [rip+.Loutputs]
    mov edx, {output_size}
    mov edi, 1
.Lwrite:
    mov eax, 1
    syscall
    cmp rax, 0
    jle .Lfail
    add rsi, rax
    sub edx, eax
    jnz .Lwrite
    xor edi, edi
    mov eax, 60
    syscall
.Lfail:
    mov edi, 1
    mov eax, 60
    syscall
.data
.balign 8
.Lstack: .quad 0
.Lin: .quad 0
.Lout: .quad 0
.Ltarget: .quad 0
.Linputs: .incbin "input.bin"
.bss
.balign 32
.Loutputs: .skip {output_size}
.Loutputs_end:
.section .sandbox,"aw",@nobits
.balign 128
.Lsandbox: .skip {MEM_BYTES}
.section .testcases,"ax"
.balign {STUB}
.Lstubs:
"#,
        output_size = STATE * count
    )
    .expect("write");
    for (id, op) in ops.iter().enumerate() {
        writeln!(
            asm,
            ".Lcase{id}:\n    {}\n.Lend{id}:\n    jmp .Lcapture\n    .org .Lcase{id}+{STUB}, 0x90",
            op.asm
        )
        .expect("write");
    }
    asm.push_str(".set .Lone, 1\n.section .testlens,\"\"\n");
    for id in 0..ops.len() {
        writeln!(asm, "    .byte .Lend{id} - .Lcase{id}").expect("write");
    }
    asm
}

type AvxRunOutput = (Vec<u8>, Vec<u8>, Vec<u8>);

fn compile_and_run_avx(dir: &Path, ops: &[AvxOp], inputs: &[u8]) -> Result<AvxRunOutput, String> {
    let write = |name, bytes: &[u8]| fs::write(dir.join(name), bytes).map_err(|e| format!("{name}: {e}"));
    let read = |name| fs::read(dir.join(name)).map_err(|e| format!("{name}: {e}"));
    let count = inputs.len() / (8 + STATE);
    write("input.bin", inputs)?;
    write("avx_run.s", assembly(ops, count).as_bytes())?;
    let run = |cmd, args: &[&str]| -> Result<Vec<u8>, String> {
        let out = Command::new(cmd).current_dir(dir).args(args).output().map_err(|e| format!("{cmd}: {e}"))?;
        if out.status.success() {
            Ok(out.stdout)
        } else {
            Err(format!("{cmd} {}: {}", out.status, String::from_utf8_lossy(&out.stderr)))
        }
    };
    run("as", &["--64", "-o", "avx_run.o", "avx_run.s"])?;
    run("ld", &["-o", "avx_run", &format!("--section-start=.sandbox={SANDBOX:#x}"), "avx_run.o"])?;
    run(
        "objcopy",
        &[
            "--dump-section",
            ".testcases=avx_code.bin",
            "--dump-section",
            ".testlens=avx_lengths.bin",
            "avx_run",
            "avx_copy",
        ],
    )?;
    let outputs = run("./avx_run", &[])?;
    assert_eq!(outputs.len(), STATE * count, "AVX snapshot output length");
    Ok((read("avx_code.bin")?, read("avx_lengths.bin")?, outputs))
}

struct AvxModel {
    ram: Ram,
    witness: Bits,
}

impl AvxModel {
    fn new(bytes: &[u8], witness: u64) -> Self {
        let mut ram = Ram { base: SANDBOX, bytes: bytes[MEM..].to_vec(), ..Ram::default() };
        for id in 0..16 {
            ram.regs.insert(RegId(id), Bits::from_u64(Width::B64, word(bytes, id as usize * 8)));
        }
        for id in 0..16 {
            let off = YMM + 32 * id as usize;
            ram.regs.insert(RegId(32 + id), Bits::from_le_bytes(XMM_WIDTH, &bytes[off..off + 16]));
            ram.regs.insert(RegId(48 + id), Bits::from_le_bytes(XMM_WIDTH, &bytes[off + 16..off + 32]));
        }
        let rflags = word(bytes, RFLAGS);
        for (reg, bit) in FLAGS {
            ram.regs.insert(reg, Bits::from_u64(Width::B1, u64::from(rflags & bit != 0)));
        }
        ram.regs.insert(RIP, Bits::from_u64(Width::B64, PC));
        ram.regs.insert(MXCSR, Bits::from_u64(Width::B32, word(bytes, CSR)));
        ram.regs.insert(FS_BASE, Bits::from_u64(Width::B64, SANDBOX));
        ram.regs.insert(GS_BASE, Bits::from_u64(Width::B64, NATIVE_GS_BASE));
        Self { ram, witness: Bits::from_u64(Width::B16, witness) }
    }

    fn difference(&self, native: &[u8], next: u64) -> String {
        let mut diff = String::new();
        let mut check = |name: &str, got: &Bits, expected: Bits| {
            if *got != expected {
                write!(diff, " {name} lifter={got:?} native={expected:?};").expect("write");
            }
        };
        for (n, reg) in GPRS.iter().enumerate() {
            check(reg, &self.ram.regs[&RegId(n as u16)], Bits::from_u64(Width::B64, word(native, n * 8)));
        }
        for n in 0..16u16 {
            let off = YMM + 32 * usize::from(n);
            let lo = Bits::from_le_bytes(XMM_WIDTH, &native[off..off + 16]);
            let hi = Bits::from_le_bytes(XMM_WIDTH, &native[off + 16..off + 32]);
            check(&format!("xmm{n}"), &self.ram.regs[&RegId(32 + n)], lo);
            check(&format!("ymm{n}h"), &self.ram.regs[&RegId(48 + n)], hi);
        }
        check("rip", &self.ram.regs[&RIP], Bits::from_u64(Width::B64, next));
        check("mxcsr", &self.ram.regs[&MXCSR], Bits::from_u64(Width::B32, word(native, CSR)));
        let expected = word(native, RFLAGS) & (STATUS | D);
        let got: u64 = FLAGS.iter().map(|(reg, bit)| self.ram.regs[reg].low_u64() * bit).sum();
        if got != expected {
            write!(diff, " RFLAGS lifter={got:#05x} native={expected:#05x};").expect("write");
        }
        if self.ram.bytes != native[MEM..] {
            write!(diff, " memory lifter={:02x?} native={:02x?};", self.ram.bytes, &native[MEM..]).expect("write");
        }
        diff
    }
}

impl MachineEnv for AvxModel {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadInput(UNDEFINED_FLAGS, Width::B16) = e {
            return Ok(Some(self.witness.clone()));
        }
        if let Event::ReadInput(UNDEFINED_RESULT, width) = e {
            return Ok(Some(Bits::from_u64(width, self.witness.low_u64())));
        }
        if matches!(e, Event::Trap(_)) {
            return Ok(None);
        }
        self.ram.event(e)
    }
}

fn avx_operations() -> (Vec<AvxOp>, Vec<&'static str>) {
    let mut ops = Vec::new();
    let mut unavailable = Vec::new();
    // Phase 73.2: verify legacy SSE preserves independently randomized non-zero ymm0h..15h sentinels.
    ops.push(avx_op("legacy_preserve", "paddd", "xmm0, xmm1", AvxInput::Random, 16));
    ops.push(avx_op("legacy_preserve", "addps", "xmm0, xmm1", AvxInput::PackedFp { format: FpFormat::F32, width_bits: 128, unary: false, mem_op: Some(99) }, 24));
    ops.push(avx_op("legacy_preserve", "movaps", "xmm3, xmmword ptr [r15]", AvxInput::Random, 8));
    ops.push(avx_op("legacy_preserve", "psadbw", "xmm4, xmm5", AvxInput::Random, 8));
    ops.push(avx_op("legacy_preserve", "blendvps", "xmm6, xmm7", AvxInput::Shuffle, 12));
    ops.push(avx_op("legacy_preserve", "pshufb", "xmm8, xmm9", AvxInput::Shuffle, 12));

    let has_avx = std::is_x86_feature_detected!("avx");
    let has_avx2 = std::is_x86_feature_detected!("avx2");
    let has_fma = std::is_x86_feature_detected!("fma");

    if has_avx {
        // State transitions
        ops.push(avx_op("avx", "vzeroupper", "", AvxInput::Random, 8));
        ops.push(avx_op("avx", "vzeroall", "", AvxInput::Random, 8));

        // Moves, unaligned & aligned loads/stores, broadcasts, partial merges
        for (m, operands) in [
            ("vmovups", "xmm0, xmm1"),
            ("vmovups", "xmm0, xmmword ptr [r15+1]"),
            ("vmovups", "xmmword ptr [r15+1], xmm2"),
            ("vmovups", "ymm0, ymm1"),
            ("vmovups", "ymm0, ymmword ptr [r15+1]"),
            ("vmovups", "ymmword ptr [r15+1], ymm2"),
            ("vmovupd", "ymm3, ymmword ptr [r15+3]"),
            ("vmovdqu", "xmm4, xmmword ptr [r15+5]"),
            ("vmovdqu", "ymm4, ymmword ptr [r15+5]"),
            ("vmovdqu", "ymmword ptr [r15+5], ymm5"),
            ("vmovaps", "ymm0, ymmword ptr [r15]"),
            ("vmovaps", "ymmword ptr [r15], ymm1"),
            ("vmovapd", "ymm2, ymmword ptr [r15]"),
            ("vmovdqa", "ymm3, ymmword ptr [r15]"),
            ("vmovntdq", "ymmword ptr [r15], ymm4"),
            ("vmovntps", "ymmword ptr [r15], ymm5"),
            ("vmovntpd", "ymmword ptr [r15], ymm6"),
            ("vlddqu", "ymm7, ymmword ptr [r15+7]"),
            ("vmovd", "xmm0, eax"),
            ("vmovd", "eax, xmm1"),
            ("vmovq", "xmm2, rbx"),
            ("vmovq", "rbx, xmm3"),
            ("vmovq", "xmm4, xmm5"),
            ("vmovss", "xmm0, xmm1, xmm2"),
            ("vmovss", "xmm0, dword ptr [r15+1]"),
            ("vmovsd", "xmm0, xmm1, xmm2"),
            ("vmovsd", "xmm0, qword ptr [r15+1]"),
            ("vmovhlps", "xmm0, xmm1, xmm2"),
            ("vmovlhps", "xmm0, xmm1, xmm2"),
            ("vmovhps", "xmm0, xmm1, qword ptr [r15+1]"),
            ("vmovlps", "xmm0, xmm1, qword ptr [r15+1]"),
            ("vmovhps", "qword ptr [r15+1], xmm2"),
            ("vmovlpd", "qword ptr [r15+1], xmm3"),
            ("vmovddup", "xmm0, xmm1"),
            ("vmovddup", "ymm0, ymm1"),
            ("vmovshdup", "ymm0, ymmword ptr [r15+1]"),
            ("vmovsldup", "ymm0, ymmword ptr [r15+1]"),
            ("vbroadcastss", "xmm0, dword ptr [r15+1]"),
            ("vbroadcastss", "ymm0, dword ptr [r15+1]"),
            ("vbroadcastsd", "ymm0, qword ptr [r15+1]"),
            ("vbroadcastf128", "ymm0, xmmword ptr [r15+1]"),
            ("vextractf128", "xmm0, ymm1, 0"),
            ("vextractf128", "xmm0, ymm1, 1"),
            ("vextractf128", "xmmword ptr [r15+1], ymm1, 1"),
            ("vinsertf128", "ymm0, ymm1, xmm2, 0"),
            ("vinsertf128", "ymm0, ymm1, xmm2, 1"),
            ("vinsertf128", "ymm0, ymm1, xmmword ptr [r15+1], 1"),
            ("vperm2f128", "ymm0, ymm1, ymm2, 0x20"),
            ("vperm2f128", "ymm0, ymm1, ymm2, 0x83"),
            ("vperm2f128", "ymm0, ymm1, ymm2, 0x38"),
            ("vpermilps", "ymm0, ymm1, 0x1b"),
            ("vpermilpd", "ymm0, ymm1, 0x05"),
            ("vpermilps", "ymm0, ymm1, ymm2"),
            ("vpermilpd", "ymm0, ymm1, ymm2"),
            ("vshufps", "ymm0, ymm1, ymm2, 0xb4"),
            ("vshufpd", "ymm0, ymm1, ymm2, 0x0a"),
            ("vunpcklps", "ymm0, ymm1, ymm2"),
            ("vunpckhps", "ymm0, ymm1, ymm2"),
            ("vunpcklpd", "ymm0, ymm1, ymm2"),
            ("vunpckhpd", "ymm0, ymm1, ymm2"),
            ("vblendps", "ymm0, ymm1, ymm2, 0xa5"),
            ("vblendpd", "ymm0, ymm1, ymm2, 0x06"),
            ("vblendvps", "ymm0, ymm1, ymm2, ymm3"),
            ("vblendvpd", "ymm0, ymm1, ymm2, ymm3"),
            ("vblendvps", "xmm0, xmm1, xmm2, xmm3"),
            ("vxorps", "xmm0, xmm1, xmm2"),
            ("vxorps", "ymm0, ymm1, ymm2"),
            ("vandnps", "ymm0, ymm1, ymmword ptr [r15+1]"),
            ("vorpd", "ymm0, ymm1, ymm2"),
            ("vmovmskps", "eax, xmm1"),
            ("vmovmskps", "rax, ymm1"),
            ("vmovmskpd", "eax, ymm1"),
            ("vtestps", "xmm0, xmm1"),
            ("vtestps", "ymm0, ymm1"),
            ("vtestpd", "ymm0, ymm1"),
            ("vptest", "xmm0, xmm1"),
            ("vptest", "ymm0, ymmword ptr [r15+1]"),
        ] {
            ops.push(avx_op("avx", m, operands, AvxInput::Shuffle, 10));
        }

        // Packed FP 128 & 256 (including unaligned memory operand!)
        for (m, fmt, wbits, unary, mem_op) in [
            ("vaddps", FpFormat::F32, 128, false, None),
            ("vaddps", FpFormat::F32, 256, false, Some(2)),
            ("vsubps", FpFormat::F32, 256, false, None),
            ("vmulps", FpFormat::F32, 256, false, None),
            ("vdivps", FpFormat::F32, 256, false, None),
            ("vsqrtps", FpFormat::F32, 256, true, None),
            ("vminps", FpFormat::F32, 256, false, None),
            ("vmaxps", FpFormat::F32, 256, false, None),
            ("vaddpd", FpFormat::F64, 256, false, None),
            ("vmulpd", FpFormat::F64, 128, false, None),
            ("vdivpd", FpFormat::F64, 256, false, None),
            ("vsqrtpd", FpFormat::F64, 256, true, None),
            ("vminpd", FpFormat::F64, 256, false, None),
            ("vmaxpd", FpFormat::F64, 256, false, None),
            ("vhaddps", FpFormat::F32, 256, false, None),
            ("vhsubps", FpFormat::F32, 256, false, None),
            ("vhaddpd", FpFormat::F64, 256, false, None),
            ("vhsubpd", FpFormat::F64, 256, false, None),
            ("vcvtdq2ps", FpFormat::F32, 256, true, None),
            ("vcvtps2dq", FpFormat::F32, 256, true, None),
            ("vcvttps2dq", FpFormat::F32, 256, true, None),
            ("vcvtps2pd", FpFormat::F32, 128, true, None),
            ("vcvtpd2ps", FpFormat::F64, 256, true, None),
            ("vcvtpd2dq", FpFormat::F64, 256, true, None),
            ("vcvttpd2dq", FpFormat::F64, 256, true, None),
            ("vroundps", FpFormat::F32, 256, true, None),
            ("vroundpd", FpFormat::F64, 256, true, None),
        ] {
            let mut ao = if m.starts_with("vround") {
                avx_op("avx", m, "ymm0, ymm2, 0x09", AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            } else if m == "vcvtps2pd" {
                avx_op("avx", m, "ymm0, xmm2", AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            } else if matches!(m, "vcvtpd2ps" | "vcvtpd2dq" | "vcvttpd2dq") {
                avx_op("avx", m, "xmm0, ymm2", AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            } else if unary {
                avx_op("avx", m, &format!("{}0, {}2", if wbits == 256 { "ymm" } else { "xmm" }, if wbits == 256 { "ymm" } else { "xmm" }), AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            } else if mem_op.is_some() {
                avx_op("avx", m, "ymm0, ymm1, ymmword ptr [r15]", AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            } else {
                let r = if wbits == 256 { "ymm" } else { "xmm" };
                avx_op("avx", m, &format!("{r}0, {r}1, {r}2"), AvxInput::PackedFp { format: fmt, width_bits: wbits, unary, mem_op }, 28)
            };
            if mem_op.is_some() {
                ao.mem_offset = 1;
            }
            ops.push(ao);
        }

        // Scalar VEX FP (3-op merge from op1 + ZeroUpper on ymm0h!)
        for (m, operands, fmt) in [
            ("vaddss", "xmm0, xmm1, xmm2", FpFormat::F32),
            ("vsubsd", "xmm0, xmm1, xmm2", FpFormat::F64),
            ("vdivsd", "xmm0, xmm1, xmm2", FpFormat::F64),
            ("vsqrtsd", "xmm0, xmm1, xmm2", FpFormat::F64),
            ("vmaxsd", "xmm0, xmm1, xmm2", FpFormat::F64),
            ("vminss", "xmm0, xmm1, xmm1", FpFormat::F32),
            ("vcomisd", "xmm1, xmm2", FpFormat::F64),
            ("vucomiss", "xmm1, xmm2", FpFormat::F32),
            ("vcvtss2sd", "xmm0, xmm1, xmm2", FpFormat::F32),
            ("vcvtsd2ss", "xmm0, xmm1, xmm2", FpFormat::F64),
            ("vcvtsi2sd", "xmm0, xmm1, eax", FpFormat::F64),
            ("vcvttss2si", "rax, xmm2", FpFormat::F32),
            ("vroundsd", "xmm0, xmm1, xmm2, 0x04", FpFormat::F64),
        ] {
            ops.push(avx_op("avx", m, operands, AvxInput::PackedFp { format: fmt, width_bits: 128, unary: false, mem_op: None }, 28));
        }

        // ALL 32 AVX VCMPPS predicates (0..=31) including signaling/quiet & FALSE/TRUE on NaN!
        for pred in 0..32u8 {
            ops.push(avx_op(
                "avx",
                "vcmpps",
                &format!("xmm0, xmm1, xmm2, {pred}"),
                AvxInput::PackedFp { format: FpFormat::F32, width_bits: 128, unary: false, mem_op: None },
                24,
            ));
        }
        ops.push(avx_op(
            "avx",
            "vcmppd",
            "ymm0, ymm1, ymm2, 0x1d",
            AvxInput::PackedFp { format: FpFormat::F64, width_bits: 256, unary: false, mem_op: None },
            24,
        ));
        // VEX.128 VPMADDUBSW requires only AVX (VEX.256 requires AVX2).
        for (operands, mem_offset) in [
            ("xmm0, xmm1, xmm2", 0),
            ("xmm0, xmm1, xmmword ptr [r15]", 1),
        ] {
            let mut ao = avx_op("avx", "vpmaddubsw", operands, AvxInput::Pmaddubsw, 12);
            ao.mem_offset = mem_offset;
            ops.push(ao);
        }
    } else {
        unavailable.push("avx");
    }

    if has_avx2 {
        for (m, operands) in [
            ("vpbroadcastb", "ymm0, byte ptr [r15+1]"),
            ("vpbroadcastb", "ymm0, xmm1"),
            ("vpbroadcastw", "ymm0, word ptr [r15+1]"),
            ("vpbroadcastd", "ymm0, dword ptr [r15+1]"),
            ("vpbroadcastd", "ymm0, xmm1"),
            ("vpbroadcastq", "ymm0, qword ptr [r15+1]"),
            ("vbroadcasti128", "ymm0, xmmword ptr [r15+1]"),
            ("vbroadcastss", "ymm0, xmm1"),
            ("vbroadcastsd", "ymm0, xmm1"),
            ("vextracti128", "xmm0, ymm1, 1"),
            ("vinserti128", "ymm0, ymm1, xmm2, 1"),
            ("vperm2i128", "ymm0, ymm1, ymm2, 0x31"),
            ("vpermq", "ymm0, ymm1, 0x4e"),
            ("vpermpd", "ymm0, ymm1, 0x1b"),
            ("vpermd", "ymm0, ymm1, ymm2"),
            ("vpermps", "ymm0, ymm1, ymm2"),
            ("vpaddb", "ymm0, ymm1, ymm2"),
            ("vpaddw", "ymm0, ymm1, ymm2"),
            ("vpaddd", "ymm0, ymm1, ymm2"),
            ("vpaddq", "ymm0, ymm1, ymm2"),
            ("vpsubd", "ymm0, ymm1, ymm2"),
            ("vpaddsb", "ymm0, ymm1, ymm2"),
            ("vpaddsw", "ymm0, ymm1, ymm2"),
            ("vpsubsb", "ymm0, ymm1, ymm2"),
            ("vpsubsw", "ymm0, ymm1, ymm2"),
            ("vpaddusb", "ymm0, ymm1, ymm2"),
            ("vpsubusw", "ymm0, ymm1, ymm2"),
            ("vpmullw", "ymm0, ymm1, ymm2"),
            ("vpmulld", "ymm0, ymm1, ymm2"),
            ("vpmulhw", "ymm0, ymm1, ymm2"),
            ("vpmulhuw", "ymm0, ymm1, ymm2"),
            ("vpmuludq", "ymm0, ymm1, ymm2"),
            ("vpmuldq", "ymm0, ymm1, ymm2"),
            ("vpmaddwd", "ymm0, ymm1, ymm2"),
            ("vpmulhrsw", "ymm0, ymm1, ymm2"),
            ("vpsadbw", "ymm0, ymm1, ymm2"),
            ("vpabsb", "ymm0, ymm1"),
            ("vpsignd", "ymm0, ymm1, ymm2"),
            ("vpavgb", "ymm0, ymm1, ymm2"),
            ("vpavgw", "ymm0, ymm1, ymm2"),
            ("vpminsd", "ymm0, ymm1, ymm2"),
            ("vpmaxud", "ymm0, ymm1, ymm2"),
            ("vpcmpeqb", "ymm0, ymm1, ymm2"),
            ("vpcmpgtd", "ymm0, ymm1, ymm2"),
            ("vpcmpgtq", "ymm0, ymm1, ymm2"),
            ("vpmovmskb", "eax, ymm1"),
            ("vpmovmskb", "rax, xmm1"),
            ("vpshufb", "ymm0, ymm1, ymm2"),
            ("vpshufd", "ymm0, ymm1, 0x1b"),
            ("vpshufhw", "ymm0, ymm1, 0x39"),
            ("vpshuflw", "ymm0, ymm1, 0x4e"),
            ("vpalignr", "ymm0, ymm1, ymm2, 5"),
            ("vphaddd", "ymm0, ymm1, ymm2"),
            ("vphsubw", "ymm0, ymm1, ymm2"),
            ("vpackuswb", "ymm0, ymm1, ymm2"),
            ("vpackssdw", "ymm0, ymm1, ymm2"),
            ("vpackusdw", "ymm0, ymm1, ymm2"),
            ("vpunpcklbw", "ymm0, ymm1, ymm2"),
            ("vpunpckhdq", "ymm0, ymm1, ymm2"),
            ("vpblendw", "ymm0, ymm1, ymm2, 0x55"),
            ("vpblendd", "ymm0, ymm1, ymm2, 0xa5"),
            ("vpblendvb", "ymm0, ymm1, ymm2, ymm3"),
            ("vpblendvb", "xmm0, xmm1, xmm2, xmm3"),
            ("vpslld", "ymm0, ymm1, 5"),
            ("vpsrld", "ymm0, ymm1, xmm2"),
            ("vpsrad", "ymm0, ymm1, 33"),
            ("vpslldq", "ymm0, ymm1, 5"),
            ("vpsllvd", "ymm0, ymm1, ymm2"),
            ("vpsllvq", "ymm0, ymm1, ymm2"),
            ("vpsrlvd", "ymm0, ymm1, ymm2"),
            ("vpsrlvq", "ymm0, ymm1, ymm2"),
            ("vpsravd", "ymm0, ymm1, ymm2"),
            ("vpmovzxbw", "ymm0, xmm1"),
            ("vpmovzxbd", "ymm0, qword ptr [r15+1]"),
            ("vpmovsxwd", "ymm0, xmm1"),
            ("vpmovsxdq", "ymm0, xmm1"),
            ("vpinsrb", "xmm0, xmm1, eax, 5"),
            ("vpinsrd", "xmm0, xmm1, eax, 2"),
            ("vpinsrq", "xmm0, xmm1, rbx, 1"),
            ("vpextrd", "eax, xmm1, 2"),
            ("vpextrq", "rbx, xmm1, 1"),
        ] {
            ops.push(avx_op("avx2", m, operands, AvxInput::PackedInt { width_bits: 256 }, 12));
        }
        // Explicitly test VEX.128 register dst zeros ymm0h immediately after non-zero sentinel!
        ops.push(avx_op("avx2", "vpaddd", "xmm0, xmm1, xmm2", AvxInput::PackedInt { width_bits: 128 }, 8));
        for (operands, mem_offset) in [
            ("ymm0, ymm1, ymm2", 0),
            ("ymm0, ymm1, ymm1", 0),
            ("ymm0, ymm1, ymm0", 0),
            ("ymm0, ymm1, ymmword ptr [r15]", 1),
        ] {
            let mut ao = avx_op("avx2", "vpmaddubsw", operands, AvxInput::Pmaddubsw, 12);
            ao.mem_offset = mem_offset;
            ops.push(ao);
        }
    } else {
        unavailable.push("avx2");
    }

    if has_fma {
        for (m, operands, fmt, wbits, mem_op2) in [
            ("vfmadd132ss", "xmm0, xmm1, xmm2", FpFormat::F32, 128, false),
            ("vfmadd213ss", "xmm0, xmm1, xmm2", FpFormat::F32, 128, false),
            ("vfmadd231ss", "xmm0, xmm1, dword ptr [r15]", FpFormat::F32, 128, true),
            ("vfmadd132sd", "xmm0, xmm1, xmm2", FpFormat::F64, 128, false),
            ("vfmadd213sd", "xmm0, xmm1, xmm2", FpFormat::F64, 128, false),
            ("vfmsub231ss", "xmm0, xmm1, xmm2", FpFormat::F32, 128, false),
            ("vfnmadd213sd", "xmm0, xmm1, xmm2", FpFormat::F64, 128, false),
            ("vfnmsub132ps", "xmm0, xmm1, xmm2", FpFormat::F32, 128, false),
            ("vfmadd132ps", "ymm0, ymm1, ymm2", FpFormat::F32, 256, false),
            ("vfmadd213ps", "ymm0, ymm1, ymm2", FpFormat::F32, 256, false),
            ("vfmadd231ps", "ymm0, ymm1, ymm2", FpFormat::F32, 256, false),
            ("vfmadd132pd", "ymm0, ymm1, ymm2", FpFormat::F64, 256, false),
            ("vfmsub213pd", "ymm0, ymm1, ymm2", FpFormat::F64, 256, false),
            ("vfnmadd231ps", "ymm0, ymm1, ymm2", FpFormat::F32, 256, false),
            ("vfnmsub213pd", "ymm0, ymm1, ymm2", FpFormat::F64, 256, false),
            ("vfmaddsub132ps", "ymm0, ymm1, ymm2", FpFormat::F32, 256, false),
            ("vfmsubadd231pd", "ymm0, ymm1, ymm2", FpFormat::F64, 256, false),
            // Aliasing cases: dst == src1 / src2 / src3!
            ("vfmadd231ps", "ymm0, ymm0, ymm1", FpFormat::F32, 256, false),
            ("vfmadd213ps", "ymm0, ymm1, ymm0", FpFormat::F32, 256, false),
            ("vfmadd132sd", "xmm0, xmm0, xmm0", FpFormat::F64, 128, false),
        ] {
            let mut ao = avx_op("fma", m, operands, AvxInput::Fma { format: fmt, width_bits: wbits, mem_op2 }, 84);
            if mem_op2 {
                ao.mem_offset = 1;
            }
            ops.push(ao);
        }
    } else {
        unavailable.push("fma");
    }

    (ops, unavailable)
}

pub(super) fn run_avx_differential(dir: &Path) -> Result<(), String> {
    if !std::is_x86_feature_detected!("avx") {
        if std::env::var_os("CUSTOM_IR_ALLOW_NO_AVX").is_some() {
            eprintln!("skipping 32-byte AVX oracle (CUSTOM_IR_ALLOW_NO_AVX set): host CPU/OS lacks AVX");
            return Ok(());
        }
        return Err("32-byte AVX oracle requires CPU/OS AVX support (set CUSTOM_IR_ALLOW_NO_AVX=1 to skip)".into());
    }
    let (ops, unavailable) = avx_operations();
    // Verify 32-byte aligned VEX loads/stores fault #GP on 16-byte-aligned-only addresses (r15+16),
    // while unaligned VEX ALU ops succeed cleanly in the batch above.
    let mut align_faults = vec![
        ("vmovaps", "ymm0, ymmword ptr [r15+16]"),
        ("vmovapd", "ymmword ptr [r15+16], ymm1"),
        ("vmovdqa", "ymm2, ymmword ptr [r15+16]"),
        ("vmovntdq", "ymmword ptr [r15+16], ymm3"),
        ("vmovntps", "ymmword ptr [r15+16], ymm4"),
        ("vmovntpd", "ymmword ptr [r15+16], ymm5"),
    ];
    if std::is_x86_feature_detected!("avx2") {
        align_faults.push(("vmovntdqa", "ymm6, ymmword ptr [r15+16]"));
    }
    for (m, operands) in align_faults {
        let mut input = [0u8; 8 + STATE];
        put(&mut input, 8 + 15 * 8, SANDBOX);
        let op = avx_op("avx_align", m, operands, AvxInput::Random, 1);
        let write = |name, bytes: &[u8]| fs::write(dir.join(name), bytes).map_err(|e| format!("{name}: {e}"));
        let read = |name| fs::read(dir.join(name)).map_err(|e| format!("{name}: {e}"));
        write("input.bin", &input)?;
        write("avx_fault.s", assembly(&[op], 1).as_bytes())?;
        for (cmd, args) in [
            ("as", &["--64", "-o", "avx_fault.o", "avx_fault.s"][..]),
            ("ld", &["-o", "avx_fault", &format!("--section-start=.sandbox={SANDBOX:#x}"), "avx_fault.o"]),
            ("objcopy", &["--dump-section", ".testcases=avx_fcode.bin", "--dump-section", ".testlens=avx_flen.bin", "avx_fault", "avx_fcopy"]),
        ] {
            let out = Command::new(cmd).current_dir(dir).args(args).output().map_err(|e| format!("{cmd}: {e}"))?;
            if !out.status.success() {
                return Err(format!("{cmd} failed: {}", String::from_utf8_lossy(&out.stderr)));
            }
        }
        let fstatus = Command::new("./avx_fault").current_dir(dir).output().map_err(|e| format!("./avx_fault: {e}"))?;
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(fstatus.status.signal(), Some(11), "expected SIGSEGV for unaligned 32B {m}");
        let fcode = read("avx_fcode.bin")?;
        let flen = read("avx_flen.bin")?[0];
        let lifted = X86.lift(Window { address: Address { context: LONG, pc: PC }, bytes: &fcode[..usize::from(flen)] })?;
        let mut model = AvxModel::new(&input[8..], 0);
        let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut model, 512)?;
        assert_eq!(exit, Exit::Trap(arch_x86::GP), "expected #GP for unaligned 32B {m}");
    }
    let mut inputs = Vec::new();
    let mut rng = Rng(SEED);
    for (id, op) in ops.iter().enumerate() {
        for n in 0..op.samples {
            inputs.extend_from_slice(&(id as u64).to_le_bytes());
            let mut bytes = [0u8; STATE];
            sample(op, n, &mut rng, &mut bytes);
            inputs.extend_from_slice(&bytes);
        }
    }
    let (code, lengths, outputs) = compile_and_run_avx(dir, &ops, &inputs)?;
    let analysis = assume_canonical_memory_and_control_targets().and_default_mxcsr();
    let functions: Vec<Function> = lengths
        .iter()
        .enumerate()
        .map(|(id, &len)| {
            let bytes = &code[id * STUB..id * STUB + usize::from(len)];
            let window = Window { address: Address { context: LONG, pc: PC }, bytes };
            let lossless = X86.lift(window)?;
            assert_eq!(lossless.len, bytes.len(), "{}", ops[id].asm);
            let _ = analysis;
            Ok(lossless.function)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let executables: Vec<_> = functions
        .iter()
        .map(Executable::new)
        .collect::<Result<Vec<_>, String>>()?;
    let (input_cases, in_tail) = inputs.as_chunks::<{ STATE + 8 }>();
    let (output_cases, out_tail) = outputs.as_chunks::<STATE>();
    assert!(in_tail.is_empty() && out_tail.is_empty() && input_cases.len() == output_cases.len());

    let mut family_stats: BTreeMap<&'static str, (usize, usize)> = BTreeMap::new();
    let mut mismatches: BTreeMap<String, (usize, String)> = BTreeMap::new();
    let mut matched = 0usize;
    for (n, (input, output)) in input_cases.iter().zip(output_cases).enumerate() {
        let id = word(input, 0) as usize;
        let op = &ops[id];
        let mut model = AvxModel::new(&input[8..], (n as u64).wrapping_mul(0x9e37));
        let exit = executables[id].start(&[])?.run(&mut model, 2048)?;
        let next = PC + u64::from(lengths[id]);
        let expected_next = Exit::IndirectJump(Address { context: LONG, pc: next });
        let diff = if exit == expected_next {
            model.difference(output, next)
        } else {
            format!(" unexpected exit={exit:?}")
        };
        let entry = family_stats.entry(op.family).or_default();
        if diff.is_empty() {
            matched += 1;
            entry.0 += 1;
        } else {
            entry.1 += 1;
            let (count, example) = mismatches.entry(op.asm.clone()).or_insert((0, String::new()));
            *count += 1;
            if example.is_empty() {
                *example = format!("case {n} {}: {diff}", op.asm);
            }
        }
    }
    eprintln!(
        "32-byte AVX oracle seed={SEED:#x}, stubs={}, native cases={}, matched={matched}, family_stats={family_stats:?}, unavailable={unavailable:?}",
        ops.len(),
        output_cases.len()
    );
    assert!(mismatches.is_empty(), "AVX oracle mismatches: {mismatches:#?}");
    assert!(family_stats.get("legacy_preserve").is_some_and(|&(p, f)| p > 0 && f == 0));
    for (feat, fam) in [("avx", "avx"), ("avx2", "avx2"), ("fma", "fma")] {
        if !unavailable.contains(&feat) {
            assert!(
                family_stats.get(fam).is_some_and(|&(p, f)| p > 0 && f == 0),
                "expected nonzero matched runs for available family {fam}: {family_stats:?}"
            );
        }
    }
    Ok(())
}
