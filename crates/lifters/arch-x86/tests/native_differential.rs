#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use arch_common::{Lifter, Window};
use arch_x86::{AF, CF, LONG, MXCSR, OF, PF, RIP, SF, UNDEFINED_FLAGS, X86, ZF};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

const GPRS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13",
    "r14", "r15",
];
const XMMS: [&str; 16] = [
    "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
    "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
];
const REGS: [(u8, &str, &str, &str, &str); 4] = [
    (8, "al", "bl", "r9b", "byte"),
    (16, "ax", "bx", "r9w", "word"),
    (32, "eax", "ebx", "r9d", "dword"),
    (64, "rax", "rbx", "r9", "qword"),
];
const CC: [&str; 16] = [
    "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
];
const C: u64 = 1 << 0;
const P: u64 = 1 << 2;
const A: u64 = 1 << 4;
const Z: u64 = 1 << 6;
const S: u64 = 1 << 7;
const O: u64 = 1 << 11;
const STATUS: u64 = C | P | A | Z | S | O;
const FLAGS: [(RegId, u64); 6] = [(CF, C), (PF, P), (AF, A), (ZF, Z), (SF, S), (OF, O)];
const XMM_WIDTH: Width = Width::new(128).expect("valid XMM width");
const PC: u64 = 0x1000;
const SANDBOX: u64 = 0x2000_0000;
const XMM: usize = 16 * 8;
const RFLAGS: usize = XMM + 16 * 16;
const CSR: usize = RFLAGS + 8;
const MEM: usize = CSR + 8;
const STATE: usize = MEM + 16;
const STUB: usize = 32;
const SEED: u64 = 0xa6c8_d331_921e_6f05;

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

#[derive(Clone, Copy)]
enum Input {
    Random,
    Cl(u8),
    Divide {
        width: u8,
        signed: bool,
        memory: bool,
    },
    BitTest(u8),
    Fp {
        format: FpFormat,
        unary: bool,
        same: bool,
    },
    FpToInt(FpFormat),
}

struct Op {
    asm: String,
    undefined: u64,
    memory: bool,
    unsupported: bool,
    input: Input,
}

fn op(mnemonic: &str, operands: &str, undefined: u64) -> Op {
    Op {
        asm: format!("{mnemonic} {operands}"),
        undefined,
        memory: operands.contains('['),
        unsupported: false,
        input: Input::Random,
    }
}

fn operations() -> (Vec<Op>, Vec<&'static str>) {
    let mut ops = Vec::new();
    let mut unavailable = Vec::new();
    for (width, a, b, ext, size) in REGS {
        let mem = format!("{size} ptr [r15]");
        for m in [
            "add", "adc", "sub", "sbb", "and", "or", "xor", "cmp", "test",
        ] {
            // Logical operations and TEST define CF/OF/SF/ZF/PF but leave AF undefined.
            let undefined = if matches!(m, "and" | "or" | "xor" | "test") {
                A
            } else {
                0
            };
            for operands in [
                format!("{a}, {b}"),
                format!("{mem}, {ext}"),
                format!("{ext}, {ext}"),
            ] {
                ops.push(op(m, &operands, undefined));
            }
            if m != "test" {
                ops.push(op(m, &format!("{ext}, {mem}"), undefined));
            }
            if width == 8 {
                ops.push(op(m, "ah, bh", undefined));
                ops.push(op(m, "spl, dil", undefined));
            }
            for imm in [
                "0",
                "1",
                "127",
                "-128",
                "128",
                "-129",
                "0x76543210",
                "-0x80000000",
            ] {
                // Width restrictions of the native encodings (imm32 sign-extends at 64 bits).
                if (width == 8 && matches!(imm, "-129" | "0x76543210" | "-0x80000000"))
                    || (width == 16 && matches!(imm, "0x76543210" | "-0x80000000"))
                {
                    continue;
                }
                for dst in [a, ext, &mem] {
                    ops.push(op(m, &format!("{dst}, {imm}"), undefined));
                }
            }
        }
        for m in ["inc", "dec", "neg", "not"] {
            for dst in [a, ext, &mem] {
                ops.push(op(m, dst, 0));
            }
            if width == 8 {
                ops.push(op(m, "ah", 0));
                ops.push(op(m, "spl", 0));
            }
        }
        for m in ["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"] {
            let mut counts = vec![
                0,
                1,
                2,
                width - 1,
                width,
                width + 1,
                width + 2,
                31,
                32,
                33,
                63,
                64,
                65,
                255,
            ];
            counts.sort_unstable();
            counts.dedup();
            for count in counts {
                let masked = count & if width == 64 { 63 } else { 31 };
                // SDM: zero count preserves flags; OF is defined only for one-bit
                // shifts/rotates. AF is undefined on nonzero shifts. For SHL/SHR
                // only, CF is undefined once count reaches the operand width.
                let mut undefined = if masked > 1 { O } else { 0 };
                if masked != 0 && matches!(m, "shl" | "shr" | "sar") {
                    undefined |= A;
                    if masked >= width && m != "sar" {
                        undefined |= C;
                    }
                }
                let immediate = count.to_string();
                // GAS normally selects the implied-one opcode for a literal 1.
                // A forward-defined immediate also produces the imm8 encoding.
                let one = (count == 1).then_some("OFFSET FLAT:.Lone");
                for (src, input) in [(&*immediate, Input::Random), ("cl", Input::Cl(count))]
                    .into_iter()
                    .chain(one.map(|src| (src, Input::Random)))
                {
                    let high_byte = (width == 8).then_some("ah");
                    for dst in [a, &*mem].into_iter().chain(high_byte) {
                        ops.push(Op {
                            unsupported: matches!(m, "rcl" | "rcr"),
                            input,
                            ..op(m, &format!("{dst}, {src}"), undefined)
                        });
                    }
                }
            }
        }
        for m in ["mul", "imul", "div", "idiv"] {
            for src in [b, &mem] {
                ops.push(Op {
                    unsupported: true,
                    input: if matches!(m, "div" | "idiv") {
                        Input::Divide {
                            width,
                            signed: m == "idiv",
                            memory: src == mem,
                        }
                    } else {
                        Input::Random
                    },
                    // MUL/IMUL define only CF and OF; DIV/IDIV define no status flags.
                    ..op(
                        m,
                        src,
                        if matches!(m, "mul" | "imul") {
                            P | A | Z | S
                        } else {
                            STATUS
                        },
                    )
                });
            }
        }
        if width != 8 {
            for src in [b, &mem] {
                for operands in [
                    format!("{a}, {src}"),
                    format!("{a}, {src}, -7"),
                    format!("{a}, {src}, 0x1234"),
                ] {
                    ops.push(Op {
                        unsupported: true,
                        ..op("imul", &operands, P | A | Z | S)
                    });
                }
                for cc in CC {
                    ops.push(op(&format!("cmov{cc}"), &format!("{a}, {src}"), 0));
                }
                for m in ["bsf", "bsr", "lzcnt", "tzcnt", "popcnt"] {
                    let available = match m {
                        "lzcnt" => std::is_x86_feature_detected!("lzcnt"),
                        "tzcnt" => std::is_x86_feature_detected!("bmi1"),
                        "popcnt" => std::is_x86_feature_detected!("popcnt"),
                        _ => true,
                    };
                    if available {
                        // BSF/BSR define only ZF; LZCNT/TZCNT define only CF and ZF.
                        let undefined = if m == "popcnt" {
                            0
                        } else if matches!(m, "bsf" | "bsr") {
                            C | P | A | S | O
                        } else {
                            P | A | S | O
                        };
                        ops.push(Op {
                            unsupported: true,
                            ..op(m, &format!("{a}, {src}"), undefined)
                        });
                    } else if !unavailable.contains(&m) {
                        unavailable.push(m);
                    }
                }
            }
            for dst in [a, &mem] {
                for (src, input) in [("7", Input::Random), (b, Input::BitTest(width))] {
                    // BT defines CF and preserves ZF; the other status flags are undefined.
                    ops.push(Op {
                        unsupported: true,
                        input,
                        ..op("bt", &format!("{dst}, {src}"), P | A | S | O)
                    });
                }
            }
            if width != 16 {
                ops.push(Op {
                    unsupported: true,
                    ..op("bswap", a, 0)
                });
            }
            for (m, src, src_size) in [
                ("movzx", "bl", "byte"),
                ("movsx", "bl", "byte"),
                ("movzx", "bx", "word"),
                ("movsx", "bx", "word"),
                ("movsxd", "ebx", "dword"),
            ] {
                if width == 16 && src != "bl" {
                    continue;
                }
                for source in [src, &format!("{src_size} ptr [r15]")] {
                    ops.push(op(m, &format!("{a}, {source}"), 0));
                }
                if src == "bl" && width < 64 {
                    ops.push(op(m, &format!("{a}, bh"), 0));
                }
            }
            if width == 16 {
                // MOVSXD without REX.W also has a same-width operand-size form.
                ops.push(op("data16 movsxd", "eax, ebx", 0));
                ops.push(op("data16 movsxd", "eax, dword ptr [r15]", 0));
            }
        }
    }
    for cc in CC {
        for dst in ["al", "ah", "r9b", "byte ptr [r15]"] {
            ops.push(op(&format!("set{cc}"), dst, 0));
        }
    }
    for (format, suffix) in [(FpFormat::F32, "ss"), (FpFormat::F64, "sd")] {
        for m in [
            "add", "sub", "mul", "div", "sqrt", "min", "max", "comi", "ucomi",
        ] {
            for (dst, src, same) in [
                ("xmm0", "xmm1", false),
                ("xmm15", "xmm15", true),
                (
                    "xmm0",
                    &format!(
                        "{} ptr [r15]",
                        if format == FpFormat::F32 {
                            "dword"
                        } else {
                            "qword"
                        }
                    ),
                    false,
                ),
            ] {
                ops.push(Op {
                    unsupported: m == "min"
                        || m == "max"
                        || m.ends_with("comi")
                        || src.contains('['),
                    input: Input::Fp {
                        format,
                        unary: m == "sqrt",
                        same,
                    },
                    ..op(&format!("{m}{suffix}"), &format!("{dst}, {src}"), 0)
                });
            }
        }
        for gpr in ["eax", "rax", "dword ptr [r15]", "qword ptr [r15]"] {
            ops.push(Op {
                unsupported: true,
                ..op(&format!("cvtsi2{suffix}"), &format!("xmm0, {gpr}"), 0)
            });
        }
        for gpr in ["eax", "rax"] {
            for src in [
                "xmm1",
                &format!(
                    "{} ptr [r15]",
                    if format == FpFormat::F32 {
                        "dword"
                    } else {
                        "qword"
                    }
                ),
            ] {
                ops.push(Op {
                    unsupported: true,
                    input: Input::FpToInt(format),
                    ..op(&format!("cvtt{suffix}2si"), &format!("{gpr}, {src}"), 0)
                });
            }
        }
        let target = if format == FpFormat::F32 { "sd" } else { "ss" };
        for src in [
            "xmm1",
            &format!(
                "{} ptr [r15]",
                if format == FpFormat::F32 {
                    "dword"
                } else {
                    "qword"
                }
            ),
        ] {
            ops.push(Op {
                unsupported: true,
                input: Input::FpToInt(format),
                ..op(&format!("cvt{suffix}2{target}"), &format!("xmm0, {src}"), 0)
            });
        }
    }
    (ops, unavailable)
}

const fn fp_values(format: FpFormat) -> [u64; 34] {
    let exp = format.exp_mask();
    let sign = format.sign_mask();
    let frac = format.frac_mask();
    let min = frac + 1;
    let one = (format.bias() as u64) << format.frac();
    let mut values = [0; 34];
    // Zero, smallest/largest subnormal, smallest normal, values adjacent to
    // rounding boundaries, conversion limits, largest finite, infinity, qNaN/sNaN.
    let magnitudes = [
        0,
        1,
        frac,
        min,
        min + 1,
        one - 2,
        one - 1,
        one,
        one + 1,
        one + min,
        one + 31 * min - 1,
        one + 31 * min,
        one + 63 * min,
        exp - 1,
        exp,
        exp | format.quiet_mask() | 0x123,
        exp | 0x456,
    ];
    let mut i = 0;
    while i < magnitudes.len() {
        values[2 * i] = magnitudes[i];
        values[2 * i + 1] = magnitudes[i] | sign;
        i += 1;
    }
    values
}

fn fp_put(bytes: &mut [u8], offset: usize, format: FpFormat, n: u64) {
    let width = usize::from(format.width().bits() / 8);
    bytes[offset..offset + width].copy_from_slice(&n.to_le_bytes()[..width]);
}

fn sample(op: &Op, n: usize, rng: &mut Rng, bytes: &mut [u8]) {
    for offset in (0..STATE).step_by(8) {
        put(bytes, offset, rng.next());
    }
    put(bytes, RFLAGS, (word(bytes, RFLAGS) & STATUS) | 2);
    put(
        bytes,
        CSR,
        0x1f80 | (word(bytes, CSR) & 0x3f) | ((n as u64 & 3) << 13),
    );
    if op.memory {
        put(bytes, 15 * 8, SANDBOX);
    }
    match op.input {
        Input::Random => {
            // Seed status and arithmetic boundary values in addition to full-width random GPRs.
            if n < 8 {
                const EDGE: [u64; 8] = [
                    0,
                    1,
                    0x8080_8080_8080_8080,
                    0x7f7f_7f7f_7f7f_7f7f,
                    u64::MAX,
                    0x8000_0000_8000_8000,
                    0x7fff_ffff_7fff_7fff,
                    0x0f0f_0f0f_0f0f_0f0f,
                ];
                put(bytes, 0, EDGE[n]);
                put(bytes, 3 * 8, EDGE[7 - n]);
            }
        }
        Input::Cl(count) => put(bytes, 8, (word(bytes, 8) & !0xff) | u64::from(count)),
        Input::Divide {
            width,
            signed,
            memory,
        } => {
            let mask = u64::MAX >> (64 - width);
            let numerator = word(bytes, 0) & mask;
            let divisor = (word(bytes, 3 * 8) & mask) | 1;
            // Construct a dividend whose quotient fits, including a nonzero high
            // half. Zero remainder for signed inputs avoids signed rounding issues.
            let dividend = if signed {
                let extend = |v| (((v << (64 - width)) as i64) >> (64 - width)) as i128;
                (extend(numerator) * extend(divisor)) as u128
            } else {
                u128::from(numerator) * u128::from(divisor) + u128::from(rng.next() % divisor)
            };
            let lo = dividend as u64 & mask;
            let hi = (dividend >> width) as u64 & mask;
            let replace =
                |bytes: &mut [u8], offset, n| put(bytes, offset, (word(bytes, offset) & !mask) | n);
            if width == 8 {
                put(bytes, 0, (word(bytes, 0) & !0xffff) | (hi << 8) | lo);
            } else {
                replace(bytes, 0, lo);
                replace(bytes, 2 * 8, hi);
            }
            replace(bytes, if memory { MEM } else { 3 * 8 }, divisor);
        }
        Input::BitTest(width) => put(bytes, 3 * 8, word(bytes, 3 * 8) % u64::from(width)),
        Input::Fp {
            format,
            unary,
            same,
        } => {
            let values = fp_values(format);
            let row = n / 4;
            if row < values.len() * if unary || same { 1 } else { values.len() } {
                let lhs = values[row / values.len()];
                let rhs = values[row % values.len()];
                if same {
                    fp_put(bytes, XMM + 15 * 16, format, rhs);
                } else {
                    fp_put(bytes, XMM, format, lhs);
                    fp_put(bytes, if op.memory { MEM } else { XMM + 16 }, format, rhs);
                }
            }
            // Initially clear sticky exceptions on half of inputs so each new
            // exception is observable, while still checking sticky preservation.
            if n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::FpToInt(format) => {
            let values = fp_values(format);
            if n < 4 * values.len() {
                fp_put(
                    bytes,
                    if op.memory { MEM } else { XMM + 16 },
                    format,
                    values[n / 4],
                );
            }
        }
    }
}

fn corpus(ops: &[Op]) -> Vec<u8> {
    let mut inputs = Vec::new();
    let mut rng = Rng(SEED);
    for (id, op) in ops.iter().enumerate() {
        let samples = match op.input {
            Input::Fp {
                format,
                unary,
                same,
            } => {
                let len = fp_values(format).len();
                4 * if unary || same || op.unsupported {
                    len
                } else {
                    len * len
                } + 64
            }
            Input::FpToInt(format) => 4 * fp_values(format).len() + 64,
            Input::Random | Input::Cl(_) | Input::Divide { .. } | Input::BitTest(_) => 24,
        };
        for n in 0..samples {
            inputs.extend_from_slice(&(id as u64).to_le_bytes());
            let mut bytes = [0; STATE];
            sample(op, n, &mut rng, &mut bytes);
            inputs.extend_from_slice(&bytes);
        }
    }
    inputs
}

// Each input begins with a stub index and then mirrors the output snapshot.
// Each stub is one tested instruction followed by a flag-preserving jump; the
// harness keeps its own RSP out of band so even SPL and RSP can be randomized.
fn assembly(ops: &[Op], count: usize) -> String {
    let mut asm = format!(
        r#"
.intel_syntax noprefix
.global _start
.text
_start:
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
    movdqu xmm0, [rdi+{MEM}]
    movdqu [rip+.Lsandbox], xmm0
    ldmxcsr [rdi+{CSR}]
    push qword ptr [rdi+{RFLAGS}]
    popfq
"#,
        shift = STUB.trailing_zeros()
    );
    for (n, reg) in XMMS.iter().enumerate() {
        writeln!(asm, "    movdqu {reg}, [rdi+{}]", XMM + 16 * n).expect("write to String");
    }
    for (n, reg) in GPRS.iter().enumerate() {
        if *reg != "rdi" {
            writeln!(asm, "    mov {reg}, [rdi+{}]", 8 * n).expect("write to String");
        }
    }
    asm.push_str(
        "    mov rdi, [rdi+56]\n    jmp [rip+.Ltarget]\n.Lcapture:\n    xchg rdi, [rip+.Lout]\n",
    );
    for (n, reg) in GPRS.iter().enumerate() {
        if *reg != "rdi" {
            writeln!(asm, "    mov [rdi+{}], {reg}", 8 * n).expect("write to String");
        }
    }
    for (n, reg) in XMMS.iter().enumerate() {
        writeln!(asm, "    movdqu [rdi+{}], {reg}", XMM + 16 * n).expect("write to String");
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
    movdqu xmm0, [rip+.Lsandbox]
    movdqu [rdi+{MEM}], xmm0
    add rdi, {STATE}
    mov [rip+.Lout], rdi
    lea rax, [rip+.Loutputs_end]
    cmp rdi, rax
    jne .Lnext

    # Write every snapshot to stdout, including when a pipe write is partial.
    lea rsi, [rip+.Loutputs]
    mov edx, {output_size}
    mov edi, 1
.Lwrite:
    mov eax, 1
    syscall
    cmp rax, -4
    je .Lwrite
    test rax, rax
    jle .Lerror
    add rsi, rax
    sub rdx, rax
    jne .Lwrite
    xor edi, edi
    jmp .Lexit
.Lerror:
    mov edi, 1
.Lexit:
    mov eax, 60
    syscall

.section .rodata
.Linputs:
    .incbin "input.bin"
.bss
.balign 16
.Lstack: .skip 8
.Lin: .skip 8
.Lout: .skip 8
.Ltarget: .skip 8
.Loutputs: .skip {output_size}
.Loutputs_end:
.section .sandbox,"aw",@nobits
.balign 16
.Lsandbox: .skip 16
.section .testcases,"ax"
.balign {STUB}
.Lstubs:
"#,
        output_size = STATE * count
    )
    .expect("write to String");
    for (id, op) in ops.iter().enumerate() {
        writeln!(
            asm,
            ".Lcase{id}:\n    {}\n.Lend{id}:\n    jmp .Lcapture\n    .org .Lcase{id}+{STUB}, 0x90",
            op.asm
        )
        .expect("write to String");
    }
    asm.push_str(".set .Lone, 1\n.section .testlens,\"\"\n");
    for id in 0..ops.len() {
        writeln!(asm, "    .byte .Lend{id} - .Lcase{id}").expect("write to String");
    }
    asm
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("arch-x86-native-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(err) if err.kind() == ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
        }
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn as_success(name: &str, output: Output) -> Result<Vec<u8>, String> {
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(format!(
            "{name} {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ))
    }
}

struct NativeBatch {
    code: Vec<u8>,
    lengths: Vec<u8>,
    outputs: Vec<u8>,
}

fn compile_and_run(dir: &Path, ops: &[Op], inputs: &[u8]) -> Result<NativeBatch, String> {
    let write = |name, bytes: &[u8]| fs::write(dir.join(name), bytes).map_err(|e| e.to_string());
    let read = |name| fs::read(dir.join(name)).map_err(|e| e.to_string());
    let count = inputs.len() / (8 + STATE);
    write("input.bin", inputs)?;
    write("run.s", assembly(ops, count).as_bytes())?;
    let run = |cmd, args: &[&str]| {
        let output = Command::new(cmd)
            .current_dir(dir)
            .args(args)
            .output()
            .map_err(|e| format!("{cmd}: {e}"))?;
        as_success(cmd, output)
    };
    run("as", &["--64", "-o", "run.o", "run.s"])?;
    run(
        "ld",
        &[
            "-o",
            "run",
            &format!("--section-start=.sandbox={SANDBOX:#x}"),
            "run.o",
        ],
    )?;
    run(
        "objcopy",
        &[
            "--dump-section",
            ".testcases=code.bin",
            "--dump-section",
            ".testlens=lengths.bin",
            "run",
            "copy",
        ],
    )?;
    let output = run("./run", &[])?;
    assert_eq!(output.len(), STATE * count);
    Ok(NativeBatch {
        code: read("code.bin")?,
        lengths: read("lengths.bin")?,
        outputs: output,
    })
}

struct Model {
    ram: Ram,
    witness: Bits,
    writes: usize,
}
impl Model {
    fn new(bytes: &[u8], undefined_witness: u64) -> Self {
        let mut ram = Ram {
            base: SANDBOX,
            bytes: bytes[MEM..].to_vec(),
            ..Ram::default()
        };
        ram.regs.extend((0..16).map(|id| {
            (
                RegId(id),
                Bits::from_u64(Width::B64, word(bytes, id as usize * 8)),
            )
        }));
        ram.regs.extend((0..16).map(|id| {
            let offset = XMM + 16 * id as usize;
            (
                RegId(32 + id),
                Bits::from_le_bytes(XMM_WIDTH, &bytes[offset..offset + 16]),
            )
        }));
        let rflags = word(bytes, RFLAGS);
        ram.regs.extend(
            FLAGS.map(|(reg, bit)| (reg, Bits::from_u64(Width::B1, u64::from(rflags & bit != 0)))),
        );
        ram.regs.insert(RIP, Bits::from_u64(Width::B64, PC));
        ram.regs
            .insert(MXCSR, Bits::from_u64(Width::B32, word(bytes, CSR)));
        Self {
            ram,
            witness: Bits::from_u64(Width::B16, undefined_witness),
            writes: 0,
        }
    }

    fn difference(&self, native: &[u8], undefined: u64, next: u64) -> String {
        let mut diff = String::new();
        let mut check = |name: &str, got: &Bits, expected| {
            if *got != expected {
                write!(diff, " {name} lifter={got:?} native={expected:?};")
                    .expect("write to String");
            }
        };
        for (n, reg) in GPRS.iter().enumerate() {
            check(
                reg,
                &self.ram.regs[&RegId(n as u16)],
                Bits::from_u64(Width::B64, word(native, n * 8)),
            );
        }
        for (n, reg) in XMMS.iter().enumerate() {
            let offset = XMM + 16 * n;
            let got = &self.ram.regs[&RegId(32 + n as u16)];
            if got.width() == XMM_WIDTH
                && let Some(wide) = got.as_biguint()
            {
                let mut words = wide.iter_u64_digits();
                if words.next().unwrap_or(0) == word(native, offset)
                    && words.next().unwrap_or(0) == word(native, offset + 8)
                {
                    continue;
                }
            }
            check(
                reg,
                got,
                Bits::from_le_bytes(XMM_WIDTH, &native[offset..offset + 16]),
            );
        }
        check(
            "rip/fallthrough",
            &self.ram.regs[&RIP],
            Bits::from_u64(Width::B64, next),
        );
        check(
            "mxcsr",
            &self.ram.regs[&MXCSR],
            Bits::from_u64(Width::B32, word(native, CSR)),
        );
        let expected = word(native, RFLAGS) & STATUS & !undefined;
        let got: u64 = FLAGS
            .iter()
            .map(|(reg, bit)| self.ram.regs[reg].low_u64() * bit)
            .sum::<u64>()
            & !undefined;
        if got != expected {
            write!(
                diff,
                " RFLAGS lifter={got:#05x} native={expected:#05x} undefined={undefined:#05x};"
            )
            .expect("write to String");
        }
        if self.ram.bytes != native[MEM..] {
            write!(
                diff,
                " memory lifter={:02x?} native={:02x?};",
                self.ram.bytes,
                &native[MEM..]
            )
            .expect("write to String");
        }
        diff
    }
}
impl MachineEnv for Model {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadInput(UNDEFINED_FLAGS, Width::B16) = e {
            return Ok(Some(self.witness.clone()));
        }
        if matches!(e, Event::Trap(_)) {
            return Ok(None);
        }
        if matches!(e, Event::WriteReg(..) | Event::WriteMem(..)) {
            self.writes += 1;
        }
        self.ram.event(e)
    }
}

fn subnormal_input(op: &Op, bytes: &[u8]) -> bool {
    if let Input::Fp {
        format,
        unary,
        same,
    } = op.input
    {
        let subnormal = |at| {
            let bits = word(bytes, at);
            bits & format.exp_mask() == 0 && bits & format.frac_mask() != 0
        };
        if same {
            subnormal(XMM + 15 * 16)
        } else {
            subnormal(XMM + 16) || (!unary && subnormal(XMM))
        }
    } else {
        false
    }
}

#[test]
#[ignore = "executes a seeded native x86-64 ELF batch; requires Linux and GNU as, ld, objcopy"]
fn native_differential() -> Result<(), String> {
    for tool in ["as", "ld", "objcopy"] {
        match Command::new(tool).arg("--version").output() {
            Ok(out) => {
                as_success(tool, out)?;
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {
                eprintln!("skipping native differential: missing {tool}");
                return Ok(());
            }
            Err(e) => return Err(format!("{tool}: {e}")),
        }
    }
    let (ops, unavailable) = operations();
    let inputs = corpus(&ops);
    let scratch = Scratch::new().map_err(|e| e.to_string())?;
    let NativeBatch {
        code,
        lengths,
        outputs,
    } = compile_and_run(&scratch.0, &ops, &inputs)?;
    assert_eq!(lengths.len(), ops.len());
    assert_eq!(code.len(), ops.len() * STUB);

    let lifted = lengths
        .iter()
        .enumerate()
        .map(|(id, &len)| {
            let bytes = &code[id * STUB..id * STUB + len as usize];
            let lifted = X86.lift(Window {
                address: Address {
                    context: LONG,
                    pc: PC,
                },
                bytes,
            })?;
            assert_eq!(lifted.len, bytes.len(), "{} {bytes:02x?}", ops[id].asm);
            Ok(lifted)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let executables = lifted
        .iter()
        .map(|l| Executable::new(&l.function))
        .collect::<Result<Vec<_>, _>>()?;
    let mut matched = 0;
    let mut unsupported = BTreeMap::new();
    let mut subnormal = 0;
    let mut rounding = 0;
    let mut typed_subnormal = 0;
    let mut masks = BTreeMap::new();
    let mut mismatches = BTreeMap::new();
    let (input_cases, input_tail) = inputs.as_chunks::<{ STATE + 8 }>();
    let (output_cases, output_tail) = outputs.as_chunks::<STATE>();
    assert!(input_tail.is_empty() && output_tail.is_empty());
    assert_eq!(input_cases.len(), output_cases.len(), "snapshot count");
    for (n, (input, output)) in input_cases.iter().zip(output_cases).enumerate() {
        let id = word(input, 0) as usize;
        let input = &input[8..];
        let op = &ops[id];
        let mut model = Model::new(input, (n as u64).wrapping_mul(0x9e37));
        let exit = executables[id].start(&[])?.run(&mut model, 512)?;
        let next = PC + u64::from(lengths[id]);
        let expected_next = Exit::IndirectJump(Address {
            context: LONG,
            pc: next,
        });
        let expected_subnormal = !op.unsupported && subnormal_input(op, input);
        let mut diff = String::new();
        if exit == Exit::Trap(TrapReason::Unimplemented) && op.unsupported && model.writes == 0 {
            let key = op.asm.split_whitespace().next().expect("mnemonic");
            *unsupported.entry((key, op.memory)).or_insert(0) += 1;
        } else if matches!(
            exit,
            Exit::Trap(TrapReason::FpSubnormal | TrapReason::Unimplemented)
        ) && expected_subnormal
            && model.writes == 0
        {
            // X86's legacy subnormal input guard uses Unimplemented, unlike the
            // typed IR subnormal trap; only classify it with a bit-exact input witness.
            typed_subnormal += usize::from(exit == Exit::Trap(TrapReason::FpSubnormal));
            subnormal += 1;
        } else if exit == expected_next && !op.unsupported && !expected_subnormal {
            diff = model.difference(output, op.undefined, next);
            *masks.entry(op.undefined).or_insert(0) += 1;
            matched += usize::from(diff.is_empty());
        } else {
            rounding += usize::from(exit == Exit::Trap(TrapReason::FpRoundingMode));
            write!(
                diff,
                " unexpected exit={exit:?} writes={} unsupported={} subnormal={expected_subnormal}",
                model.writes, op.unsupported
            )
            .expect("write to String");
        }
        if !diff.is_empty() {
            let key = op.asm.split_whitespace().next().expect("mnemonic");
            let (count, example) = mismatches.entry(key).or_insert((0, String::new()));
            *count += 1;
            if example.is_empty() {
                write!(example, "case {n} {} {:02x?} (rax={:#x}, rbx={:#x}, rcx={:#x}, xmm0={:#x}, xmm1={:#x}, xmm15={:#x}, RFLAGS={:#x}, MXCSR={:#x}, memory={:02x?}):{diff}",
                    op.asm, &code[id * STUB..id * STUB + lengths[id] as usize],
                    word(input, 0), word(input, 3 * 8), word(input, 8), word(input, XMM),
                    word(input, XMM + 16), word(input, XMM + 15 * 16),
                    word(input, RFLAGS), word(input, CSR), &input[MEM..]).expect("write to String");
            }
        }
    }
    eprintln!(
        "native x86 seed={SEED:#x}, stubs={}, cases={}, matched={matched}, FpSubnormal={typed_subnormal}, legacy subnormal guard={}, FpRoundingMode={rounding}, unsupported={}, mismatches={}",
        ops.len(),
        outputs.len() / STATE,
        subnormal - typed_subnormal,
        unsupported.values().sum::<usize>(),
        mismatches.values().map(|(count, _)| count).sum::<usize>()
    );
    for (mask, count) in masks {
        eprintln!("  undefined RFLAGS mask {mask:#05x}: {count} cases");
    }
    eprintln!("  unsupported (mnemonic, memory)={unsupported:?}");
    eprintln!("  unavailable CPU features={unavailable:?}");
    assert!(mismatches.is_empty(), "{mismatches:#?}");
    assert!(matched >= 20_000, "only {matched} cases compared");
    assert!(subnormal > 0);
    Ok(())
}
