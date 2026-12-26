#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

mod avx;

use arch_common::{Lifter, Window};
use arch_common::registers::x86::{AF, CF, DF, FS_BASE, GS_BASE, LONG, MXCSR, OF, PF, RIP, SF, ZF};
use arch_x86::{UNDEFINED_FLAGS, UNDEFINED_RESULT,
    X86, assume_canonical_memory_and_control_targets,};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::{
    collections::BTreeMap,
    fmt::Write as _,
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
    os::unix::process::ExitStatusExt,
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
const D: u64 = 1 << 10;
const O: u64 = 1 << 11;
const STATUS: u64 = C | P | A | Z | S | O;
const FLAGS: [(RegId, u64); 7] = [(CF, C), (PF, P), (AF, A), (ZF, Z), (SF, S), (DF, D), (OF, O)];
const XMM_WIDTH: Width = Width::new(128).expect("valid XMM width");
const PC: u64 = 0x1000;
const SANDBOX: u64 = 0x2000_0000;
const NATIVE_GS_BASE: u64 = SANDBOX + 16;
const XMM: usize = 16 * 8;
const RFLAGS: usize = XMM + 16 * 16;
const CSR: usize = RFLAGS + 8;
const MEM: usize = CSR + 8;
const MEM_BYTES: usize = 32;
const STATE: usize = MEM + MEM_BYTES;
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
    Scan(u8),
    Cmpxchg,
    DoubleShift { width: u8, count: u8, cl: bool },
    Bswap16,
    PackedCount(u8),
    Pack(u8),
    Pclmul,
    Pmaddubsw,
    Fp {
        format: FpFormat,
        unary: bool,
        same: bool,
    },
    FpConvert(FpFormat),
    FpFromInt,
    PackedConvert { format: Option<FpFormat>, lanes: usize, at: usize },
    PackedFp { format: FpFormat, unary: bool, same: bool },
    String { size: u64, movs: bool, repeat: bool, addr32: bool, fs: bool },
    Scas { size: u64, repeat: bool, repne: bool, addr32: bool },
    Segment { addr32: bool },
    StackFlags { pop: bool },
    Cmpxchg16b,
    BmiIndex,
}

struct Op {
    family: &'static str,
    asm: String,
    undefined: u64,
    memory: bool,
    unsupported: bool,
    input: Input,
}

fn op(mnemonic: &str, operands: &str, undefined: u64) -> Op {
    op_fam("base", mnemonic, operands, undefined)
}

fn op_fam(family: &'static str, mnemonic: &str, operands: &str, undefined: u64) -> Op {
    Op {
        family,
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
    for m in ["endbr64", "pause", "cld", "std"] {
        ops.push(op(m, "", 0));
    }
    for (suffix, size) in [("b", 1), ("w", 2), ("d", 4), ("q", 8)] {
        for (m, movs) in [("movs", true), ("stos", false)] {
            for (prefix, repeat, addr32) in [
                ("", false, false), ("rep ", true, false),
                ("addr32 ", false, true), ("addr32 rep ", true, true),
            ] {
                ops.push(Op {
                    memory: true,
                    input: Input::String { size, movs, repeat, addr32, fs: false },
                    ..op(&format!("{prefix}{m}{suffix}"), "", 0)
                });
            }
        }
    }
    for (m, operands, addr32) in [
        ("mov", "rax, qword ptr fs:[r15]", false),
        ("mov", "qword ptr gs:[r15], rax", false),
        ("mov", "r9d, dword ptr fs:[r15d+32]", true),
        ("lea", "rax, fs:[r15+8]", false),
        ("lock add", "qword ptr gs:[r15], rax", false),
    ] {
        ops.push(Op { input: Input::Segment { addr32 }, ..op(m, operands, 0) });
    }
    ops.push(Op {
        memory: true,
        input: Input::String { size: 1, movs: true, repeat: true, addr32: true, fs: true },
        ..op("fs addr32 rep movsb", "", 0)
    });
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
            if !matches!(m, "cmp" | "test") {
                ops.push(op(&format!("lock {m}"), &format!("{mem}, {ext}"), undefined));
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
            ops.push(op(&format!("lock {m}"), &mem, 0));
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
        for m in ["xchg", "xadd", "cmpxchg"] {
            for operands in [
                format!("{a}, {ext}"),
                format!("{b}, {ext}"),
                format!("{ext}, {ext}"),
                format!("{mem}, {ext}"),
            ] {
                ops.push(Op {
                    input: if m == "cmpxchg" { Input::Cmpxchg } else { Input::Random },
                    ..op(m, &operands, 0)
                });
            }
            ops.push(Op {
                input: if m == "cmpxchg" { Input::Cmpxchg } else { Input::Random },
                ..op(&format!("lock {m}"), &format!("{mem}, {ext}"), 0)
            });
            if width == 8 {
                ops.push(op(m, "ah, al", 0));
            }
        }
        for m in ["mul", "imul", "div", "idiv"] {
            for src in [b, &mem] {
                ops.push(Op {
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
                    ops.push(op("imul", &operands, P | A | Z | S));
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
                            input: Input::Scan(width),
                            ..op(m, &format!("{a}, {src}"), undefined)
                        });
                    } else if !unavailable.contains(&m) {
                        unavailable.push(m);
                    }
                }
            }
            for m in ["bt", "bts", "btr", "btc"] {
                // ZF is preserved; only CF is defined.
                for dst in [a, &mem] {
                    for (src, input) in [
                        ("7", Input::Random), ("255", Input::Random), (b, Input::BitTest(width)),
                    ] {
                        let operands = format!("{dst}, {src}");
                        ops.push(Op { input, ..op(m, &operands, P | A | S | O) });
                        if dst == mem && m != "bt" {
                            ops.push(Op {
                                input,
                                ..op(&format!("lock {m}"), &operands, P | A | S | O)
                            });
                        }
                    }
                }
            }
            ops.push(Op {
                input: if width == 16 { Input::Bswap16 } else { Input::Random },
                ..if width == 16 { op("data16 bswap", "eax", 0) } else { op("bswap", a, 0) }
            });
            for m in ["shld", "shrd"] {
                for count in [0, 1, 2, width - 1, width, width + 1, 255] {
                    let effective = count & if width == 64 { 63 } else { 31 };
                    let undefined = if effective == 0 { 0 }
                        else if effective > width { STATUS }
                        else if effective == 1 { A }
                        else { A | O };
                    for dst in [a, &mem] {
                        let immediate = count.to_string();
                        for (src, cl) in [(&*immediate, false), ("cl", true)] {
                            ops.push(Op {
                                input: Input::DoubleShift { width, count, cl },
                                ..op(m, &format!("{dst}, {b}, {src}"), undefined)
                            });
                        }
                    }
                }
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
    for m in ["cbw", "cwde", "cdqe", "cwd", "cdq", "cqo"] {
        ops.push(op(m, "", 0));
    }
    for cc in CC {
        for dst in ["al", "ah", "r9b", "byte ptr [r15]"] {
            ops.push(op(&format!("set{cc}"), dst, 0));
        }
    }
    for m in ["movaps", "movapd", "movdqa", "movups", "movupd", "movdqu"] {
        ops.push(op(m, "xmm15, xmm1", 0));
        let offset = if matches!(m, "movups" | "movupd" | "movdqu") { "+1" } else { "" };
        let mem = format!("xmmword ptr [r15{offset}]");
        ops.push(op(m, &format!("xmm15, {mem}"), 0));
        ops.push(op(m, &format!("{mem}, xmm1"), 0));
    }
    for (m, gpr, mem) in [
        ("movd", "r9d", "dword ptr [r15+1]"),
        ("movq", "r9", "qword ptr [r15+1]"),
        ("movss", "", "dword ptr [r15+1]"),
        ("movsd", "", "qword ptr [r15+1]"),
        ("movhps", "", "qword ptr [r15+1]"),
        ("movhpd", "", "qword ptr [r15+1]"),
        ("movlps", "", "qword ptr [r15+1]"),
        ("movlpd", "", "qword ptr [r15+1]"),
    ] {
        ops.push(op(m, &format!("xmm15, {mem}"), 0));
        ops.push(op(m, &format!("{mem}, xmm1"), 0));
        if !gpr.is_empty() {
            ops.push(op(m, &format!("xmm15, {gpr}"), 0));
            ops.push(op(m, &format!("{gpr}, xmm1"), 0));
        }
        if matches!(m, "movq" | "movss" | "movsd") {
            ops.push(op(m, "xmm15, xmm1", 0));
            ops.push(op(m, "xmm15, xmm15", 0));
        }
    }
    for m in ["movlhps", "movhlps"] {
        ops.push(op(m, "xmm15, xmm1", 0));
        ops.push(op(m, "xmm15, xmm15", 0));
    }
    for m in [
        "xorps", "xorpd", "orps", "orpd", "andps", "andpd", "andnps", "andnpd",
        "pxor", "por", "pand", "pandn", "paddb", "paddw", "paddd", "paddq", "psubb", "psubw",
        "psubd", "psubq",
    ] {
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(op(m, &format!("xmm15, {src}"), 0));
        }
    }
    for m in [
        "pcmpeqb", "pcmpeqw", "pcmpeqd", "pcmpgtb", "pcmpgtw", "pcmpgtd",
        "punpcklbw", "punpcklwd", "punpckldq", "punpcklqdq", "punpckhbw", "punpckhwd",
        "punpckhdq", "punpckhqdq", "pmuludq", "packuswb", "packsswb", "packssdw",
        "unpcklps", "unpcklpd", "unpckhps", "unpckhpd", "pminub", "pmaxub", "pminsw", "pmaxsw",
        "paddusb", "paddusw", "psubusb", "psubusw", "pavgb", "pavgw",
    ] {
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(Op {
                input: match m {
                    "packuswb" | "packsswb" => Input::Pack(16),
                    "packssdw" => Input::Pack(32),
                    _ => Input::Random,
                },
                ..op(m, &format!("xmm15, {src}"), 0)
            });
        }
    }
    for m in ["pmovmskb", "movmskps", "movmskpd"] {
        ops.push(op(m, "r9d, xmm15", 0));
    }
    for m in ["pshufd", "pshuflw", "pshufhw", "shufps", "shufpd"] {
        for imm in [0, 0x1b, 0xe4, 0xff] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(op(m, &format!("xmm15, {src}, {imm}"), 0));
            }
        }
    }
    for (m, width) in [
        ("psrlw", 16), ("psrld", 32), ("psrlq", 64),
        ("psllw", 16), ("pslld", 32), ("psllq", 64),
        ("psraw", 16), ("psrad", 32), ("psrldq", 16), ("pslldq", 16),
    ] {
        for imm in [0, 1, width - 1, width, width + 1, 255] {
            ops.push(op(m, &format!("xmm15, {imm}"), 0));
        }
        if !matches!(m, "psrldq" | "pslldq") {
            for src in ["xmm1", "xmmword ptr [r15]"] {
                ops.push(Op { input: Input::PackedCount(width), ..op(m, &format!("xmm15, {src}"), 0) });
            }
        }
    }
    for imm in [0, 3, 7, 255] {
        for src in ["r9d", "word ptr [r15+1]"] {
            ops.push(op("pinsrw", &format!("xmm15, {src}, {imm}"), 0));
        }
        ops.push(op("pextrw", &format!("r9d, xmm15, {imm}"), 0));
        if std::is_x86_feature_detected!("sse4.1") {
            ops.push(op("pextrw", &format!("word ptr [r15+1], xmm15, {imm}"), 0));
        }
    }
    if !std::is_x86_feature_detected!("sse4.1") {
        unavailable.push("pextrw m16 (SSE4.1)");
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
                input: Input::FpFromInt,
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
                    input: Input::FpConvert(format),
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
                input: Input::FpConvert(format),
                ..op(&format!("cvt{suffix}2{target}"), &format!("xmm0, {src}"), 0)
            });
        }
    }
    for (m, format, lanes, mem, at) in [
        ("cvtdq2ps", None, 4, "xmmword ptr [r15]", MEM),
        ("cvtps2pd", Some(FpFormat::F32), 2, "qword ptr [r15+1]", MEM + 1),
        ("cvtdq2pd", None, 2, "qword ptr [r15+1]", MEM + 1),
        ("cvtpd2ps", Some(FpFormat::F64), 2, "xmmword ptr [r15]", MEM),
    ] {
        for (src, at) in [("xmm1", XMM + 16), ("xmm15", XMM + 15 * 16), (mem, at)] {
            ops.push(Op {
                input: Input::PackedConvert { format, lanes, at },
                ..op_fam("sse2", m, &format!("xmm15, {src}"), 0)
            });
        }
    }

    // --- Round 72 Tier 1 additions (CPUID-gated per ISA family) ---

    // Fences, prefetches, PUSHFQ/POPFQ, SCAS* (base x86-64); LAHF/SAHF (CPUID.80000001H:ECX[0])
    for m in ["mfence", "lfence", "sfence"] {
        ops.push(op_fam("base", m, "", 0));
    }
    let has_lahf_lm = {
        let max_ext = std::arch::x86_64::__cpuid(0x8000_0000).eax;
        max_ext >= 0x8000_0001 && (std::arch::x86_64::__cpuid(0x8000_0001).ecx & 1) != 0
    };
    if has_lahf_lm {
        for m in ["lahf", "sahf"] {
            ops.push(op_fam("lahf_lm", m, "", 0));
        }
    } else {
        unavailable.push("lahf_lm");
    }
    for m in ["prefetcht0", "prefetcht1", "prefetcht2", "prefetchnta"] {
        ops.push(op_fam("base", m, "byte ptr [r15]", 0));
    }
    ops.push(Op {
        memory: true,
        input: Input::StackFlags { pop: false },
        ..op_fam("base", "pushfq", "", 0)
    });
    ops.push(Op {
        memory: true,
        input: Input::StackFlags { pop: true },
        ..op_fam("base", "popfq", "", 0)
    });
    for (suffix, size) in [("b", 1u64), ("w", 2), ("d", 4), ("q", 8)] {
        for (prefix, repeat, repne, addr32) in [
            ("", false, false, false),
            ("repe ", true, false, false),
            ("repne ", true, true, false),
            ("addr32 repne ", true, true, true),
        ] {
            ops.push(Op {
                memory: true,
                input: Input::Scas { size, repeat, repne, addr32 },
                ..op_fam("base", &format!("{prefix}scas{suffix}"), "", 0)
            });
        }
    }

    // CMPXCHG16B (cx16)
    if std::is_x86_feature_detected!("cmpxchg16b") {
        for m in ["cmpxchg16b", "lock cmpxchg16b"] {
            ops.push(Op {
                memory: true,
                input: Input::Cmpxchg16b,
                ..op_fam("cx16", m, "xmmword ptr [r15]", 0)
            });
        }
    } else {
        unavailable.push("cx16");
    }

    // Baseline SSE2 completion: packed FP, scalar/packed CMP*, CVT*2SI/DQ, packed int mul/sad, movnt*
    for (format, suffix) in [(FpFormat::F32, "ps"), (FpFormat::F64, "pd")] {
        for m in ["add", "sub", "mul", "div", "sqrt", "min", "max"] {
            for (dst, src, same) in [
                ("xmm0", "xmm1", false),
                ("xmm15", "xmm15", true),
                ("xmm0", "xmmword ptr [r15]", false),
            ] {
                ops.push(Op {
                    input: Input::PackedFp { format, unary: m == "sqrt", same },
                    ..op_fam("sse2", &format!("{m}{suffix}"), &format!("{dst}, {src}"), 0)
                });
            }
        }
        for pred in 0..8u8 {
            for (dst, src, same) in [
                ("xmm0", "xmm1", false),
                ("xmm15", "xmm15", true),
                ("xmm0", "xmmword ptr [r15]", false),
            ] {
                ops.push(Op {
                    input: Input::PackedFp { format, unary: false, same },
                    ..op_fam("sse2", &format!("cmp{suffix}"), &format!("{dst}, {src}, {pred}"), 0)
                });
            }
        }
    }
    for (format, suffix, mem) in [
        (FpFormat::F32, "ss", "dword ptr [r15]"),
        (FpFormat::F64, "sd", "qword ptr [r15]"),
    ] {
        for pred in 0..8u8 {
            ops.push(Op {
                input: Input::Fp { format, unary: false, same: false },
                ..op_fam("sse2", &format!("cmp{suffix}"), &format!("xmm0, xmm1, {pred}"), 0)
            });
            ops.push(Op {
                input: Input::Fp { format, unary: false, same: false },
                ..op_fam("sse2", &format!("cmp{suffix}"), &format!("xmm0, {mem}, {pred}"), 0)
            });
        }
        for gpr in ["eax", "rax"] {
            for src in ["xmm1", mem] {
                ops.push(Op {
                    input: Input::FpConvert(format),
                    ..op_fam("sse2", &format!("cvt{suffix}2si"), &format!("{gpr}, {src}"), 0)
                });
            }
        }
    }
    for (m, format, lanes) in [
        ("cvttps2dq", FpFormat::F32, 4),
        ("cvtps2dq", FpFormat::F32, 4),
        ("cvttpd2dq", FpFormat::F64, 2),
        ("cvtpd2dq", FpFormat::F64, 2),
    ] {
        for (src, at) in [("xmm1", XMM + 16), ("xmm15", XMM + 15 * 16), ("xmmword ptr [r15]", MEM)] {
            ops.push(Op {
                input: Input::PackedConvert { format: Some(format), lanes, at },
                ..op_fam("sse2", m, &format!("xmm15, {src}"), 0)
            });
        }
    }
    for m in ["pmullw", "pmulhw", "pmulhuw", "pmaddwd", "psadbw"] {
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(op_fam("sse2", m, &format!("xmm15, {src}"), 0));
        }
    }
    for m in ["movntdq", "movntps", "movntpd"] {
        ops.push(op_fam("sse2", m, "xmmword ptr [r15], xmm1", 0));
    }
    ops.push(op_fam("sse2", "movnti", "dword ptr [r15+1], r9d", 0));
    ops.push(op_fam("sse2", "movnti", "qword ptr [r15+1], r9", 0));

    // SSE3
    if std::is_x86_feature_detected!("sse3") {
        ops.push(op_fam("sse3", "lddqu", "xmm15, xmmword ptr [r15+1]", 0));
        for src in ["xmm1", "xmm15", "qword ptr [r15+1]"] {
            ops.push(op_fam("sse3", "movddup", &format!("xmm15, {src}"), 0));
        }
        for m in ["movshdup", "movsldup"] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(op_fam("sse3", m, &format!("xmm15, {src}"), 0));
            }
        }
        for (m, format) in [
            ("haddps", FpFormat::F32),
            ("hsubps", FpFormat::F32),
            ("haddpd", FpFormat::F64),
            ("hsubpd", FpFormat::F64),
        ] {
            for (dst, src, same) in [
                ("xmm0", "xmm1", false),
                ("xmm15", "xmm15", true),
                ("xmm0", "xmmword ptr [r15]", false),
            ] {
                ops.push(Op {
                    input: Input::PackedFp { format, unary: false, same },
                    ..op_fam("sse3", m, &format!("{dst}, {src}"), 0)
                });
            }
        }
    } else {
        unavailable.push("sse3");
    }

    // SSSE3
    if std::is_x86_feature_detected!("ssse3") {
        for m in [
            "pshufb", "pabsb", "pabsw", "pabsd", "psignb", "psignw", "psignd",
            "pmulhrsw", "phaddw", "phaddd", "phsubw", "phsubd",
        ] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(op_fam("ssse3", m, &format!("xmm15, {src}"), 0));
            }
        }
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(Op {
                input: Input::Pmaddubsw,
                ..op_fam("ssse3", "pmaddubsw", &format!("xmm15, {src}"), 0)
            });
        }
        for imm in [0u8, 1, 5, 15, 16, 17, 31, 32, 255] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(op_fam("ssse3", "palignr", &format!("xmm15, {src}, {imm}"), 0));
            }
        }
    } else {
        unavailable.push("ssse3");
    }

    // PCLMULQDQ
    if std::is_x86_feature_detected!("pclmulqdq") {
        for imm in [0x00u8, 0x01, 0x10, 0x11, 0xee, 0xef, 0xfe, 0xff] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(Op {
                    input: Input::Pclmul,
                    ..op_fam("pclmulqdq", "pclmulqdq", &format!("xmm15, {src}, {imm}"), 0)
                });
            }
        }
    } else {
        unavailable.push("pclmulqdq");
    }

    // SSE4.1
    if std::is_x86_feature_detected!("sse4.1") {
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(op_fam("sse4_1", "ptest", &format!("xmm15, {src}"), 0));
        }
        for (m, mem) in [
            ("pmovzxbw", "qword ptr [r15+1]"),
            ("pmovzxbd", "dword ptr [r15+1]"),
            ("pmovzxbq", "word ptr [r15+1]"),
            ("pmovzxwd", "qword ptr [r15+1]"),
            ("pmovzxwq", "dword ptr [r15+1]"),
            ("pmovzxdq", "qword ptr [r15+1]"),
            ("pmovsxbw", "qword ptr [r15+1]"),
            ("pmovsxbd", "dword ptr [r15+1]"),
            ("pmovsxbq", "word ptr [r15+1]"),
            ("pmovsxwd", "qword ptr [r15+1]"),
            ("pmovsxwq", "dword ptr [r15+1]"),
            ("pmovsxdq", "qword ptr [r15+1]"),
        ] {
            for src in ["xmm1", "xmm15", mem] {
                ops.push(op_fam("sse4_1", m, &format!("xmm15, {src}"), 0));
            }
        }
        for m in [
            "pmulld", "pmuldq", "pminsb", "pminsd", "pminuw", "pminud",
            "pmaxsb", "pmaxsd", "pmaxuw", "pmaxud", "pcmpeqq", "packusdw",
        ] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(Op {
                    input: if m == "packusdw" { Input::Pack(32) } else { Input::Random },
                    ..op_fam("sse4_1", m, &format!("xmm15, {src}"), 0)
                });
            }
        }
        for m in ["pblendvb", "blendvps", "blendvpd"] {
            for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
                ops.push(op_fam("sse4_1", m, &format!("xmm15, {src}, xmm0"), 0));
            }
        }
        for imm in [0u8, 0x05, 0x0a, 0x55, 0xff] {
            for src in ["xmm1", "xmmword ptr [r15]"] {
                ops.push(op_fam("sse4_1", "pblendw", &format!("xmm15, {src}, {imm}"), 0));
            }
        }
        for imm in [0u8, 0x5, 0xa, 0xf] {
            ops.push(op_fam("sse4_1", "blendps", &format!("xmm15, xmm1, {imm}"), 0));
            ops.push(op_fam("sse4_1", "blendps", &format!("xmm15, xmmword ptr [r15], {imm}"), 0));
        }
        for imm in [0u8, 1, 2, 3] {
            ops.push(op_fam("sse4_1", "blendpd", &format!("xmm15, xmm1, {imm}"), 0));
            ops.push(op_fam("sse4_1", "blendpd", &format!("xmm15, xmmword ptr [r15], {imm}"), 0));
        }
        for imm in [0u8, 7, 15, 255] {
            ops.push(op_fam("sse4_1", "pinsrb", &format!("xmm15, r9d, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pinsrb", &format!("xmm15, byte ptr [r15+1], {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrb", &format!("r9d, xmm15, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrb", &format!("byte ptr [r15+1], xmm15, {imm}"), 0));
        }
        for imm in [0u8, 1, 3, 255] {
            ops.push(op_fam("sse4_1", "pinsrd", &format!("xmm15, r9d, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pinsrd", &format!("xmm15, dword ptr [r15+1], {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrd", &format!("r9d, xmm15, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrd", &format!("dword ptr [r15+1], xmm15, {imm}"), 0));
        }
        for imm in [0u8, 1, 255] {
            ops.push(op_fam("sse4_1", "pinsrq", &format!("xmm15, r9, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pinsrq", &format!("xmm15, qword ptr [r15+1], {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrq", &format!("r9, xmm15, {imm}"), 0));
            ops.push(op_fam("sse4_1", "pextrq", &format!("qword ptr [r15+1], xmm15, {imm}"), 0));
        }
        for imm in [0u8, 1, 2, 3, 4, 8, 9, 10, 11, 12] {
            for (m, format, scalar, mem) in [
                ("roundss", FpFormat::F32, true, "dword ptr [r15]"),
                ("roundsd", FpFormat::F64, true, "qword ptr [r15]"),
                ("roundps", FpFormat::F32, false, "xmmword ptr [r15]"),
                ("roundpd", FpFormat::F64, false, "xmmword ptr [r15]"),
            ] {
                for src in ["xmm1", mem] {
                    ops.push(Op {
                        input: if scalar {
                            Input::FpConvert(format)
                        } else {
                            Input::PackedFp { format, unary: true, same: false }
                        },
                        ..op_fam("sse4_1", m, &format!("xmm0, {src}, {imm}"), 0)
                    });
                }
            }
        }
    } else {
        unavailable.push("sse4_1");
    }

    // SSE4.2
    if std::is_x86_feature_detected!("sse4.2") {
        for src in ["xmm1", "xmm15", "xmmword ptr [r15]"] {
            ops.push(op_fam("sse4_2", "pcmpgtq", &format!("xmm15, {src}"), 0));
        }
        for operands in [
            "eax, bl",
            "eax, byte ptr [r15+1]",
            "rax, bl",
            "rax, byte ptr [r15+1]",
            "eax, bx",
            "eax, word ptr [r15+1]",
            "eax, ebx",
            "eax, dword ptr [r15+1]",
            "rax, rbx",
            "rax, qword ptr [r15+1]",
        ] {
            ops.push(op_fam("sse4_2", "crc32", operands, 0));
        }
    } else {
        unavailable.push("sse4_2");
    }

    // BMI1 (VEX GPR-only)
    if std::is_x86_feature_detected!("bmi1") {
        for (dst, s1, s2, mem) in [
            ("eax", "ebx", "ecx", "dword ptr [r15+1]"),
            ("rax", "rbx", "rcx", "qword ptr [r15+1]"),
        ] {
            for src in [s2, mem] {
                ops.push(op_fam("bmi1", "andn", &format!("{dst}, {s1}, {src}"), P | A));
            }
            for src in [s1, mem] {
                ops.push(Op {
                    input: Input::BmiIndex,
                    ..op_fam("bmi1", "bextr", &format!("{dst}, {src}, {s2}"), P | A | S)
                });
                for m in ["blsi", "blsmsk", "blsr"] {
                    ops.push(Op {
                        input: Input::Scan(if dst == "rax" { 64 } else { 32 }),
                        ..op_fam("bmi1", m, &format!("{dst}, {src}"), P | A)
                    });
                }
            }
        }
    } else {
        unavailable.push("bmi1");
    }

    // BMI2 (VEX GPR-only)
    if std::is_x86_feature_detected!("bmi2") {
        for (dst, d2, s1, s2, mem) in [
            ("eax", "r9d", "ebx", "ecx", "dword ptr [r15+1]"),
            ("rax", "r9", "rbx", "rcx", "qword ptr [r15+1]"),
        ] {
            for src in [s1, mem] {
                ops.push(Op {
                    input: Input::BmiIndex,
                    ..op_fam("bmi2", "bzhi", &format!("{dst}, {src}, {s2}"), P | A)
                });
                ops.push(op_fam("bmi2", "mulx", &format!("{dst}, {d2}, {src}"), 0));
                ops.push(op_fam("bmi2", "mulx", &format!("{dst}, {dst}, {src}"), 0));
                for imm in [0u8, 1, 13, 31, 32, 63, 255] {
                    ops.push(op_fam("bmi2", "rorx", &format!("{dst}, {src}, {imm}"), 0));
                }
                for m in ["shlx", "shrx", "sarx"] {
                    ops.push(Op {
                        input: Input::BmiIndex,
                        ..op_fam("bmi2", m, &format!("{dst}, {src}, {s2}"), 0)
                    });
                }
            }
            for src in [s2, mem] {
                ops.push(op_fam("bmi2", "pdep", &format!("{dst}, {s1}, {src}"), 0));
                ops.push(op_fam("bmi2", "pext", &format!("{dst}, {s1}, {src}"), 0));
            }
        }
    } else {
        unavailable.push("bmi2");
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

const I32_CONVERSION_EDGES: [i32; 19] = [
    0, 1, -1,
    (1 << 24) - 1, 1 << 24, (1 << 24) + 1, (1 << 24) + 2, (1 << 24) + 3,
    -(1 << 24) + 1, -(1 << 24), -(1 << 24) - 1, -(1 << 24) - 2, -(1 << 24) - 3,
    i32::MIN, i32::MIN + 1, i32::MIN + 64, i32::MAX, i32::MAX - 1, i32::MAX - 63,
];

fn narrow_boundaries() -> [f64; 6] {
    [
        2.0_f64.powi(-150),
        f64::from(f32::from_bits(1)),
        f64::from(f32::from_bits(0x007f_ffff)),
        f64::from(f32::MIN_POSITIVE),
        f64::from(f32::MAX) + 2.0_f64.powi(103),
        f64::from(f32::MAX),
    ]
}

fn narrow_boundary_bits(edge: usize) -> Option<u64> {
    let bits = narrow_boundaries().get(edge / 6)?.to_bits()
        .wrapping_add_signed((edge % 3) as i64 - 1);
    Some(bits | (((edge / 3) as u64 & 1) << 63))
}

// Unlike the small payloads in fp_values, these NaNs retain payload bits
// after narrowing to single precision.
const WIDE_NANS: [u64; 4] = [
    0x7ff8_acbd_1234_5678, 0xfff8_acbd_1234_5678,
    0x7ff7_acbd_1234_5678, 0xfff7_acbd_1234_5678,
];

fn packed_corner_len(format: Option<FpFormat>) -> usize {
    match format {
        None => I32_CONVERSION_EDGES.len(),
        Some(FpFormat::F32) => fp_values(FpFormat::F32).len(),
        Some(FpFormat::F64) => fp_values(FpFormat::F64).len()
            + 6 * narrow_boundaries().len() + WIDE_NANS.len(),
    }
}

fn packed_corner(format: Option<FpFormat>, edge: usize) -> u64 {
    let Some(format) = format else {
        return I32_CONVERSION_EDGES[edge] as u32 as u64;
    };
    let values = fp_values(format);
    if let Some(&value) = values.get(edge) {
        return value;
    }
    let edge = edge - values.len();
    narrow_boundary_bits(edge).unwrap_or_else(|| WIDE_NANS[edge - 6 * narrow_boundaries().len()])
}

fn fp_put(bytes: &mut [u8], offset: usize, format: FpFormat, n: u64) {
    let width = usize::from(format.width().bits() / 8);
    bytes[offset..offset + width].copy_from_slice(&n.to_le_bytes()[..width]);
}

fn sample(op: &Op, n: usize, rng: &mut Rng, bytes: &mut [u8]) {
    for offset in (0..STATE).step_by(8) {
        put(bytes, offset, rng.next());
    }
    put(bytes, RFLAGS, (word(bytes, RFLAGS) & (STATUS | D)) | 2);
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
            // half. Give the remainder the same sign as the signed dividend.
            let dividend = if signed {
                let extend = |v| (((v << (64 - width)) as i64) >> (64 - width)) as i128;
                let divisor = extend(divisor);
                let product = extend(numerator) * divisor;
                let remainder = i128::from(rng.next()) % divisor.abs();
                if product < 0 { (product - remainder) as u128 } else { (product + remainder) as u128 }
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
        Input::BitTest(width) => {
            if op.memory {
                put(bytes, 15 * 8, SANDBOX + 8);
                let bit = (n as i64 % 3 - 1) * i64::from(width)
                    + (rng.next() % u64::from(width)) as i64;
                put(bytes, 3 * 8, bit as u64);
            }
        }
        Input::Scan(_) => {
            if n.is_multiple_of(8) {
                put(bytes, if op.memory { MEM } else { 3 * 8 }, 0);
            }
        }
        Input::Cmpxchg => {
            if op.memory && n.is_multiple_of(2) {
                put(bytes, 0, word(bytes, MEM));
            }
        }
        Input::DoubleShift { count, cl, .. } => {
            if cl {
                put(bytes, 8, (word(bytes, 8) & !0xff) | u64::from(count));
            }
        }
        Input::Bswap16 => {}
        Input::PackedCount(width) => {
            let width = u64::from(width);
            let counts = [0, 1, width - 1, width, width + 1, 255, 1 << 32, 1 << 63];
            put(bytes, if op.memory { MEM } else { XMM + 16 }, counts[n % counts.len()]);
        }
        Input::Pack(width) if n < 16 => {
            let lane_bytes = usize::from(width / 8);
            let edges = [-32769i32, -32768, -129, -128, -1, 0, 1, 127, 128, 255, 256, 32767, 32768];
            for dst in [XMM + 15 * 16, if op.memory { MEM } else { XMM + 16 }] {
                for lane in 0..16 / lane_bytes {
                    let at = dst + lane * lane_bytes;
                    let value = edges[(n + lane + usize::from(dst == MEM)) % edges.len()];
                    bytes[at..at + lane_bytes].copy_from_slice(&value.to_le_bytes()[..lane_bytes]);
                }
            }
        }
        Input::Pack(_) => {}
        Input::Pclmul if n < 4 => {
            const PATS: [(u64, u64); 4] = [
                (1u64 << 63, 1u64 << 63),
                (u64::MAX, u64::MAX),
                (0x8000_0000_0000_0001, 0x8000_0000_8000_0001),
                (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
            ];
            let (lo, hi) = PATS[n];
            put(bytes, XMM + 15 * 16, lo);
            put(bytes, XMM + 15 * 16 + 8, hi);
            let rhs = if op.memory { MEM } else { XMM + 16 };
            put(bytes, rhs, hi);
            put(bytes, rhs + 8, lo);
        }
        Input::Pclmul => {}
        Input::Pmaddubsw if n < 2 => {
            const A: [u8; 16] = [255, 255, 255, 255, 255, 191, 255, 1, 254, 255, 255, 129, 255, 255, 255, 255];
            const B: [u8; 16] = [127, 127, 0x80, 0x80, 127, 2, 0x80, 0x80, 127, 2, 0x80, 0xff, 127, 0x80, 0xff, 0xff];
            let (lhs_bytes, rhs_bytes) = if n == 0 { (&A, &B) } else { (&B, &A) };
            bytes[XMM + 15 * 16..XMM + 15 * 16 + 16].copy_from_slice(lhs_bytes);
            let rhs = if op.memory { MEM } else { XMM + 16 };
            bytes[rhs..rhs + 16].copy_from_slice(rhs_bytes);
        }
        Input::Pmaddubsw => {}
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
            // Observe each new exception in every boundary case, including all
            // rounding modes; randomized inputs also check sticky preservation.
            if row < values.len() * if unary || same { 1 } else { values.len() } || n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::FpConvert(format) => {
            let values = fp_values(format);
            if n < 4 * values.len() {
                fp_put(
                    bytes,
                    if op.memory { MEM } else { XMM + 16 },
                    format,
                    values[n / 4],
                );
            }
            if format == FpFormat::F64 && n >= 4 * values.len() {
                let edge = (n - 4 * values.len()) / 4;
                if let Some(bits) = narrow_boundary_bits(edge) {
                    fp_put(bytes, if op.memory { MEM } else { XMM + 16 }, format, bits);
                }
            }
            if n < 4 * values.len() || n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::FpFromInt => {
            let edges = [
                0i64, 1, -1, (1 << 24) + 1, -(1 << 24) - 1, (1 << 53) + 1, -(1 << 53) - 1,
                i32::MIN.into(), i32::MAX.into(), i64::MIN, i64::MAX,
            ];
            if let Some(&value) = edges.get(n / 4) {
                put(bytes, if op.memory { MEM } else { 0 }, value as u64);
            }
            if n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::PackedConvert { format, lanes, at } => {
            let corners = packed_corner_len(format);
            let row = n / 4;
            if row < corners {
                let storage = format.unwrap_or(FpFormat::F32);
                let lane_bytes = usize::from(storage.width().bits() / 8);
                for lane in 0..lanes {
                    // Visit every edge in each active lane under each RC, and
                    // leave the ignored source lanes randomized.
                    let edge = (row + lane * 7) % corners;
                    fp_put(bytes, at + lane * lane_bytes, storage, packed_corner(format, edge));
                }
            }
            if row < corners || n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::String { size, movs, repeat, addr32, fs } => {
            let count = if repeat { (n as u64 / 2) % 4 } else { 1 };
            let backward = !n.is_multiple_of(2);
            let flags = (word(bytes, RFLAGS) & !D) | if backward { D } else { 0 };
            put(bytes, RFLAGS, flags);
            let shift = if backward { count.saturating_sub(1) * size } else { 0 };
            let dst = if (n / 8).is_multiple_of(2) || count == 3 { size } else { 16 };
            let high = if addr32 { 0x1234_u64 << 32 } else { 0 };
            put(bytes, 7 * 8, high | (SANDBOX + dst + shift));
            if movs {
                let base = if fs { 0 } else { SANDBOX };
                put(bytes, 6 * 8, high | (base + shift));
            }
            if repeat {
                put(bytes, 8, high | count);
            }
        }
        Input::PackedFp { format, unary, same } => {
            let values = fp_values(format);
            let lane_count = 128 / usize::from(format.width().bits());
            let lane_bytes = usize::from(format.width().bits() / 8);
            let row = n / 4;
            if row < values.len() {
                for l in 0..lane_count {
                    let a = values[(row + l * 5) % values.len()];
                    let b_val = values[(row * 3 + l * 7 + 1) % values.len()];
                    if same {
                        fp_put(bytes, XMM + 15 * 16 + l * lane_bytes, format, a);
                    } else {
                        if !unary {
                            fp_put(bytes, XMM + l * lane_bytes, format, a);
                        }
                        fp_put(
                            bytes,
                            (if op.memory { MEM } else { XMM + 16 }) + l * lane_bytes,
                            format,
                            b_val,
                        );
                    }
                }
            }
            if row < values.len() || n % 8 < 4 {
                put(bytes, CSR, word(bytes, CSR) & !0x3f);
            }
        }
        Input::Scas { size, repeat, repne, addr32 } => {
            let count = if repeat { (n as u64) % 5 } else { 1 };
            let backward = (n / 5) % 2 == 1;
            let flags = (word(bytes, RFLAGS) & !D) | if backward { D } else { 0 };
            put(bytes, RFLAGS, flags);
            let shift = if backward { count.saturating_sub(1) * size } else { 0 };
            let start = SANDBOX + shift;
            let high = if addr32 { 0x1234_u64 << 32 } else { 0 };
            put(bytes, 7 * 8, high | start);
            if repeat {
                put(bytes, 8, high | count);
            }
            let target = word(bytes, 0);
            let idx = (n / 10) % 4;
            if repne && idx < 3 && (idx as u64) < count {
                let off = if backward { (count - 1 - idx as u64) * size } else { (idx as u64) * size };
                bytes[MEM + off as usize..MEM + (off + size) as usize]
                    .copy_from_slice(&target.to_le_bytes()[..size as usize]);
            } else if !repne && count > 0 {
                for k in 0..count.min(idx as u64) {
                    let off = if backward { (count - 1 - k) * size } else { k * size };
                    bytes[MEM + off as usize..MEM + (off + size) as usize]
                        .copy_from_slice(&target.to_le_bytes()[..size as usize]);
                }
            }
        }
        Input::StackFlags { pop } => {
            put(bytes, 4 * 8, SANDBOX + 16);
            if pop {
                let f = (rng.next() & (STATUS | D)) | 0x0202;
                put(bytes, MEM + 16, f);
            }
        }
        Input::Cmpxchg16b => {
            if n.is_multiple_of(2) {
                put(bytes, 0, word(bytes, MEM));
                put(bytes, 2 * 8, word(bytes, MEM + 8));
            }
        }
        Input::BmiIndex => {
            let edges: [u64; 12] = [0, 1, 7, 15, 31, 32, 33, 63, 64, 65, 255, 0x0804];
            let v = if n < edges.len() {
                edges[n] | ((edges[(n * 5 + 3) % edges.len()] & 0xff) << 8)
            } else {
                rng.next()
            };
            put(bytes, 8, v);
        }
        Input::Segment { addr32 } => {
            let offset = n as u64 % 8;
            let addr = if addr32 {
                (0x1234_u64 << 32) | u64::from((offset as u32).wrapping_sub(32))
            } else {
                offset
            };
            put(bytes, 15 * 8, addr);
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
            Input::FpConvert(format) => 4 * fp_values(format).len() + 120,
            Input::FpFromInt => 56,
            Input::PackedConvert { format, .. } => 4 * packed_corner_len(format) + 64,
            Input::PackedFp { format, .. } => 4 * fp_values(format).len() + 32,
            Input::Scas { .. } => 40,
            Input::Random | Input::Cl(_) | Input::Divide { .. } | Input::BitTest(_)
            | Input::Scan(_) | Input::Cmpxchg | Input::DoubleShift { .. } | Input::Bswap16
            | Input::PackedCount(_) | Input::Pack(_) | Input::Pclmul | Input::Pmaddubsw | Input::String { .. } | Input::Segment { .. }
            | Input::StackFlags { .. } | Input::Cmpxchg16b | Input::BmiIndex => 24,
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
    # arch_prctl(ARCH_SET_FS, SANDBOX), arch_prctl(ARCH_SET_GS, NATIVE_GS_BASE).
    mov eax, 158
    mov edi, 0x1002
    mov esi, {SANDBOX}
    syscall
    test eax, eax
    jne .Lerror
    mov eax, 158
    mov edi, 0x1001
    mov esi, {NATIVE_GS_BASE}
    syscall
    test eax, eax
    jne .Lerror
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
    movdqu xmm0, [rdi+{MEM}+16]
    movdqu [rip+.Lsandbox+16], xmm0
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
    movdqu xmm0, [rip+.Lsandbox+16]
    movdqu [rdi+{MEM}+16], xmm0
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
.Lsandbox: .skip {MEM_BYTES}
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

fn compile_and_run(
    dir: &Path,
    ops: &[Op],
    inputs: &[u8],
    signal: Option<i32>,
) -> Result<NativeBatch, String> {
    let write = |name, bytes: &[u8]| {
        fs::write(dir.join(name), bytes).map_err(|e| format!("writing {name}: {e}"))
    };
    let read = |name| fs::read(dir.join(name)).map_err(|e| format!("reading {name}: {e}"));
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
    let output = Command::new("./run")
        .current_dir(dir)
        .output()
        .map_err(|e| format!("./run: {e}"))?;
    let output = if let Some(signal) = signal {
        assert_eq!(output.status.signal(), Some(signal), "{}", ops[0].asm);
        assert!(output.stdout.is_empty());
        output.stdout
    } else {
        let output = as_success("./run", output)?;
        assert_eq!(output.len(), STATE * count);
        output
    };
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
        ram.regs.insert(FS_BASE, Bits::from_u64(Width::B64, SANDBOX));
        ram.regs.insert(GS_BASE, Bits::from_u64(Width::B64, NATIVE_GS_BASE));
        Self {
            ram,
            witness: Bits::from_u64(Width::B16, undefined_witness),
            writes: 0,
        }
    }

    fn difference(&self, native: &[u8], op: &Op, input: &[u8], next: u64) -> String {
        let undefined = op.undefined;
        let mut rax_mask = u64::MAX;
        let mut memory_start = 0;
        match op.input {
            Input::Scan(width) if op.asm.starts_with("bs") => {
                let source = word(input, if op.memory { MEM } else { 3 * 8 });
                if source & (u64::MAX >> (64 - width)) == 0 {
                    rax_mask = if width == 16 { !0xffff } else { 0 };
                }
            }
            Input::DoubleShift { width: 16, count, .. } if count & 31 > 16 => {
                if op.memory {
                    memory_start = 2;
                } else {
                    rax_mask = !0xffff;
                }
            }
            Input::Bswap16 => rax_mask = !0xffff,
            Input::Random | Input::Cl(_) | Input::Divide { .. } | Input::BitTest(_)
            | Input::Scan(_) | Input::Cmpxchg | Input::DoubleShift { .. }
            | Input::PackedCount(_) | Input::Pack(_) | Input::Pclmul | Input::Pmaddubsw | Input::Fp { .. } | Input::FpConvert(_)
            | Input::FpFromInt | Input::PackedConvert { .. } | Input::PackedFp { .. }
            | Input::String { .. } | Input::Scas { .. } | Input::Segment { .. }
            | Input::StackFlags { .. } | Input::Cmpxchg16b | Input::BmiIndex => {}
        }
        let mut diff = String::new();
        let mut check = |name: &str, got: &Bits, expected| {
            if *got != expected {
                write!(diff, " {name} lifter={got:?} native={expected:?};")
                    .expect("write to String");
            }
        };
        for (n, reg) in GPRS.iter().enumerate() {
            if n == 0 && rax_mask != u64::MAX {
                let got = self.ram.regs[&RegId(0)].low_u64();
                check(
                    reg,
                    &Bits::from_u64(Width::B64, got & rax_mask),
                    Bits::from_u64(Width::B64, word(native, 0) & rax_mask),
                );
                continue;
            }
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
        let expected = word(native, RFLAGS) & (STATUS | D) & !undefined;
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
        if self.ram.bytes[memory_start..] != native[MEM + memory_start..] {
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
        if let Event::ReadInput(UNDEFINED_RESULT, width) = e {
            return Ok(Some(Bits::from_u64(width, self.witness.low_u64())));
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
    let subnormal = |format: FpFormat, at| {
        let bits = word(bytes, at);
        bits & format.exp_mask() == 0 && bits & format.frac_mask() != 0
    };
    let source = if op.memory { MEM } else { XMM + 16 };
    if let Input::Fp { format, unary, same } = op.input {
        if same {
            subnormal(format, XMM + 15 * 16)
        } else {
            subnormal(format, source) || (!unary && subnormal(format, XMM))
        }
    } else if let Input::FpConvert(format) = op.input {
        subnormal(format, source)
    } else if let Input::PackedConvert { format: Some(format), lanes, at } = op.input {
        let lane_bytes = usize::from(format.width().bits() / 8);
        (0..lanes).any(|lane| subnormal(format, at + lane * lane_bytes))
    } else if let Input::PackedFp { format, unary, same } = op.input {
        let lanes = 128 / usize::from(format.width().bits());
        let lane_bytes = usize::from(format.width().bits() / 8);
        (0..lanes).any(|l| {
            if same {
                subnormal(format, XMM + 15 * 16 + l * lane_bytes)
            } else {
                subnormal(format, source + l * lane_bytes)
                    || (!unary && subnormal(format, XMM + l * lane_bytes))
            }
        })
    } else {
        false
    }
}

fn check_fault(dir: &Path, op: Op, input: &[u8], signal: i32, reason: TrapReason) -> Result<(), String> {
    let NativeBatch { code, lengths, .. } = compile_and_run(dir, &[op], input, Some(signal))?;
    let bytes = &code[..usize::from(lengths[0])];
    let lifted = X86.lift(Window {
        address: Address { context: LONG, pc: PC },
        bytes,
    })?;
    assert_eq!(lifted.len, bytes.len());
    let mut model = Model::new(&input[8..], 0);
    let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut model, 512)?;
    assert_eq!(exit, Exit::Trap(reason), "{bytes:02x?}");
    assert_eq!(model.writes, 0, "{bytes:02x?}");
    Ok(())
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
    for (m, signal, reason) in [
        ("int3", 5, arch_x86::BP), // SIGTRAP
        ("ud2", 4, arch_x86::UD), // SIGILL
        ("hlt", 11, arch_x86::GP), // SIGSEGV
    ] {
        check_fault(&scratch.0, op(m, "", 0), &[0; 8 + STATE], signal, reason)?;
    }
    for (m, operands) in [
        ("movaps", "xmm15, xmmword ptr [r15+1]"),
        ("movapd", "xmmword ptr [r15+1], xmm1"),
        ("movdqa", "xmmword ptr [r15+1], xmm1"),
        ("movntdq", "xmmword ptr [r15+1], xmm1"),
        ("movntps", "xmmword ptr [r15+1], xmm1"),
        ("movntpd", "xmmword ptr [r15+1], xmm1"),
        ("paddd", "xmm15, xmmword ptr [r15+1]"),
        ("andps", "xmm15, xmmword ptr [r15+1]"),
        ("addps", "xmm15, xmmword ptr [r15+1]"),
    ] {
        let mut input = [0; 8 + STATE];
        put(&mut input, 8 + 15 * 8, SANDBOX);
        check_fault(&scratch.0, op(m, operands, 0), &input, 11, arch_x86::GP)?;
    }
    if std::is_x86_feature_detected!("ssse3") {
        let mut input = [0; 8 + STATE];
        put(&mut input, 8 + 15 * 8, SANDBOX);
        check_fault(&scratch.0, op_fam("ssse3", "pmaddubsw", "xmm15, xmmword ptr [r15+1]", 0), &input, 11, arch_x86::GP)?;
    }
    if std::is_x86_feature_detected!("pclmulqdq") {
        let mut input = [0; 8 + STATE];
        put(&mut input, 8 + 15 * 8, SANDBOX);
        check_fault(&scratch.0, op_fam("pclmulqdq", "pclmulqdq", "xmm15, xmmword ptr [r15+1], 0", 0), &input, 11, arch_x86::GP)?;
    }
    if std::is_x86_feature_detected!("cmpxchg16b") {
        let mut input = [0; 8 + STATE];
        put(&mut input, 8 + 15 * 8, SANDBOX);
        check_fault(&scratch.0, op_fam("cx16", "cmpxchg16b", "xmmword ptr [r15+8]", 0), &input, 11, arch_x86::GP)?;
    }
    for (width, _, b, _, size) in REGS {
        for (m, signed) in [("div", false), ("idiv", true)] {
            for memory in [false, true] {
                let source = if memory { format!("{size} ptr [r15]") } else { b.into() };
                for overflow in [false, true] {
                    let mut input = [0; 8 + STATE];
                    put(&mut input, 8 + 15 * 8, SANDBOX);
                    if overflow {
                        put(&mut input, 8 + if memory { MEM } else { 3 * 8 }, 1);
                        if signed {
                            put(&mut input, 8, 1 << (width - 1));
                        } else if width == 8 {
                            put(&mut input, 8, 1 << 8);
                        } else {
                            put(&mut input, 8 + 2 * 8, 1);
                        }
                    }
                    check_fault(&scratch.0, op(m, &source, 0), &input, 8, arch_x86::DE)?;
                }
            }
        }
    }
    let NativeBatch {
        code,
        lengths,
        outputs,
    } = compile_and_run(&scratch.0, &ops, &inputs, None)?;
    assert_eq!(lengths.len(), ops.len());
    assert_eq!(code.len(), ops.len() * STUB);
    let analysis = assume_canonical_memory_and_control_targets().and_default_mxcsr();

    let lifted = lengths
        .iter()
        .enumerate()
        .map(|(id, &len)| {
            let bytes = &code[id * STUB..id * STUB + len as usize];
            let window = Window { address: Address { context: LONG, pc: PC }, bytes };
            let lossless = X86.lift(window)?;
            assert_eq!(lossless.len, bytes.len(), "{} {bytes:02x?}", ops[id].asm);
            let assumed = if matches!(ops[id].input, Input::PackedConvert { .. }) {
                let assumed = analysis.lift(window)?;
                assert_eq!(assumed.len, bytes.len(), "{} {bytes:02x?}", ops[id].asm);
                Some(assumed)
            } else {
                None
            };
            Ok((lossless, assumed))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let executables = lifted
        .iter()
        .map(|(lossless, assumed)| {
            Ok((
                Executable::new(&lossless.function)?,
                assumed.as_ref().map(|l| Executable::new(&l.function)).transpose()?,
            ))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut matched = 0;
    let mut family_stats: BTreeMap<&'static str, (usize, usize)> = BTreeMap::new();
    let mut unsupported = BTreeMap::new();
    let mut compared_subnormal = 0;
    let mut legacy_subnormal_guard = 0;
    let mut rounding = 0;
    let mut typed_subnormal = 0;
    let mut masks = BTreeMap::new();
    let mut mismatches = BTreeMap::new();
    let (input_cases, input_tail) = inputs.as_chunks::<{ STATE + 8 }>();
    let (output_cases, output_tail) = outputs.as_chunks::<STATE>();
    assert!(input_tail.is_empty() && output_tail.is_empty());
    assert_eq!(input_cases.len(), output_cases.len(), "snapshot count");
    let cases = input_cases.iter().zip(output_cases).enumerate().flat_map(|(n, (input, output))| {
        let id = word(input, 0) as usize;
        let (lossless, assumed) = &executables[id];
        [
            Some((n, id, &input[8..], output, "lossless", lossless)),
            assumed.as_ref().map(|exec| (n, id, &input[8..], output, "default MXCSR", exec)),
        ]
        .into_iter()
        .flatten()
    });
    for (n, id, input, output, view, executable) in cases {
        let op = &ops[id];
        let mut model = Model::new(input, (n as u64).wrapping_mul(0x9e37));
        let exit = executable.start(&[])?.run(&mut model, 512)?;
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
        } else if exit == expected_next && !op.unsupported {
            diff = model.difference(output, op, input, next);
            *masks.entry(op.undefined).or_insert(0) += 1;
            let ok = diff.is_empty();
            matched += usize::from(ok);
            let entry = family_stats.entry(op.family).or_default();
            if ok { entry.0 += 1; } else { entry.1 += 1; }
            compared_subnormal += usize::from(expected_subnormal);
        } else {
            family_stats.entry(op.family).or_default().1 += 1;
            rounding += usize::from(exit == Exit::Trap(TrapReason::FpRoundingMode));
            typed_subnormal += usize::from(exit == Exit::Trap(TrapReason::FpSubnormal));
            legacy_subnormal_guard += usize::from(
                expected_subnormal && exit == Exit::Trap(TrapReason::Unimplemented) && model.writes == 0,
            );
            write!(
                diff,
                " unexpected exit={exit:?} writes={} unsupported={} subnormal={expected_subnormal}",
                model.writes, op.unsupported
            )
            .expect("write to String");
        }
        if !diff.is_empty() {
            let key = op.asm.split_whitespace().next().expect("mnemonic");
            let (count, example) = mismatches.entry((key, view)).or_insert((0, String::new()));
            *count += 1;
            if example.is_empty() {
                write!(example, "case {n} ({view}) {} {:02x?} (rax={:#x}, rbx={:#x}, rcx={:#x}, xmm0={:#x}, xmm1={:#x}, xmm15={:#x}, RFLAGS={:#x}, MXCSR={:#x}, memory={:02x?}):{diff}",
                    op.asm, &code[id * STUB..id * STUB + lengths[id] as usize],
                    word(input, 0), word(input, 3 * 8), word(input, 8), word(input, XMM),
                    word(input, XMM + 16), word(input, XMM + 15 * 16),
                    word(input, RFLAGS), word(input, CSR), &input[MEM..]).expect("write to String");
            }
        }
    }
    eprintln!(
        "native x86 seed={SEED:#x}, stubs={}, native cases={}, matched model runs={matched}, subnormal inputs compared={compared_subnormal}, FpSubnormal={typed_subnormal}, legacy subnormal guard={legacy_subnormal_guard}, FpRoundingMode={rounding}, unsupported={}, mismatches={}",
        ops.len(),
        outputs.len() / STATE,
        unsupported.values().sum::<usize>(),
        mismatches.values().map(|(count, _)| count).sum::<usize>()
    );
    for (mask, count) in masks {
        eprintln!("  undefined RFLAGS mask {mask:#05x}: {count} cases");
    }
    eprintln!("  unsupported (mnemonic, memory)={unsupported:?}");
    eprintln!("  family stats (passed, failed)={family_stats:?}");
    eprintln!("  unavailable CPU features={unavailable:?}");
    assert!(mismatches.is_empty(), "{mismatches:#?}");
    assert!(matched >= 20_000, "only {matched} cases compared");
    assert!(compared_subnormal > 0);
    assert_eq!(legacy_subnormal_guard, 0);
    avx::run_avx_differential(&scratch.0)?;
    Ok(())
}
