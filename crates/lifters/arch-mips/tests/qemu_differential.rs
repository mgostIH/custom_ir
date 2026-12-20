//! Differential against QEMU's R4000 (MIPS III), using Linux N64 user mode.
//! N64 starts with FR=1; Linux user mode cannot write CP0.Status to exercise FR=0.
//! This oracle is not a VR4300: use the common domain of defined operations and
//! keep VR4300-specific behavior in host-independent architecture tests.

#[allow(dead_code)]
mod common;

use arch_common::registers::mips::{FCSR, FPR0, HI, LO, MIPS_FR1};
use common::run_observed_in_context;
use ir_core::ast::RegId;
use ir_eval::Exit;
use std::{
    fmt::Write as _,
    fs, io,
    path::PathBuf,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};

const AS: &str = "mips64-linux-gnu-as";
const LD: &str = "mips64-linux-gnu-ld";
const QEMU: &str = "qemu-mips64";
const F2: RegId = RegId(FPR0.0 + 2);
const F3: RegId = RegId(FPR0.0 + 3);
const F4: RegId = RegId(FPR0.0 + 4);
const REGS: [RegId; 9] = [RegId(8), RegId(9), RegId(10), HI, LO, F2, F3, F4, FCSR];
const NAMES: [&str; 9] = ["$8", "$9", "$10", "HI", "LO", "$f2", "$f3", "$f4", "FCSR"];
const FPR_RESULT: usize = 7;
const FCSR_INDEX: usize = 8;
const DUMP_BYTES: usize = REGS.len() * 8;
const CONDITION: u64 = 1 << 23;
const SEEDED_CAUSE: u64 = 1 << 14;
const INITIAL: [u64; REGS.len()] = [
    0,
    0,
    0x0102_0304_0506_0708,
    0x0123_4567_89ab_cdef,
    0xfedc_ba98_7654_3210,
    0x1122_3344_3f80_0000,
    0x5566_7788_4000_0000,
    0x99aa_bbcc_8bad_f00d,
    CONDITION | SEEDED_CAUSE | (1 << 6), // A preexisting condition, cause and sticky flag.
];

struct Case {
    code: Vec<String>,
    initial: [u64; REGS.len()],
    mask: [u64; REGS.len()],
}

impl Case {
    fn new(instruction: impl Into<String>) -> Self {
        Self {
            code: vec![instruction.into()],
            initial: INITIAL,
            mask: [u64::MAX; REGS.len()],
        }
    }

    fn integer(mnemonic: &str, operands: &str, a: u64, b: u64) -> Self {
        let mut case = Self::new(format!("{mnemonic} {operands}"));
        case.initial[..2].copy_from_slice(&[a, b]);
        case
    }

    fn float(instruction: String, a: u64, b: u64, word_result: bool) -> Self {
        let mut case = Self::new(instruction);
        case.initial[5..7].copy_from_slice(&[a, b]);
        if word_result {
            // QEMU's R4000 preserves the destination high word, whereas VR4300
            // clears it for computational word results and copies the source
            // high word for MOV.S. MTC1/DMTC1 are compared without this mask.
            case.mask[FPR_RESULT] = u64::from(u32::MAX);
        }
        case
    }
}

fn integer_cases() -> Vec<Case> {
    const NEG_WORD: u64 = 0xffff_ffff_8123_4567;
    const NEG_DWORD: u64 = 0xf123_4567_89ab_cdef;
    let mut cases = Vec::new();
    for (mnemonic, a, b) in [
        ("add", NEG_WORD, 0x1234),
        ("addu", 0x7fff_ffff, 1),
        ("sub", 0, 0x1234),
        ("subu", 0xffff_ffff_8000_0000, 1),
        ("and", NEG_DWORD, 0xaaff_aa55_dead_beef),
        ("or", NEG_DWORD, 0xaaff_aa55_dead_beef),
        ("xor", NEG_DWORD, 0xaaff_aa55_dead_beef),
        ("nor", NEG_DWORD, 0xaaff_aa55_dead_beef),
        ("dadd", NEG_DWORD, 0x9999_9999),
        ("daddu", i64::MAX as u64, 1),
        ("dsub", NEG_DWORD, 0x9999_9999),
        ("dsubu", i64::MIN as u64, 1),
        ("slt", NEG_DWORD, 1),
        ("sltu", NEG_DWORD, 1),
        ("slt", 0x1_0000_0000, 1),
        ("sltu", 1, 0x1_0000_0000),
    ] {
        cases.push(Case::integer(mnemonic, "$10,$8,$9", a, b));
    }
    for (mnemonic, a, imm) in [
        ("addi", NEG_WORD, -7),
        ("addiu", 0x7fff_ffff, 1),
        ("daddi", NEG_DWORD, -7),
        ("daddiu", i64::MAX as u64, 1),
        ("slti", NEG_DWORD, -1),
        ("sltiu", 0x1_0000_0000, -1),
        ("sltiu", u64::MAX, -1),
        ("ori", NEG_DWORD, 0x8001),
        ("andi", u64::MAX, 0x8001),
        ("xori", u64::MAX, 0x8001),
    ] {
        cases.push(Case::integer(mnemonic, &format!("$10,$8,{imm}"), a, 0));
    }
    let mut load_constant = Case::new("lui $10,0xdead");
    load_constant.code.push("ori $10,$10,0xbeef".into());
    cases.push(load_constant);
    for imm in [0x7fff, 0x8000, 0xffff] {
        cases.push(Case::new(format!("lui $10,{imm}")));
    }
    for mnemonic in [
        "sll", "srl", "sra", "dsll", "dsrl", "dsra", "dsll32", "dsrl32", "dsra32",
    ] {
        let a = if mnemonic.starts_with('d') {
            NEG_DWORD
        } else {
            NEG_WORD
        };
        for count in [0, 3, 31] {
            cases.push(Case::integer(mnemonic, &format!("$10,$8,{count}"), a, 0));
        }
    }
    for mnemonic in ["sllv", "srlv", "srav", "dsllv", "dsrlv", "dsrav"] {
        let a = if mnemonic.starts_with('d') {
            NEG_DWORD
        } else {
            NEG_WORD
        };
        cases.push(Case::integer(mnemonic, "$10,$8,$9", a, 100));
    }
    for (mnemonic, a, b) in [
        ("mult", NEG_WORD, 0x1234_5678),
        ("multu", NEG_WORD, NEG_WORD),
        ("div", NEG_WORD, 7),
        ("div", 0x7fff_ffff, -7i64 as u64),
        ("divu", NEG_WORD, 1),
        ("divu", NEG_WORD, 0xffff_ffff_ffff_ffff),
        ("dmult", NEG_DWORD, 0xfedc_ba98_7654_3210),
        ("dmultu", NEG_DWORD, 0xfedc_ba98_7654_3210),
        ("ddiv", NEG_DWORD, 0x1_0000_0001),
        ("ddiv", 0x1234_5678_9abc_def0, -1234i64 as u64),
        ("ddivu", NEG_DWORD, 0x1_0000_0001),
        ("ddivu", NEG_DWORD, 1),
    ] {
        // GNU as needs an explicit zero destination for the raw divide, not
        // the pseudo-op with zero/overflow checks. Exceptional divisors are
        // architecturally unpredictable and the lifter models them as inputs.
        let operands = if mnemonic.contains("div") {
            "$0,$8,$9"
        } else {
            "$8,$9"
        };
        cases.push(Case::integer(mnemonic, operands, a, b));
    }
    cases
}

fn single(n: f32) -> u64 {
    0x1122_3344_0000_0000 | u64::from(n.to_bits())
}

fn float_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    for (suffix, a, b, neg, zero, qnan, snan) in [
        (
            "s",
            single(7.5),
            single(2.0),
            single(-2.5),
            single(-0.0),
            single(f32::from_bits(0x7fbf_ffff)),
            single(f32::from_bits(0x7fc0_0001)),
        ),
        (
            "d",
            7.5f64.to_bits(),
            2.0f64.to_bits(),
            (-2.5f64).to_bits(),
            (-0.0f64).to_bits(),
            0x7ff7_ffff_ffff_ffff,
            0x7ff8_0000_0000_0001,
        ),
    ] {
        let word = suffix == "s";
        let largest = if word {
            single(f32::MAX)
        } else {
            f64::MAX.to_bits()
        };
        let tiny = if word {
            single(-f32::MIN_POSITIVE)
        } else {
            (-f64::MIN_POSITIVE).to_bits()
        };
        for rm in 0..4 {
            for (mnemonic, lhs, rhs) in [
                ("add", a, tiny), // Inexact sums with a large exponent gap.
                ("sub", a, a),    // The sign of an exact zero depends on RM.
                ("mul", largest, b),
                ("div", a, neg),
            ] {
                let mut case =
                    Case::float(format!("{mnemonic}.{suffix} $f4,$f2,$f3"), lhs, rhs, word);
                case.initial[FCSR_INDEX] |= rm;
                cases.push(case);
            }
        }
        for mnemonic in ["add", "sub", "mul", "div"] {
            for (lhs, rhs) in [(a, b), (neg, a), (zero, b)] {
                cases.push(Case::float(
                    format!("{mnemonic}.{suffix} $f4,$f2,$f3"),
                    lhs,
                    rhs,
                    word,
                ));
            }
        }
        cases.push(Case::float(
            format!("div.{suffix} $f4,$f2,$f3"),
            a,
            zero,
            word,
        ));
        cases.push(Case::float(
            format!("div.{suffix} $f4,$f2,$f3"),
            zero,
            zero,
            word,
        ));
        for mnemonic in ["sqrt", "abs", "neg", "mov"] {
            for lhs in [a, neg, zero] {
                let mut case = Case::float(format!("{mnemonic}.{suffix} $f4,$f2"), lhs, b, word);
                if matches!(mnemonic, "abs" | "neg") {
                    // QEMU treats these as bit operations and leaves stale Cause
                    // bits. On VR4300 they are arithmetic operations. Ignore only
                    // the one preexisting Cause bit, not newly introduced flags
                    // or any changes to C, Enables, Flags or RM.
                    case.mask[FCSR_INDEX] &= !SEEDED_CAUSE;
                }
                cases.push(case);
            }
        }
        for dst in ["w", "l"] {
            for mnemonic in ["trunc", "round", "ceil", "floor"] {
                for lhs in [a, neg] {
                    let mut case = Case::float(
                        format!("{mnemonic}.{dst}.{suffix} $f4,$f2"),
                        lhs,
                        b,
                        dst == "w",
                    );
                    // Fixed-rounding opcodes must ignore (but preserve) FCSR.RM.
                    case.initial[FCSR_INDEX] |= if mnemonic == "floor" { 2 } else { 3 };
                    cases.push(case);
                }
            }
            for rm in 0..4 {
                for lhs in [a, neg] {
                    let mut case =
                        Case::float(format!("cvt.{dst}.{suffix} $f4,$f2"), lhs, b, dst == "w");
                    case.initial[FCSR_INDEX] |= rm;
                    cases.push(case);
                }
            }
        }
        let positive_zero = if word { single(0.0) } else { 0 };
        for cond in [
            "f", "un", "eq", "ueq", "olt", "ult", "ole", "ule", "sf", "ngle", "seq", "ngl", "lt",
            "nge", "le", "ngt",
        ] {
            for (i, (lhs, rhs)) in [
                (a, b),
                (b, a),
                (b, b),
                (qnan, a),
                (b, snan),
                (positive_zero, zero),
                (positive_zero, zero | 1), // Negative subnormal is valid for compares.
            ]
            .into_iter()
            .enumerate()
            {
                for branch in ["bc1t", "bc1f"] {
                    let mut case =
                        Case::float(format!("c.{cond}.{suffix} $f2,$f3"), lhs, rhs, false);
                    // Start C both set and clear across the cases. Seed no
                    // sticky V so quiet vs. signaling compares test it too.
                    case.initial[FCSR_INDEX] = if i % 2 == 0 { CONDITION } else { 0 };
                    case.code.extend([
                        format!("{branch} 2f"),
                        "daddiu $10,$10,1".into(), // delay slot
                        "daddiu $10,$10,2".into(), // fallthrough only
                    ]);
                    cases.push(case);
                }
            }
        }
    }
    // Keep conversion operands in the common domain: QEMU permits CVT.L.D
    // of 2^53 and writes an integer with V set for out-of-range CVT.W.D,
    // whereas VR4300 raises Cause.E in both cases. Also exclude arithmetic
    // on NaN operands or denormals and results subject to VR4300's FS rules.
    for (mnemonic, lhs, rm) in [
        ("cvt.w.d", (-2147483648f64).to_bits(), 0),
        ("cvt.w.d", 2147483647.6f64.to_bits(), 3),
        ("cvt.l.d", ((-(1_i64 << 53) + 1) as f64).to_bits(), 0),
    ] {
        let mut case = Case::float(
            format!("{mnemonic} $f4,$f2"),
            lhs,
            INITIAL[6],
            mnemonic == "cvt.w.d",
        );
        case.initial[FCSR_INDEX] |= rm;
        cases.push(case);
    }
    for rm in 0..4 {
        for (mnemonic, a, word) in [
            ("cvt.s.d", 1.000_000_06f64.to_bits(), true),
            ("cvt.d.s", single(-1.25), false),
            ("cvt.s.w", 0x1234_5678_feef_fffd, true),
            ("cvt.d.w", 0x1234_5678_feef_fffd, false),
            ("cvt.s.l", (-0x10_0000_0000_0003i64) as u64, true),
            ("cvt.d.l", 0x20_0000_0000_0003, false),
        ] {
            let mut case = Case::float(format!("{mnemonic} $f4,$f2"), a, INITIAL[6], word);
            case.initial[FCSR_INDEX] |= rm;
            cases.push(case);
        }
    }
    for instruction in [
        "mfc1 $10,$f4",
        "mfc1 $10,$f3",
        "dmfc1 $10,$f4",
        "dmfc1 $10,$f3",
        "mtc1 $8,$f4",
        "mtc1 $8,$f3",
        "dmtc1 $8,$f4",
        "dmtc1 $8,$f3",
    ] {
        let mut case = Case::new(instruction);
        case.initial[0] = 0xa5a5_5a5a_f001_2345;
        case.initial[6] |= 1 << 31;
        cases.push(case);
    }
    cases
}

fn assembly(cases: &[Case]) -> String {
    // Write the register record and the assembled instruction bytes for each
    // case to stdout; the literals and syscalls are never fed to the lifter.
    let mut asm = String::from(".set noreorder\n.text\n.globl _start\n_start:\n");
    for case in cases {
        let [a, b, rd, hi, lo, fs, ft, fd, fcsr] = case.initial;
        let code = case.code.join("\n ");
        write!(
            asm,
            "
 dli $8,{a:#x}
 dli $9,{b:#x}
 dli $10,{rd:#x}
 dli $11,{hi:#x}
 mthi $11
 dli $11,{lo:#x}
 mtlo $11
 dli $11,{fs:#x}
 dmtc1 $11,$f2
 dli $11,{ft:#x}
 dmtc1 $11,$f3
 dli $11,{fd:#x}
 dmtc1 $11,$f4
 dli $11,{fcsr:#x}
 ctc1 $11,$31
 nop
 .set nomacro
1:
 {code}
2:
 .set macro
 dla $5,dump
 sd $8,0($5)
 sd $9,8($5)
 sd $10,16($5)
 mfhi $11
 sd $11,24($5)
 mflo $11
 sd $11,32($5)
 dmfc1 $11,$f2
 sd $11,40($5)
 dmfc1 $11,$f3
 sd $11,48($5)
 dmfc1 $11,$f4
 sd $11,56($5)
 cfc1 $11,$31
 sd $11,64($5)
 ori $4,$0,1
 ori $6,$0,{DUMP_BYTES}
 ori $2,$0,5001
 syscall
 ori $4,$0,1
 dla $5,1b
 ori $6,$0,2b-1b
 ori $2,$0,5001
 syscall
"
        )
        .expect("writing assembly to a String");
    }
    write!(
        asm,
        "or $4,$0,$0\nori $2,$0,5058\nsyscall\n.data\n.balign 8\ndump: .space {DUMP_BYTES}\n"
    )
    .expect("writing assembly to a String");
    asm
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> io::Result<Self> {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("clock after epoch");
        let path = std::env::temp_dir().join(format!(
            "arch-mips-qemu-{}-{}",
            std::process::id(),
            nonce.as_nanos()
        ));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn execute(command: &mut Command) -> Output {
    let out = command
        .output()
        .unwrap_or_else(|err| panic!("{command:?}: {err}"));
    assert!(
        out.status.success(),
        "{command:?} exited {} after {} stdout bytes:\n{}",
        out.status,
        out.stdout.len(),
        String::from_utf8_lossy(&out.stderr)
    );
    out
}

fn run_lifted(mut state: [u64; REGS.len()], words: &[u32]) -> Result<[u64; REGS.len()], String> {
    const START: u64 = 0x1000; // common::run_observed_in_context's bundle address
    // The snippets use only relative branches, so each bundle can be rebased
    // to START. Advance by its actual successor, not its decoded length.
    let mut ip = 0;
    while ip < words.len() {
        let inputs = std::array::from_fn::<_, { REGS.len() }, _>(|i| (REGS[i].0, state[i]));
        let (exit, ram) = run_observed_in_context(MIPS_FR1, &words[ip..], &inputs, &[], |_| {})?;
        let Exit::IndirectJump(next) = exit else {
            return Err(format!("unexpected exit at instruction {ip}: {exit:?}"));
        };
        if next.pc <= START || !next.pc.is_multiple_of(4) || next.context != MIPS_FR1 {
            return Err(format!(
                "unexpected successor at instruction {ip}: {next:?}"
            ));
        }
        ip += ((next.pc - START) / 4) as usize;
        if ip > words.len() {
            return Err(format!("jump past snippet end to instruction {ip}"));
        }
        state = REGS.map(|r| ram.regs[&r].low_u64());
    }
    Ok(state)
}

#[test]
fn vr4300_abs_neg_clear_stale_cause() -> Result<(), String> {
    // NEC §17.5 models ABS/NEG as arithmetic; n64-systemtest's COP1
    // probes demonstrate that only MOV preserves Cause. Do not copy
    // the QEMU R4000 behavior masked in the differential.
    for (fmt, source, result) in [
        (16, single(-2.5), u64::from(2.5f32.to_bits())),
        (17, (-2.5f64).to_bits(), 2.5f64.to_bits()),
    ] {
        for fun in [5, 7] {
            let word = (0x11 << 26) | (fmt << 21) | (2 << 11) | (4 << 6) | fun;
            let mut initial = INITIAL;
            initial[5] = source;
            let state = run_lifted(initial, &[word])?;
            assert_eq!(
                state[FCSR_INDEX],
                INITIAL[FCSR_INDEX] & !SEEDED_CAUSE,
                "{word:#x}"
            );
            assert_eq!(state[FPR_RESULT], result, "{word:#x}");
        }
    }
    Ok(())
}

#[test]
fn vr4300_invalid_word_conversion_uses_cause_e() -> Result<(), String> {
    use ir_core::ast::TrapReason;

    // With V masked, QEMU writes a clipped result and sets V; VR4300 must
    // take the unimplemented-operation FPE and preserve the destination.
    for (fun, source) in [(0x24, 2147483648f64), (0x0d, f64::INFINITY)] {
        let word = (0x11 << 26) | (17 << 21) | (2 << 11) | (4 << 6) | fun;
        let status = CONDITION | SEEDED_CAUSE | 4;
        let (exit, ram) = run_observed_in_context(
            MIPS_FR1,
            &[word],
            &[
                (F2.0, source.to_bits()),
                (F4.0, INITIAL[FPR_RESULT]),
                (FCSR.0, status),
            ],
            &[],
            |_| {},
        )?;
        assert_eq!(exit, Exit::Trap(TrapReason::Arch(15)), "{word:#x}");
        assert_eq!(
            ram.regs[&FCSR].low_u64(),
            (status & !SEEDED_CAUSE) | (1 << 17),
            "{word:#x}"
        );
        assert_eq!(ram.regs[&F4].low_u64(), INITIAL[FPR_RESULT], "{word:#x}");
    }
    Ok(())
}

#[test]
#[ignore = "requires GNU MIPS64 binutils and qemu-mips64 with the R4000 CPU"]
fn qemu_mips64_differential() -> io::Result<()> {
    let mut missing = Vec::new();
    for program in [AS, LD, QEMU] {
        match Command::new(program).arg("--version").output() {
            Err(err) if err.kind() == io::ErrorKind::NotFound => missing.push(program),
            Err(err) => return Err(err),
            Ok(out) => assert!(out.status.success(), "{program} --version failed"),
        }
    }
    if !missing.is_empty() {
        eprintln!("skipping MIPS differential: missing {}", missing.join(", "));
        return Ok(());
    }

    let mut cases = integer_cases();
    let integer_count = cases.len();
    cases.extend(float_cases());
    let temp = TempDir::new()?;
    fs::write(temp.0.join("cases.s"), assembly(&cases))?;
    execute(Command::new(AS).current_dir(&temp.0).args([
        "-EB",
        "-64",
        "-mips3",
        "--fatal-warnings",
        "-o",
        "cases.o",
        "cases.s",
    ]));
    execute(Command::new(LD).current_dir(&temp.0).args([
        "-EB",
        "-m",
        "elf64btsmip",
        "-static",
        "-e",
        "_start",
        "-o",
        "cases",
        "cases.o",
    ]));
    let oracle = execute(
        Command::new(QEMU)
            .current_dir(&temp.0)
            .args(["-cpu", "R4000", "./cases"]),
    );
    let expected_len = cases
        .iter()
        .map(|case| DUMP_BYTES + 4 * case.code.len())
        .sum::<usize>();
    assert_eq!(oracle.stdout.len(), expected_len, "QEMU dump length");

    let mut bytes = oracle.stdout.as_slice();
    let mut mismatches = 0;
    for case in &cases {
        let (regs, rest) = bytes.split_at(DUMP_BYTES);
        let (code, rest) = rest.split_at(4 * case.code.len());
        bytes = rest;
        let words: Vec<_> = code
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_be_bytes)
            .collect();
        let lifted = match run_lifted(case.initial, &words) {
            Ok(state) => state,
            Err(err) => {
                mismatches += 1;
                eprintln!(
                    "{:?}, initial {:x?}, words {words:x?}: {err}",
                    case.code, case.initial
                );
                continue;
            }
        };
        let mut case_mismatch = false;
        for (i, word) in regs.as_chunks::<8>().0.iter().copied().enumerate() {
            let expected = u64::from_be_bytes(word);
            if (expected ^ lifted[i]) & case.mask[i] != 0 {
                case_mismatch = true;
                eprintln!(
                    "{:?}, initial {:x?}, words {words:x?}, {}: qemu {expected:#018x}, lifted {:#018x}, mask {:#018x}",
                    case.code, case.initial, NAMES[i], lifted[i], case.mask[i]
                );
            }
        }
        mismatches += usize::from(case_mismatch);
    }
    let fpr_masked = cases
        .iter()
        .filter(|case| case.mask[FPR_RESULT] != u64::MAX)
        .count();
    let fcsr_masked = cases
        .iter()
        .filter(|case| case.mask[FCSR_INDEX] != u64::MAX)
        .count();
    eprintln!(
        "QEMU R4000 FR=1: {} cases ({integer_count} integer, {} COP1; {fpr_masked} FPR upper-word masks, {fcsr_masked} FCSR cause masks), {mismatches} mismatches",
        cases.len(),
        cases.len() - integer_count
    );
    assert_eq!(mismatches, 0);
    Ok(())
}
