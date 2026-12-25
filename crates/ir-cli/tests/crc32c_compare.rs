//! Wave 1 integration test: lifted x86 SSE4.2 `CRC32C` (`0x82f6_3b78`) compared
//! against an independent GF(2) linear bit-map reference via `custom-ir compare`
//! (the relational SMT path, not AIG or DRAT) and zero-gate `ir_sat::compare`.

use std::{
    collections::BTreeSet,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
    time::Instant,
};

use arch_common::{Lifter, Window, registers::x86::LONG};
use ir_core::{
    ast::{
        Binary, Binding, Block, Bits, Function, Inst, Op, Operand, RegId, Term, ValueId, Width,
    },
    provenance::Address,
};
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::RamLimits,
};

const CRC32C_POLY: u32 = 0x82f6_3b78;
const WRONG_POLY: u32 = 0xedb8_8320;
const REG_RAX: RegId = RegId(0);
const REG_RSI: RegId = RegId(6);

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_custom-ir")
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("custom_ir_crc32c_{tag}_{}_{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Lift one register-form x86 `crc32` instruction verbatim and replace only the
/// final fallthrough `IndirectJump` terminator with `Term::Ret`.
fn lift_crc32(name: &str, bytes: &[u8]) -> Function {
    let lifted = arch_x86::X86
        .lift(Window {
            address: Address { context: LONG, pc: 0x401000 },
            bytes,
        })
        .expect("lift x86 crc32");
    assert_eq!(lifted.len, bytes.len(), "{name}: decoded length mismatch");
    let mut func = lifted.function;
    func.name = name.into();
    func.params.clear();
    func.returns.clear();
    assert_eq!(func.blocks.len(), 1, "{name}: expected single straight-line block");
    let block = &mut func.blocks[0];
    assert!(matches!(block.term, Term::IndirectJump { .. }), "{name}: unexpected terminator {:?}", block.term);
    block.term = Term::Return(vec![]);
    ir_core::verify::verify(&func).expect("verified lifted crc32 IR");
    func
}

/// Independent scalar bit-by-bit reflected CRC step.
fn crc_step(mut acc: u32, src: u64, src_bytes: u32, poly: u32) -> u32 {
    for byte_idx in 0..src_bytes {
        let byte = ((src >> (byte_idx * 8)) & 0xff) as u32;
        acc ^= byte;
        for _ in 0..8 {
            if acc & 1 != 0 {
                acc = (acc >> 1) ^ poly;
            } else {
                acc >>= 1;
            }
        }
    }
    acc
}

/// Construct an independent GF(2) linear bit-map reference IR function from
/// basis evaluations of `crc_step` (structurally distinct from the 8-step/byte
/// `select` loop emitted by `arch-x86`).
fn build_linear_ref(name: &str, src_bytes: u32, poly: u32) -> Function {
    let src_bits = src_bytes * 8;
    let zero_const = crc_step(0, 0, src_bytes, poly);
    let mut acc_masks = [0u32; 32];
    let mut src_masks = [0u64; 32];
    for bit in 0..32u32 {
        let diff = crc_step(1u32 << bit, 0, src_bytes, poly) ^ zero_const;
        for (out_bit, slot) in acc_masks.iter_mut().enumerate() {
            if (diff >> out_bit) & 1 != 0 {
                *slot |= 1u32 << bit;
            }
        }
    }
    for bit in 0..src_bits {
        let diff = crc_step(0, 1u64 << bit, src_bytes, poly) ^ zero_const;
        for (out_bit, slot) in src_masks.iter_mut().enumerate() {
            if (diff >> out_bit) & 1 != 0 {
                *slot |= 1u64 << bit;
            }
        }
    }

    let mut insts = Vec::new();
    let mut next_val = 0u32;
    let mut push_inst = |ty: Option<Width>, op: Op, args: Vec<Operand>| -> Option<Operand> {
        let results = ty
            .map(|width| {
                let id = ValueId(next_val);
                next_val += 1;
                Binding { id, width }
            })
            .into_iter()
            .collect::<Vec<_>>();
        let out = results.first().map(|b| Operand::Value(b.id));
        insts.push(Inst { results, op, args });
        out
    };

    let rax = push_inst(Some(Width::B64), Op::ReadReg(REG_RAX, Width::B64), vec![]).expect("rax");
    let rsi = push_inst(Some(Width::B64), Op::ReadReg(REG_RSI, Width::B64), vec![]).expect("rsi");

    let mut acc_bits = Vec::with_capacity(32);
    for bit in 0..32u16 {
        acc_bits.push(push_inst(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rax.clone()]).expect("acc bit"));
    }
    let mut src_bit_vals = Vec::with_capacity(src_bits as usize);
    for bit in 0..(src_bits as u16) {
        src_bit_vals.push(push_inst(Some(Width::B1), Op::Extract { width: Width::B1, lo: bit }, vec![rsi.clone()]).expect("src bit"));
    }

    let mut out_bits = Vec::with_capacity(32);
    for out_bit in 0..32usize {
        let mut expr: Option<Operand> = None;
        if (zero_const >> out_bit) & 1 != 0 {
            expr = Some(Operand::Imm(Bits::from_u64(Width::B1, 1)));
        }
        let mut xor_in = |bit_op: Operand| {
            expr = match expr.take() {
                None => Some(bit_op),
                Some(prev) => push_inst(Some(Width::B1), Op::Binary(Binary::Xor), vec![prev, bit_op]),
            };
        };
        for (bit, acc_op) in acc_bits.iter().enumerate() {
            if (acc_masks[out_bit] >> bit) & 1 != 0 {
                xor_in(acc_op.clone());
            }
        }
        for (bit, src_op) in src_bit_vals.iter().enumerate() {
            if (src_masks[out_bit] >> bit) & 1 != 0 {
                xor_in(src_op.clone());
            }
        }
        out_bits.push(expr.unwrap_or_else(|| Operand::Imm(Bits::from_u64(Width::B1, 0))));
    }

    // Concatenate MSB..LSB into a 32-bit value, then zero-extend to 64-bit rax.
    let mut packed = out_bits[31].clone();
    for out_bit in (0..31).rev() {
        packed = push_inst(Some(Width::new(32 - out_bit as u16).expect("w")), Op::Concat, vec![packed, out_bits[out_bit].clone()])
            .expect("concat");
    }
    let out64 = push_inst(Some(Width::B64), Op::ZExt(Width::B64), vec![packed]).expect("zext");
    let _ = push_inst(None, Op::WriteReg(REG_RAX, Width::B64), vec![out64]);

    let func = Function {
        name: name.into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts,
            term: Term::Return(vec![]),
        }],
    };
    ir_core::verify::verify(&func).expect("verified reference crc32 IR");
    func
}

fn run_cli_compare(left: &Function, right: &Function, tag: &str) -> (i32, serde_json::Value, std::time::Duration) {
    let dir = TempDir::new(tag);
    let left_path = dir.0.join("left.ir");
    let right_path = dir.0.join("right.ir");
    fs::write(&left_path, left.to_string()).expect("write left.ir");
    fs::write(&right_path, right.to_string()).expect("write right.ir");
    let start = Instant::now();
    let output = Command::new(bin())
        .args([
            "compare",
            "--left-ir",
            left_path.to_str().expect("left path"),
            "--right-ir",
            right_path.to_str().expect("right path"),
            "--register",
            "reg0",
            "--format",
            "json",
        ])
        .output()
        .expect("run custom-ir compare");
    let elapsed = start.elapsed();
    let code = output.status.code().unwrap_or(-1);
    let json: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!("invalid JSON ({e}) stderr={}", String::from_utf8_lossy(&output.stderr))
    });
    (code, json, elapsed)
}

#[test]
fn lifted_x86_crc32c_compare_and_wrong_poly_negative_control() {
    let cases = [
        ("crc32_r32_r8", &[0xf2u8, 0x40, 0x0f, 0x38, 0xf0, 0xc6][..], 1u32), // crc32 eax, sil
        ("crc32_r32_r32", &[0xf2u8, 0x0f, 0x38, 0xf1, 0xc6][..], 4u32),      // crc32 eax, esi
        ("crc32_r64_r64", &[0xf2u8, 0x48, 0x0f, 0x38, 0xf1, 0xc6][..], 8u32), // crc32 rax, rsi
    ];

    let contract = Contract {
        registers: BTreeSet::from([REG_RAX]),
        observe: Observe::Return,
        ..Contract::default()
    };

    for (name, bytes, src_bytes) in cases {
        let lifted = lift_crc32(name, bytes);
        let reference = build_linear_ref(&format!("{name}_ref"), src_bytes, CRC32C_POLY);

        // Zero-gate SMT proof check via ir_sat::compare.
        let t0 = Instant::now();
        let zero_gate = compare::compare(
            &lifted,
            &reference,
            &contract,
            RamLimits { max_gates: 0, ..RamLimits::default() },
        );
        let zero_elapsed = t0.elapsed();

        // Full end-to-end CLI compare (SMT path).
        let (code, report, cli_elapsed) = run_cli_compare(&lifted, &reference, name);
        eprintln!(
            "[crc32c_compare] {name}: zero_gate={zero_gate:?} ({zero_elapsed:?}) cli_code={code} verdict={} ({cli_elapsed:?})",
            report["verdict"],
        );
        assert!(matches!(zero_gate, Verdict::Equivalent(_)), "{name}: expected Equivalent at 0 gates, got {zero_gate:?}");
        assert_eq!(code, 0, "{name}: CLI compare report={report}");
        assert_eq!(report["verdict"], "Equivalent", "{name}: report={report}");
        assert_eq!(report["proof"]["method"], "complete_paths", "{name}: report={report}");
    }

    // Wrong-polynomial negative control (IEEE CRC32 0xedb8_8320 vs CRC32C 0x82f6_3b78).
    let lifted = lift_crc32("crc32_r32_r8", &[0xf2, 0x40, 0x0f, 0x38, 0xf0, 0xc6]);
    let wrong_ref = build_linear_ref("crc32_r32_r8_wrong", 1, WRONG_POLY);
    let (code, report, elapsed) = run_cli_compare(&lifted, &wrong_ref, "wrong_poly");
    eprintln!("[crc32c_compare] wrong_poly: cli_code={code} verdict={} ({elapsed:?})", report["verdict"]);
    assert_eq!(code, 1, "wrong_poly report={report}");
    assert_eq!(report["verdict"], "Divergent", "wrong_poly report={report}");
    assert_eq!(report["counterexample_kind"], "ReplayedCounterexample", "wrong_poly report={report}");
}
