//! Round 83B integration test: lifted x86 `PCLMULQDQ` and `(V)PMADDUBSW`
//! compared against independent references via zero-gate `ir_sat::compare`
//! (both constant-key operand positions for `PCLMULQDQ`) and end-to-end
//! `compare_ir` SDK verification, plus negative controls.

use std::{
    collections::{BTreeSet, HashMap},
    time::Instant,
};

use arch_common::{Lifter, Window, registers::x86::LONG};
use ir_core::{
    ast::{Binary, Binding, Bits, Block, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::Address,
};
use ir_sat::{
    compare::{self, Contract, Observe, Proof, Verdict},
    equiv::RamLimits,
};

const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");
const REG_XMM0: RegId = RegId(32);
const REG_XMM1: RegId = RegId(33);
const REG_XMM2: RegId = RegId(34);
const REG_YMM0H: RegId = RegId(48);
const REG_YMM1H: RegId = RegId(49);
const REG_YMM2H: RegId = RegId(50);

// Realistic CRC64-style constant with bit 63 set, paired with a distinct high qword
// so wrong imm8 selector checks immediately diverge.
const KEY_LO: u64 = 0x82f6_3b78_0000_0001;
const KEY_HI: u64 = 0x0001_5444_2bd4_a5a5;
const KEY_PAIR: u128 = (KEY_LO as u128) | ((KEY_HI as u128) << 64);
const ALL_ONES_PAIR: u128 = u128::MAX;

struct IrBuilder {
    next_val: u32,
    insts: Vec<Inst>,
}

impl IrBuilder {
    fn new() -> Self {
        Self {
            next_val: 0,
            insts: Vec::new(),
        }
    }

    fn val(&mut self, width: Width) -> Binding {
        let id = ValueId(self.next_val);
        self.next_val += 1;
        Binding { id, width }
    }

    fn emit(&mut self, width: Option<Width>, op: Op, args: Vec<Operand>) -> Option<Operand> {
        let results: Vec<Binding> = width.map(|w| self.val(w)).into_iter().collect();
        let out = results.first().map(|b| Operand::Value(b.id));
        self.insts.push(Inst { results, op, args });
        out
    }

    fn splice_x86(&mut self, bytes: &[u8]) {
        let lifted = arch_x86::X86
            .lift(Window {
                address: Address {
                    context: LONG,
                    pc: 0x401000,
                },
                bytes,
            })
            .expect("lift x86 instruction");
        assert_eq!(
            lifted.len,
            bytes.len(),
            "decoded length mismatch for {bytes:02x?}"
        );
        assert_eq!(
            lifted.function.blocks.len(),
            1,
            "expected single straight-line block"
        );
        let block = &lifted.function.blocks[0];
        assert!(
            matches!(block.term, Term::IndirectJump { .. }),
            "unexpected terminator {:?}",
            block.term
        );
        let mut remap = HashMap::<ValueId, ValueId>::new();
        for inst in &block.insts {
            // Drop only RIP update so both sides terminate cleanly at Term::Return.
            if let Op::WriteReg(reg, _) = inst.op
                && reg == arch_common::registers::x86::RIP
            {
                continue;
            }
            let args = inst
                .args
                .iter()
                .map(|a| match a {
                    Operand::Value(id) => Operand::Value(remap[id]),
                    Operand::Imm(bits) => Operand::Imm(bits.clone()),
                })
                .collect();
            let results: Vec<Binding> = inst
                .results
                .iter()
                .map(|b| {
                    let fresh = self.val(b.width);
                    remap.insert(b.id, fresh.id);
                    fresh
                })
                .collect();
            self.insts.push(Inst {
                results,
                op: inst.op.clone(),
                args,
            });
        }
    }

    fn finish(self, name: &str) -> Function {
        let func = Function {
            name: name.into(),
            params: vec![],
            returns: vec![],
            blocks: vec![Block {
                params: vec![],
                insts: self.insts,
                term: Term::Return(vec![]),
            }],
        };
        ir_core::verify::verify(&func).expect("verified IR");
        func
    }
}

fn concat_balanced(b: &mut IrBuilder, bits: &[Operand]) -> Operand {
    if bits.len() == 1 {
        return bits[0].clone();
    }
    let mid = bits.len() / 2;
    let lo = concat_balanced(b, &bits[..mid]);
    let hi = concat_balanced(b, &bits[mid..]);
    let w = Width::new(bits.len() as u16).expect("concat width");
    b.emit(Some(w), Op::Concat, vec![hi, lo]).expect("concat")
}

fn xmm_const(value: u128) -> Operand {
    Operand::Imm(Bits::from_le_bytes(XMM_WIDTH, &value.to_le_bytes()))
}

/// Lift `pclmulqdq xmm0, xmm1, imm8` verbatim with one operand pinned to `key_vec`.
fn build_lifted_pclmul_const(name: &str, imm: u8, key_in_src1: bool, key_vec: u128) -> Function {
    let mut b = IrBuilder::new();
    let const_reg = if key_in_src1 { REG_XMM0 } else { REG_XMM1 };
    b.emit(
        None,
        Op::WriteReg(const_reg, XMM_WIDTH),
        vec![xmm_const(key_vec)],
    );
    b.splice_x86(&[0x66, 0x0f, 0x3a, 0x44, 0xc1, imm]);
    b.finish(name)
}

/// Independent GF(2) XOR-basis reference for constant-key `PCLMULQDQ`:
/// bit `k` of the 128-bit product is the XOR of symbolic input bits `j` where
/// `0 <= k - j < 64` and `(key >> (k - j)) & 1 == 1`.
fn build_pclmul_xor_basis_ref(name: &str, imm: u8, key_in_src1: bool, key_vec: u128) -> Function {
    let key_qword = if key_in_src1 {
        if (imm & 1) != 0 {
            (key_vec >> 64) as u64
        } else {
            key_vec as u64
        }
    } else if ((imm >> 4) & 1) != 0 {
        (key_vec >> 64) as u64
    } else {
        key_vec as u64
    };
    let sym_reg = if key_in_src1 { REG_XMM1 } else { REG_XMM0 };
    let sym_hi = if key_in_src1 {
        (imm >> 4) & 1 != 0
    } else {
        (imm & 1) != 0
    };
    let sym_base = if sym_hi { 64u16 } else { 0u16 };

    let mut b = IrBuilder::new();
    let sym_vec = b
        .emit(Some(XMM_WIDTH), Op::ReadReg(sym_reg, XMM_WIDTH), vec![])
        .expect("sym");
    let mut sym_bits = Vec::with_capacity(64);
    for j in 0..64u16 {
        let bit = b
            .emit(
                Some(Width::B1),
                Op::Extract {
                    lo: sym_base + j,
                    width: Width::B1,
                },
                vec![sym_vec.clone()],
            )
            .expect("extract");
        sym_bits.push(bit);
    }

    let mut out_bits = Vec::with_capacity(128);
    for k in 0..128usize {
        let mut expr: Option<Operand> = None;
        for (j, sym_bit) in sym_bits.iter().enumerate() {
            if let Some(shift) = k.checked_sub(j)
                && shift < 64
                && ((key_qword >> shift) & 1) != 0
            {
                expr = match expr.take() {
                    None => Some(sym_bit.clone()),
                    Some(prev) => b.emit(
                        Some(Width::B1),
                        Op::Binary(Binary::Xor),
                        vec![prev, sym_bit.clone()],
                    ),
                };
            }
        }
        out_bits.push(expr.unwrap_or_else(|| Operand::Imm(Bits::from_u64(Width::B1, 0))));
    }

    let packed = concat_balanced(&mut b, &out_bits);
    b.emit(None, Op::WriteReg(REG_XMM0, XMM_WIDTH), vec![packed]);
    b.finish(name)
}

/// Integer multiplication negative control: `zext128(a) * zext128(b)`.
fn build_int_mul_const_ref(name: &str, imm: u8, key_in_src1: bool, key_vec: u128) -> Function {
    let key_qword = if key_in_src1 {
        if (imm & 1) != 0 {
            (key_vec >> 64) as u64
        } else {
            key_vec as u64
        }
    } else if ((imm >> 4) & 1) != 0 {
        (key_vec >> 64) as u64
    } else {
        key_vec as u64
    };
    let sym_reg = if key_in_src1 { REG_XMM1 } else { REG_XMM0 };
    let sym_hi = if key_in_src1 {
        (imm >> 4) & 1 != 0
    } else {
        (imm & 1) != 0
    };
    let sym_lo = if sym_hi { 64u16 } else { 0u16 };

    let mut b = IrBuilder::new();
    let sym_vec = b
        .emit(Some(XMM_WIDTH), Op::ReadReg(sym_reg, XMM_WIDTH), vec![])
        .expect("sym");
    let sym_q = b
        .emit(
            Some(Width::B64),
            Op::Extract {
                lo: sym_lo,
                width: Width::B64,
            },
            vec![sym_vec],
        )
        .expect("extract");
    let sym_ext = b
        .emit(Some(XMM_WIDTH), Op::ZExt(XMM_WIDTH), vec![sym_q])
        .expect("zext");
    let key_ext = xmm_const(u128::from(key_qword));
    let prod = b
        .emit(
            Some(XMM_WIDTH),
            Op::Binary(Binary::Mul),
            vec![sym_ext, key_ext],
        )
        .expect("mul");
    b.emit(None, Op::WriteReg(REG_XMM0, XMM_WIDTH), vec![prod]);
    b.finish(name)
}

/// Altered `(V)PMADDUBSW` reference (optional clamping bound override or wrap-truncate).
fn build_pmaddubsw_alt(name: &str, vex256: bool, sat_max: Option<i32>) -> Function {
    let mut b = IrBuilder::new();
    let halves: &[(RegId, RegId, RegId)] = if vex256 {
        &[
            (REG_XMM0, REG_XMM1, REG_XMM2),
            (REG_YMM0H, REG_YMM1H, REG_YMM2H),
        ]
    } else {
        &[(REG_XMM0, REG_XMM0, REG_XMM1)]
    };
    for &(dst_reg, lhs_reg, rhs_reg) in halves {
        let lhs = b
            .emit(Some(XMM_WIDTH), Op::ReadReg(lhs_reg, XMM_WIDTH), vec![])
            .expect("lhs");
        let rhs = b
            .emit(Some(XMM_WIDTH), Op::ReadReg(rhs_reg, XMM_WIDTH), vec![])
            .expect("rhs");
        let mut words = Vec::with_capacity(8);
        for n in 0..8u16 {
            let a0_b = b
                .emit(
                    Some(Width::B8),
                    Op::Extract {
                        lo: 16 * n,
                        width: Width::B8,
                    },
                    vec![lhs.clone()],
                )
                .expect("a0b");
            let c0_b = b
                .emit(
                    Some(Width::B8),
                    Op::Extract {
                        lo: 16 * n,
                        width: Width::B8,
                    },
                    vec![rhs.clone()],
                )
                .expect("c0b");
            let a1_b = b
                .emit(
                    Some(Width::B8),
                    Op::Extract {
                        lo: 16 * n + 8,
                        width: Width::B8,
                    },
                    vec![lhs.clone()],
                )
                .expect("a1b");
            let c1_b = b
                .emit(
                    Some(Width::B8),
                    Op::Extract {
                        lo: 16 * n + 8,
                        width: Width::B8,
                    },
                    vec![rhs.clone()],
                )
                .expect("c1b");
            let a0 = b
                .emit(Some(Width::B32), Op::ZExt(Width::B32), vec![a0_b])
                .expect("a0");
            let c0 = b
                .emit(Some(Width::B32), Op::SExt(Width::B32), vec![c0_b])
                .expect("c0");
            let a1 = b
                .emit(Some(Width::B32), Op::ZExt(Width::B32), vec![a1_b])
                .expect("a1");
            let c1 = b
                .emit(Some(Width::B32), Op::SExt(Width::B32), vec![c1_b])
                .expect("c1");
            let p0 = b
                .emit(Some(Width::B32), Op::Binary(Binary::Mul), vec![a0, c0])
                .expect("p0");
            let p1 = b
                .emit(Some(Width::B32), Op::Binary(Binary::Mul), vec![a1, c1])
                .expect("p1");
            let sum = b
                .emit(Some(Width::B32), Op::Binary(Binary::Add), vec![p0, p1])
                .expect("sum");
            let trunc = b
                .emit(
                    Some(Width::B16),
                    Op::Extract {
                        lo: 0,
                        width: Width::B16,
                    },
                    vec![sum.clone()],
                )
                .expect("trunc");
            let word = if let Some(max_val) = sat_max {
                let min32 = Operand::Imm(Bits::from_u64(Width::B32, 0xffff_8000));
                let max32 = Operand::Imm(Bits::from_u64(Width::B32, max_val as u32 as u64));
                let min16 = Operand::Imm(Bits::from_u64(Width::B16, 0x8000));
                let max16 = Operand::Imm(Bits::from_u64(Width::B16, max_val as u16 as u64));
                let below = b
                    .emit(
                        Some(Width::B1),
                        Op::Binary(Binary::SLt),
                        vec![sum.clone(), min32],
                    )
                    .expect("below");
                let above = b
                    .emit(Some(Width::B1), Op::Binary(Binary::SLt), vec![max32, sum])
                    .expect("above");
                let lo = b
                    .emit(Some(Width::B16), Op::Select, vec![below, min16, trunc])
                    .expect("lo");
                b.emit(Some(Width::B16), Op::Select, vec![above, max16, lo])
                    .expect("hi")
            } else {
                trunc
            };
            words.push(word);
        }
        let mut packed = words[7].clone();
        for n in (0..7).rev() {
            let w = Width::new(16 * (8 - n as u16)).expect("pack width");
            packed = b
                .emit(Some(w), Op::Concat, vec![packed, words[n].clone()])
                .expect("concat");
        }
        b.emit(None, Op::WriteReg(dst_reg, XMM_WIDTH), vec![packed]);
    }
    b.finish(name)
}

use ir_sdk::compare::{CompareVerdict, RelationalProofKind};
fn compare_loaded(left: &Function, right: &Function, reg: RegId) -> CompareVerdict {
    let load = |f: &Function| {
        ir_sdk::standalone::parse(&f.to_string())
            .expect("round trip verified IR")
            .0
    };
    ir_sdk::compare::compare_ir(
        &load(left),
        &load(right),
        BTreeSet::from([reg]),
        &[],
        &[],
        RamLimits::default(),
    )
    .expect("compare IR")
    .into_verdict()
}
fn replay(left: &Function, right: &Function, reg: RegId) {
    let verdict = compare_loaded(left, right, reg);
    let CompareVerdict::Divergent(diff) = &verdict else {
        panic!("expected a concrete difference: {verdict:?}")
    };
    let replay = diff.replay().expect("replayed negative control");
    assert_ne!(replay.left.registers[&reg], replay.right.registers[&reg]);
}
#[test]
fn lifted_pclmulqdq_proves_zero_gates_both_operand_orders() {
    let contract = Contract {
        registers: BTreeSet::from([REG_XMM0]),
        observe: Observe::Return,
        ..Contract::default()
    };
    let limits = RamLimits {
        max_gates: 0,
        ..RamLimits::default()
    };

    let cases = [
        ("src2_key_imm00", 0x00u8, false, KEY_PAIR),
        ("src1_key_imm00", 0x00, true, KEY_PAIR),
        ("src2_key_imm01", 0x01, false, KEY_PAIR),
        ("src1_key_imm01", 0x01, true, KEY_PAIR),
        ("src2_key_imm10", 0x10, false, KEY_PAIR),
        ("src1_key_imm10", 0x10, true, KEY_PAIR),
        ("src2_key_imm11_ignored", 0xff, false, KEY_PAIR),
        ("src1_key_imm11_ignored", 0xff, true, KEY_PAIR),
        ("src2_all_ones", 0x00, false, ALL_ONES_PAIR),
        ("src1_all_ones", 0x00, true, ALL_ONES_PAIR),
    ];

    for (name, imm, key_in_src1, key_vec) in cases {
        let lifted = build_lifted_pclmul_const(name, imm, key_in_src1, key_vec);
        let reference =
            build_pclmul_xor_basis_ref(&format!("{name}_ref"), imm, key_in_src1, key_vec);
        let t0 = Instant::now();
        let verdict = compare::compare(&lifted, &reference, &contract, limits);
        let elapsed = t0.elapsed();
        eprintln!("[pclmul_compare] {name}: zero_gate={verdict:?} ({elapsed:?})");
        assert!(
            matches!(verdict, Verdict::Equivalent(Proof::Complete)),
            "{name}: expected Equivalent(Complete) at 0 gates, got {verdict:?}"
        );
    }
}

#[test]
fn pclmulqdq_sdk_compare_end_to_end() {
    for (name, imm, key_in_src1) in [
        ("cli_src2_key", 0x00u8, false),
        ("cli_src1_key", 0x11u8, true),
    ] {
        let lifted = build_lifted_pclmul_const(name, imm, key_in_src1, KEY_PAIR);
        let reference =
            build_pclmul_xor_basis_ref(&format!("{name}_ref"), imm, key_in_src1, KEY_PAIR);
        let verdict = compare_loaded(&lifted, &reference, REG_XMM0);
        assert_eq!(
            verdict
                .require_closed()
                .expect("closed carryless multiplication")
                .proof(),
            &RelationalProofKind::Complete
        );
    }
}

#[test]
fn negative_controls_wrong_selector_int_mul_and_altered_saturation() {
    // 1. Wrong imm8 selector (0x00 vs 0x10 with KEY_LO != KEY_HI).
    let lifted_sel = build_lifted_pclmul_const("sel_00", 0x00, false, KEY_PAIR);
    let wrong_sel = build_pclmul_xor_basis_ref("sel_10_ref", 0x10, false, KEY_PAIR);
    replay(&lifted_sel, &wrong_sel, REG_XMM0);
    // 2. Integer multiplication instead of carry-less multiplication.
    let lifted_clmul = build_lifted_pclmul_const("clmul", 0x00, false, KEY_PAIR);
    let int_mul = build_int_mul_const_ref("int_mul", 0x00, false, KEY_PAIR);
    replay(&lifted_clmul, &int_mul, REG_XMM0);
    // 3. Altered saturation on legacy PMADDUBSW (wrapping truncate vs signed sat) and
    //    off-by-one max saturation (32766 vs 32767) on VEX.256 VPMADDUBSW.
    let mut b_legacy = IrBuilder::new();
    b_legacy.splice_x86(&[0x66, 0x0f, 0x38, 0x04, 0xc1]); // pmaddubsw xmm0, xmm1
    let legacy_lifted = b_legacy.finish("legacy_pmaddubsw");
    let legacy_wrap = build_pmaddubsw_alt("legacy_pmaddubsw_wrap", false, None);
    replay(&legacy_lifted, &legacy_wrap, REG_XMM0);

    let mut b_vex = IrBuilder::new();
    b_vex.splice_x86(&[0xc4, 0xe2, 0x75, 0x04, 0xc2]); // vpmaddubsw ymm0, ymm1, ymm2
    let vex_lifted = b_vex.finish("vex256_pmaddubsw");
    let vex_bad_sat = build_pmaddubsw_alt("vex256_pmaddubsw_bad_sat", true, Some(32766));
    replay(&vex_lifted, &vex_bad_sat, RegId(48));
}
