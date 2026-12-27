//! Wave 1 integration test: lifted x86 SSE4.2 `CRC32C` (`0x82f6_3b78`) compared
//! against an independent GF(2) linear bit-map reference via `compare_ir`
//! (the relational SMT path, not AIG or DRAT) and zero-gate `ir_sat::compare`.

use std::{collections::BTreeSet, time::Instant};

use arch_common::{Lifter, Window, registers::x86::LONG};
use ir_core::{
    ast::{Binary, Binding, Bits, Block, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::Address,
};
use ir_sat::{
    compare::{self, Contract, Observe, Proof, Verdict},
    equiv::RamLimits,
};

const CRC32C_POLY: u32 = 0x82f6_3b78;
const WRONG_POLY: u32 = 0xedb8_8320;
const REG_RAX: RegId = RegId(0);
const REG_RSI: RegId = RegId(6);
const CRC32_R32_R8: &[u8] = &[0xf2, 0x40, 0x0f, 0x38, 0xf0, 0xc6]; // crc32 eax, sil
const CRC32_R32_R16: &[u8] = &[0x66, 0xf2, 0x0f, 0x38, 0xf1, 0xc6]; // crc32 eax, si

/// Lift one register-form x86 `crc32` instruction verbatim and replace only the
/// final fallthrough `IndirectJump` terminator with `Term::Ret`.
fn lift_crc32(name: &str, bytes: &[u8]) -> Function {
    let lifted = arch_x86::X86
        .lift(Window {
            address: Address {
                context: LONG,
                pc: 0x401000,
            },
            bytes,
        })
        .expect("lift x86 crc32");
    assert_eq!(lifted.len, bytes.len(), "{name}: decoded length mismatch");
    let mut func = lifted.function;
    func.name = name.into();
    func.params.clear();
    func.returns.clear();
    assert_eq!(
        func.blocks.len(),
        1,
        "{name}: expected single straight-line block"
    );
    let block = &mut func.blocks[0];
    assert!(
        matches!(block.term, Term::IndirectJump { .. }),
        "{name}: unexpected terminator {:?}",
        block.term
    );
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
        acc_bits.push(
            push_inst(
                Some(Width::B1),
                Op::Extract {
                    width: Width::B1,
                    lo: bit,
                },
                vec![rax.clone()],
            )
            .expect("acc bit"),
        );
    }
    let mut src_bit_vals = Vec::with_capacity(src_bits as usize);
    for bit in 0..(src_bits as u16) {
        src_bit_vals.push(
            push_inst(
                Some(Width::B1),
                Op::Extract {
                    width: Width::B1,
                    lo: bit,
                },
                vec![rsi.clone()],
            )
            .expect("src bit"),
        );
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
                Some(prev) => {
                    push_inst(Some(Width::B1), Op::Binary(Binary::Xor), vec![prev, bit_op])
                }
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
        packed = push_inst(
            Some(Width::new(32 - out_bit as u16).expect("w")),
            Op::Concat,
            vec![packed, out_bits[out_bit].clone()],
        )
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
fn crc32c_table_against_lifted_crc32b() -> Result<(), String> {
    let hardware = lift_crc32("crc32b", CRC32_R32_R8);
    for order in ["le", "be"] {
        let lookup = ir_core::text::parse(&format!(
            "fn @lookup() -> () {{
          entry:
            %rax:bv64 = read_reg[0, bv64]
            %rsi:bv64 = read_reg[6, bv64]
            %mix:bv64 = xor %rax, %rsi
            %index:bv64 = and %mix, 255:bv64
            %offset:bv64 = shl %index, 2:bv64
            %address:bv64 = add %offset, 4096:bv64
            %word:bv32 = read_mem[bv32, {order}, align=4] %address
            %acc:bv32 = trunc[bv32] %rax
            %high:bv32 = lshr %acc, 8:bv32
            %crc:bv32 = xor %word, %high
            %out:bv64 = zext[bv64] %crc
            write_reg[0, bv64] %out
            ret
        }}"
        ))?;
        let bytes: Vec<_> = (0..256)
            .flat_map(|i| {
                let word = crc_step(0, i, 1, CRC32C_POLY);
                if order == "le" {
                    word.to_le_bytes()
                } else {
                    word.to_be_bytes()
                }
            })
            .collect();
        let entry = 247 * 4;
        let high = entry + if order == "le" { 3 } else { 0 };
        let mut bad = bytes.clone();
        bad[high] ^= 0x80;
        for (case, image_bytes, patch) in [
            ("original", &bytes, None),
            ("changed", &bad, None),
            ("entry", &bytes, Some(entry..entry + 4)),
            ("byte", &bytes, Some(high..high + 1)),
        ] {
            let ranges = [(4096, image_bytes.as_slice())];
            let image = ir_passes::ReadOnlyImage::new(&ranges)?;
            let table = patch.map(|r| compare::Table {
                base: 4096 + r.start as u64,
                bytes: bad[r].to_vec(),
            });
            let c = Contract {
                registers: BTreeSet::from([REG_RAX]),
                sides: [
                    compare::Side::default(),
                    compare::Side {
                        image: (&image).into(),
                        table,
                    },
                ],
                ..Contract::default()
            };
            let mut limits = RamLimits::default();
            if case == "original" {
                limits.max_gates = 0;
            }
            let start = Instant::now();
            let (verdict, stats) = compare::compare_with_stats(&hardware, &lookup, &c, limits);
            let elapsed = start.elapsed();
            if case == "original" {
                eprintln!("[crc32b table {order}] {verdict:?} {stats:?} {elapsed:?}");
                assert!(
                    matches!(verdict, Verdict::Equivalent(Proof::Complete)),
                    "{verdict:?}"
                );
                assert_eq!(
                    (
                        stats.whole_reads,
                        stats.affine_checks,
                        stats.affine_reads,
                        stats.gates
                    ),
                    (1, 1, 1, 0)
                );
                continue;
            }
            let Verdict::Divergent(d) = verdict else {
                panic!("{order}/{case}: {verdict:?} {stats:?}")
            };
            let replay = &d.replay;
            let acc = replay.registers[&REG_RAX].low_u64();
            let src = replay.registers[&REG_RSI].low_u64();
            let index = (acc ^ src) & 255;
            let left = replay.left.registers[&REG_RAX].low_u64();
            let right = replay.right.registers[&REG_RAX].low_u64();
            eprintln!(
                "[crc32b table {order}/{case}] Divergent replay {} index={index} hardware={left:#010x} lookup={right:#010x} {stats:?} {elapsed:?}",
                d.first
            );
            assert_eq!(d.first, "exit.reg0");
            assert_eq!(index, 247);
            assert_eq!(left, u64::from(crc_step(acc as u32, src, 1, CRC32C_POLY)));
            assert_eq!(left ^ right, 0x8000_0000);
            let whole = u64::from(case == "changed");
            assert_eq!(
                (stats.whole_reads, stats.affine_checks, stats.affine_reads),
                (whole, whole, 0)
            );
        }
    }
    Ok(())
}

#[test]
fn lifted_x86_crc32c_compare_and_wrong_poly_negative_control() {
    let cases = [
        (
            "crc32_r32_r8",
            &[0xf2u8, 0x40, 0x0f, 0x38, 0xf0, 0xc6][..],
            1u32,
        ), // crc32 eax, sil
        ("crc32_r32_r32", &[0xf2u8, 0x0f, 0x38, 0xf1, 0xc6][..], 4u32), // crc32 eax, esi
        (
            "crc32_r64_r64",
            &[0xf2u8, 0x48, 0x0f, 0x38, 0xf1, 0xc6][..],
            8u32,
        ), // crc32 rax, rsi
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
            RamLimits {
                max_gates: 0,
                ..RamLimits::default()
            },
        );
        let _zero_elapsed = t0.elapsed();
        assert!(
            matches!(zero_gate, Verdict::Equivalent(_)),
            "{name}: expected Equivalent at 0 gates, got {zero_gate:?}"
        );
        let verdict = compare_loaded(&lifted, &reference, REG_RAX);
        assert_eq!(
            verdict.require_closed().expect("closed CRC proof").proof(),
            &RelationalProofKind::Complete
        );
    }

    // Wrong-polynomial negative control (IEEE CRC32 0xedb8_8320 vs CRC32C 0x82f6_3b78).
    let lifted = lift_crc32("crc32_r32_r8", CRC32_R32_R8);
    let wrong_ref = build_linear_ref("crc32_r32_r8_wrong", 1, WRONG_POLY);
    replay(&lifted, &wrong_ref, REG_RAX);
}

struct IrBuilder {
    next_val: u32,
}

impl IrBuilder {
    fn new(first_val: u32) -> Self {
        Self {
            next_val: first_val,
        }
    }

    fn val(&mut self, width: Width) -> Binding {
        let id = ValueId(self.next_val);
        self.next_val += 1;
        Binding { id, width }
    }

    fn emit(
        &mut self,
        insts: &mut Vec<Inst>,
        width: Option<Width>,
        op: Op,
        args: Vec<Operand>,
    ) -> Option<Operand> {
        let results: Vec<Binding> = width.map(|w| self.val(w)).into_iter().collect();
        let out = results.first().map(|b| Operand::Value(b.id));
        insts.push(Inst { results, op, args });
        out
    }

    /// Lift one x86 `crc32` instruction verbatim and splice its IR into `insts`
    /// with freshly offset `ValueId`s (optionally replacing the polynomial immediate
    /// for negative controls).
    fn splice_crc32(&mut self, insts: &mut Vec<Inst>, bytes: &[u8], replace_poly: Option<u32>) {
        let lifted = arch_x86::X86
            .lift(Window {
                address: Address {
                    context: LONG,
                    pc: 0x401000,
                },
                bytes,
            })
            .expect("lift x86 crc32");
        assert_eq!(lifted.len, bytes.len(), "decoded length mismatch");
        assert_eq!(lifted.function.blocks.len(), 1, "expected single block");
        let block = &lifted.function.blocks[0];
        assert!(matches!(block.term, Term::IndirectJump { .. }));
        let mut remap = std::collections::HashMap::<ValueId, ValueId>::new();
        let mut replaced = 0usize;
        let map_op = |op: &Operand,
                      remap: &std::collections::HashMap<ValueId, ValueId>,
                      replaced: &mut usize|
         -> Operand {
            match op {
                Operand::Value(id) => Operand::Value(remap[id]),
                Operand::Imm(bits) => {
                    if let Some(poly) = replace_poly
                        && bits.width() == Width::B32
                        && bits.low_u64() == u64::from(CRC32C_POLY)
                    {
                        *replaced += 1;
                        Operand::Imm(Bits::from_u64(Width::B32, u64::from(poly)))
                    } else {
                        Operand::Imm(bits.clone())
                    }
                }
            }
        };
        for inst in &block.insts {
            let args = inst
                .args
                .iter()
                .map(|a| map_op(a, &remap, &mut replaced))
                .collect();
            let op = if let Op::Const(bits) = &inst.op
                && let Some(poly) = replace_poly
                && bits.width() == Width::B32
                && bits.low_u64() == u64::from(CRC32C_POLY)
            {
                replaced += 1;
                Op::Const(Bits::from_u64(Width::B32, u64::from(poly)))
            } else {
                inst.op.clone()
            };
            let results: Vec<Binding> = inst
                .results
                .iter()
                .map(|b| {
                    let fresh = self.val(b.width);
                    remap.insert(b.id, fresh.id);
                    fresh
                })
                .collect();
            insts.push(Inst { results, op, args });
        }
        if replace_poly.is_some() {
            assert!(
                replaced > 0,
                "expected CRC32C polynomial constant in lifted IR"
            );
        }
    }
}

fn byte_access() -> ir_core::ast::Access {
    ir_core::ast::Access {
        width: Width::B8,
        endian: ir_core::ast::Endian::Little,
        align: 1,
    }
}

fn build_crc32c_1b_loop(name: &str) -> Function {
    let mut b = IrBuilder::new(0);
    let ptr = b.val(Width::B64);
    let len = b.val(Width::B64);
    let init = b.val(Width::B32);
    let p_phi = b.val(Width::B64);
    let r_phi = b.val(Width::B64);

    let mut entry = Vec::new();
    let init64 = b
        .emit(
            &mut entry,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![Operand::Value(init.id)],
        )
        .expect("zext");
    b.emit(
        &mut entry,
        None,
        Op::WriteReg(REG_RAX, Width::B64),
        vec![init64],
    );

    let mut header = Vec::new();
    let done = b
        .emit(
            &mut header,
            Some(Width::B1),
            Op::Binary(Binary::Eq),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 0)),
            ],
        )
        .expect("eq");

    let mut body = Vec::new();
    let byte = b
        .emit(
            &mut body,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![Operand::Value(p_phi.id)],
        )
        .expect("read byte");
    let byte64 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![byte],
        )
        .expect("zext");
    b.emit(
        &mut body,
        None,
        Op::WriteReg(REG_RSI, Width::B64),
        vec![byte64],
    );
    b.splice_crc32(&mut body, CRC32_R32_R8, None);
    let next_p = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(p_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("add");
    let next_r = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Sub),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("sub");

    let mut exit = Vec::new();
    let rax = b
        .emit(
            &mut exit,
            Some(Width::B64),
            Op::ReadReg(REG_RAX, Width::B64),
            vec![],
        )
        .expect("rax");
    let res = b
        .emit(
            &mut exit,
            Some(Width::B32),
            Op::Trunc(Width::B32),
            vec![rax],
        )
        .expect("trunc");

    let edge = |blk, args| ir_core::ast::Edge {
        block: ir_core::ast::BlockId(blk),
        args,
    };
    let func = Function {
        name: name.into(),
        params: vec![ptr, len, init],
        returns: vec![Width::B32],
        blocks: vec![
            Block {
                params: vec![],
                insts: entry,
                term: Term::Jump(edge(
                    1,
                    vec![Operand::Value(ptr.id), Operand::Value(len.id)],
                )),
            },
            Block {
                params: vec![p_phi, r_phi],
                insts: header,
                term: Term::BranchIf {
                    cond: done,
                    yes: edge(3, vec![]),
                    no: edge(2, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: body,
                term: Term::Jump(edge(1, vec![next_p, next_r])),
            },
            Block {
                params: vec![],
                insts: exit,
                term: Term::Return(vec![res]),
            },
        ],
    };
    ir_core::verify::verify(&func).expect("verified 1B crc32c loop");
    func
}

#[derive(Default)]
struct TwoByteCfg {
    wrong_poly: bool,
    mutate_second_byte: bool,
    corrupt_tail: bool,
    missing_tail: bool,
}

fn build_crc32c_2b_loop(name: &str, cfg: TwoByteCfg) -> Function {
    let mut b = IrBuilder::new(0);
    let ptr = b.val(Width::B64);
    let len = b.val(Width::B64);
    let init = b.val(Width::B32);
    let p_phi = b.val(Width::B64);
    let r_phi = b.val(Width::B64);

    let mut entry = Vec::new();
    let init64 = b
        .emit(
            &mut entry,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![Operand::Value(init.id)],
        )
        .expect("zext");
    b.emit(
        &mut entry,
        None,
        Op::WriteReg(REG_RAX, Width::B64),
        vec![init64],
    );

    let mut header = Vec::new();
    let two = b
        .emit(
            &mut header,
            Some(Width::B1),
            Op::Binary(Binary::ULe),
            vec![
                Operand::Imm(Bits::from_u64(Width::B64, 2)),
                Operand::Value(r_phi.id),
            ],
        )
        .expect("ule");

    let mut body = Vec::new();
    let b0 = b
        .emit(
            &mut body,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![Operand::Value(p_phi.id)],
        )
        .expect("b0");
    let p1 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(p_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("p1");
    let mut b1 = b
        .emit(
            &mut body,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![p1],
        )
        .expect("b1");
    if cfg.mutate_second_byte {
        b1 = b
            .emit(
                &mut body,
                Some(Width::B8),
                Op::Binary(Binary::Xor),
                vec![b1, Operand::Imm(Bits::from_u64(Width::B8, 1))],
            )
            .expect("xor b1");
    }
    let word16 = b
        .emit(&mut body, Some(Width::B16), Op::Concat, vec![b1, b0])
        .expect("concat le");
    let word64 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![word16],
        )
        .expect("zext");
    b.emit(
        &mut body,
        None,
        Op::WriteReg(REG_RSI, Width::B64),
        vec![word64],
    );
    b.splice_crc32(
        &mut body,
        CRC32_R32_R16,
        cfg.wrong_poly.then_some(WRONG_POLY),
    );
    let p2 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(p_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 2)),
            ],
        )
        .expect("p2");
    let r2 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Sub),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 2)),
            ],
        )
        .expect("r2");

    let mut check_odd = Vec::new();
    let is_odd = b
        .emit(
            &mut check_odd,
            Some(Width::B1),
            Op::Binary(Binary::Eq),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("odd");

    let mut tail = Vec::new();
    if !cfg.missing_tail {
        let mut bt = b
            .emit(
                &mut tail,
                Some(Width::B8),
                Op::ReadMem(byte_access()),
                vec![Operand::Value(p_phi.id)],
            )
            .expect("bt");
        if cfg.corrupt_tail {
            bt = b
                .emit(
                    &mut tail,
                    Some(Width::B8),
                    Op::Binary(Binary::Xor),
                    vec![bt, Operand::Imm(Bits::from_u64(Width::B8, 1))],
                )
                .expect("xor bt");
        }
        let bt64 = b
            .emit(&mut tail, Some(Width::B64), Op::ZExt(Width::B64), vec![bt])
            .expect("zext");
        b.emit(
            &mut tail,
            None,
            Op::WriteReg(REG_RSI, Width::B64),
            vec![bt64],
        );
        b.splice_crc32(&mut tail, CRC32_R32_R8, None);
    }

    let mut exit = Vec::new();
    let rax = b
        .emit(
            &mut exit,
            Some(Width::B64),
            Op::ReadReg(REG_RAX, Width::B64),
            vec![],
        )
        .expect("rax");
    let res = b
        .emit(
            &mut exit,
            Some(Width::B32),
            Op::Trunc(Width::B32),
            vec![rax],
        )
        .expect("trunc");

    let edge = |blk, args| ir_core::ast::Edge {
        block: ir_core::ast::BlockId(blk),
        args,
    };
    let func = Function {
        name: name.into(),
        params: vec![ptr, len, init],
        returns: vec![Width::B32],
        blocks: vec![
            Block {
                params: vec![],
                insts: entry,
                term: Term::Jump(edge(
                    1,
                    vec![Operand::Value(ptr.id), Operand::Value(len.id)],
                )),
            },
            Block {
                params: vec![p_phi, r_phi],
                insts: header,
                term: Term::BranchIf {
                    cond: two,
                    yes: edge(2, vec![]),
                    no: edge(3, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: body,
                term: Term::Jump(edge(1, vec![p2, r2])),
            },
            Block {
                params: vec![],
                insts: check_odd,
                term: Term::BranchIf {
                    cond: is_odd,
                    yes: edge(4, vec![]),
                    no: edge(5, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: tail,
                term: Term::Jump(edge(5, vec![])),
            },
            Block {
                params: vec![],
                insts: exit,
                term: Term::Return(vec![res]),
            },
        ],
    };
    ir_core::verify::verify(&func).expect("verified 2B crc32c loop");
    func
}

fn build_crc32c_prologue_peeled_2b_loop(name: &str) -> Function {
    let mut b = IrBuilder::new(0);
    let ptr = b.val(Width::B64);
    let len = b.val(Width::B64);
    let init = b.val(Width::B32);
    let p_phi = b.val(Width::B64);
    let r_phi = b.val(Width::B64);

    let mut entry = Vec::new();
    let init64 = b
        .emit(
            &mut entry,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![Operand::Value(init.id)],
        )
        .expect("zext");
    b.emit(
        &mut entry,
        None,
        Op::WriteReg(REG_RAX, Width::B64),
        vec![init64],
    );
    let odd_bit = b
        .emit(
            &mut entry,
            Some(Width::B64),
            Op::Binary(Binary::And),
            vec![
                Operand::Value(len.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("and");
    let is_odd = b
        .emit(
            &mut entry,
            Some(Width::B1),
            Op::Binary(Binary::Ne),
            vec![odd_bit, Operand::Imm(Bits::from_u64(Width::B64, 0))],
        )
        .expect("ne");

    let mut peel = Vec::new();
    let bp = b
        .emit(
            &mut peel,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![Operand::Value(ptr.id)],
        )
        .expect("bp");
    let bp64 = b
        .emit(&mut peel, Some(Width::B64), Op::ZExt(Width::B64), vec![bp])
        .expect("zext");
    b.emit(
        &mut peel,
        None,
        Op::WriteReg(REG_RSI, Width::B64),
        vec![bp64],
    );
    b.splice_crc32(&mut peel, CRC32_R32_R8, None);
    let peel_p = b
        .emit(
            &mut peel,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(ptr.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("peel_p");
    let peel_r = b
        .emit(
            &mut peel,
            Some(Width::B64),
            Op::Binary(Binary::Sub),
            vec![
                Operand::Value(len.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("peel_r");

    let mut header = Vec::new();
    let done = b
        .emit(
            &mut header,
            Some(Width::B1),
            Op::Binary(Binary::Eq),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 0)),
            ],
        )
        .expect("eq");

    let mut body = Vec::new();
    let b0 = b
        .emit(
            &mut body,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![Operand::Value(p_phi.id)],
        )
        .expect("b0");
    let p1 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(p_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 1)),
            ],
        )
        .expect("p1");
    let b1 = b
        .emit(
            &mut body,
            Some(Width::B8),
            Op::ReadMem(byte_access()),
            vec![p1],
        )
        .expect("b1");
    let word16 = b
        .emit(&mut body, Some(Width::B16), Op::Concat, vec![b1, b0])
        .expect("concat le");
    let word64 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::ZExt(Width::B64),
            vec![word16],
        )
        .expect("zext");
    b.emit(
        &mut body,
        None,
        Op::WriteReg(REG_RSI, Width::B64),
        vec![word64],
    );
    b.splice_crc32(&mut body, CRC32_R32_R16, None);
    let p2 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Add),
            vec![
                Operand::Value(p_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 2)),
            ],
        )
        .expect("p2");
    let r2 = b
        .emit(
            &mut body,
            Some(Width::B64),
            Op::Binary(Binary::Sub),
            vec![
                Operand::Value(r_phi.id),
                Operand::Imm(Bits::from_u64(Width::B64, 2)),
            ],
        )
        .expect("r2");

    let mut exit = Vec::new();
    let rax = b
        .emit(
            &mut exit,
            Some(Width::B64),
            Op::ReadReg(REG_RAX, Width::B64),
            vec![],
        )
        .expect("rax");
    let res = b
        .emit(
            &mut exit,
            Some(Width::B32),
            Op::Trunc(Width::B32),
            vec![rax],
        )
        .expect("trunc");

    let edge = |blk, args| ir_core::ast::Edge {
        block: ir_core::ast::BlockId(blk),
        args,
    };
    let func = Function {
        name: name.into(),
        params: vec![ptr, len, init],
        returns: vec![Width::B32],
        blocks: vec![
            Block {
                params: vec![],
                insts: entry,
                term: Term::BranchIf {
                    cond: is_odd,
                    yes: edge(1, vec![]),
                    no: edge(2, vec![Operand::Value(ptr.id), Operand::Value(len.id)]),
                },
            },
            Block {
                params: vec![],
                insts: peel,
                term: Term::Jump(edge(2, vec![peel_p, peel_r])),
            },
            Block {
                params: vec![p_phi, r_phi],
                insts: header,
                term: Term::BranchIf {
                    cond: done,
                    yes: edge(4, vec![]),
                    no: edge(3, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: body,
                term: Term::Jump(edge(2, vec![p2, r2])),
            },
            Block {
                params: vec![],
                insts: exit,
                term: Term::Return(vec![res]),
            },
        ],
    };
    ir_core::verify::verify(&func).expect("verified prologue-peeled 2B crc32c loop");
    func
}

#[derive(Clone, Default)]
struct CrcHost {
    bytes: std::collections::BTreeMap<u64, u8>,
    registers: std::collections::BTreeMap<RegId, Bits>,
}

impl ir_eval::MachineEnv for CrcHost {
    fn event(&mut self, event: ir_eval::Event<'_>) -> Result<Option<Bits>, String> {
        Ok(match event {
            ir_eval::Event::ReadReg(id, width) => Some(
                self.registers
                    .get(&id)
                    .cloned()
                    .unwrap_or_else(|| Bits::from_u64(width, 0)),
            ),
            ir_eval::Event::WriteReg(id, v) => {
                self.registers.insert(id, v.clone());
                None
            }
            ir_eval::Event::ReadMem(at, a) if a.width == Width::B8 => Some(Bits::from_u64(
                Width::B8,
                u64::from(self.bytes.get(&at).copied().unwrap_or(0)),
            )),
            other @ (ir_eval::Event::ReadMem(..)
            | ir_eval::Event::WriteMem(..)
            | ir_eval::Event::ReadInput(..)
            | ir_eval::Event::Trap(_)
            | ir_eval::Event::Barrier(_)
            | ir_eval::Event::DeviceRead(..)
            | ir_eval::Event::DeviceWrite(..)) => {
                return Err(format!("unexpected event {other:?}"));
            }
        })
    }
}

fn eval_crc_loop(func: &Function, base: u64, data: &[u8], init: u32) -> u32 {
    let mut host = CrcHost::default();
    for (i, &byte) in data.iter().enumerate() {
        host.bytes.insert(base.wrapping_add(i as u64), byte);
    }
    let args = [
        Bits::from_u64(Width::B64, base),
        Bits::from_u64(Width::B64, data.len() as u64),
        Bits::from_u64(Width::B32, u64::from(init)),
    ];
    let exec = ir_eval::Executable::new(func).expect("executable");
    match exec
        .start(&args)
        .expect("start")
        .run(&mut host, 8192)
        .expect("run")
    {
        ir_eval::Exit::Return(vals) => vals[0].low_u64() as u32,
        other @ (ir_eval::Exit::IndirectJump(_)
        | ir_eval::Exit::Call(_)
        | ir_eval::Exit::Trap(_)) => {
            panic!("unexpected exit {other:?}")
        }
    }
}

#[test]
fn phased_lifted_x86_crc32c_loops_and_negative_controls() {
    let scalar = build_crc32c_1b_loop("crc32c_1b");
    let two_byte = build_crc32c_2b_loop("crc32c_2b", TwoByteCfg::default());
    let peeled = build_crc32c_prologue_peeled_2b_loop("crc32c_2b_peeled");
    let contract = Contract::default();
    let limits = RamLimits::default();

    // Cross-check all three loop forms against the independent scalar CRC32C oracle
    // at lengths 0, 1, 2, 3 and an odd length (17).
    let base = 0x2000u64;
    let init = 0xffff_ffffu32;
    for len in [0usize, 1, 2, 3, 17] {
        let data: Vec<u8> = (0..len)
            .map(|i| (i as u8).wrapping_mul(37).wrapping_add(11))
            .collect();
        let expected = data
            .iter()
            .fold(init, |acc, &b| crc_step(acc, u64::from(b), 1, CRC32C_POLY));
        for (label, func) in [("1b", &scalar), ("2b", &two_byte), ("peeled", &peeled)] {
            let got = eval_crc_loop(func, base, &data, init);
            assert_eq!(
                got, expected,
                "{label} concrete CRC32C mismatch at len={len}"
            );
        }
    }

    for (label, left, right, expected_strides) in [
        ("top_2_1", &scalar, &two_byte, [2, 1]),
        ("top_1_2", &two_byte, &scalar, [1, 2]),
        ("peeled_2_1", &scalar, &peeled, [2, 1]),
        ("peeled_1_2", &peeled, &scalar, [1, 2]),
    ] {
        let t0 = Instant::now();
        let verdict = compare::compare(left, right, &contract, limits);
        let elapsed = t0.elapsed();
        eprintln!("[crc32c_phased] {label}: {verdict:?} ({elapsed:?})");
        assert!(
            matches!(verdict, Verdict::Equivalent(Proof::PhasedLockstep { strides, .. }) if strides == expected_strides),
            "{label}: unexpected verdict {verdict:?}"
        );
    }

    let verdict = compare_loaded(&scalar, &two_byte, REG_RAX);
    assert!(matches!(
        verdict
            .require_closed()
            .expect("closed phased proof")
            .proof(),
        RelationalProofKind::PhasedLockstep {
            strides: [2, 1],
            ..
        }
    ));

    // Negative controls: all must return Divergent with a replayed counterexample
    // under a bounded unroll horizon that reaches len=0..=3 without expanding 128+
    // CRC32C iterations in the fallback entry query.
    let neg_limits = RamLimits {
        max_blocks: 12,
        ..RamLimits::default()
    };
    let neg_cases = [
        (
            "wrong_poly_2b",
            TwoByteCfg {
                wrong_poly: true,
                ..TwoByteCfg::default()
            },
        ),
        (
            "mutated_second_byte",
            TwoByteCfg {
                mutate_second_byte: true,
                ..TwoByteCfg::default()
            },
        ),
        (
            "corrupted_odd_tail",
            TwoByteCfg {
                corrupt_tail: true,
                ..TwoByteCfg::default()
            },
        ),
        (
            "missing_odd_tail",
            TwoByteCfg {
                missing_tail: true,
                ..TwoByteCfg::default()
            },
        ),
    ];
    for (label, cfg) in neg_cases {
        let bad = build_crc32c_2b_loop(label, cfg);
        let t0 = Instant::now();
        let verdict = compare::compare(&scalar, &bad, &contract, neg_limits);
        let elapsed = t0.elapsed();
        eprintln!(
            "[crc32c_phased] neg {label}: verdict={} ({elapsed:?})",
            match &verdict {
                Verdict::Equivalent(_) => "Equivalent",
                Verdict::Divergent(_) => "Divergent",
                Verdict::Unknown { .. } => "Unknown",
            }
        );
        let Verdict::Divergent(d) = verdict else {
            panic!("{label}: expected Divergent, got {verdict:?}");
        };
        assert_eq!(d.first, "return[0]", "{label}: {d:?}");
        // Re-verify the concrete counterexample inputs directly in `ir-eval`.
        let r = &d.replay;
        let ptr = r.inputs[0].low_u64();
        let len = r.inputs[1].low_u64() as usize;
        let mut buf = vec![r.default_byte; len];
        for (i, slot) in buf.iter_mut().enumerate() {
            if let Some(&b) = r.memory.get(&ptr.wrapping_add(i as u64)) {
                *slot = b;
            }
        }
        let seed = r.inputs[2].low_u64() as u32;
        let l_val = eval_crc_loop(&scalar, ptr, &buf, seed);
        let r_val = eval_crc_loop(&bad, ptr, &buf, seed);
        assert_ne!(
            l_val, r_val,
            "{label}: counterexample did not diverge in ir-eval"
        );
        assert_eq!(
            r.left.exit,
            ir_sat::equiv::RamExit::Return(vec![Bits::from_u64(Width::B32, u64::from(l_val))]),
            "{label}: left replay mismatch"
        );
        assert_eq!(
            r.right.exit,
            ir_sat::equiv::RamExit::Return(vec![Bits::from_u64(Width::B32, u64::from(r_val))]),
            "{label}: right replay mismatch"
        );
    }
}
