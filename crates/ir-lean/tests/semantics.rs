#![allow(clippy::unwrap_used)]

mod common;

use std::fmt::Write;

use ir_core::ast::{
    Binary, Binding, Bits, Block, Function, Inst, Op, Operand, Term, Unary, ValueId, Width,
};
use ir_core::verify::result_widths;
use ir_eval::pure::eval_pure;

#[test]
#[ignore = "requires Lean 4"]
fn lean_pure_semantics_matches_concrete_evaluator() {
    let mut insts = Vec::new();
    let mut next = 0;
    let mut assertions = String::from(
        r#"
open CustomIR

private def observed (index : Nat) : Option (List Word) := do
  let inst ← exportedFunction.blocks.head?.bind fun block => block.insts[index]?
  let args ← inst.args.mapM fun operand => match operand with
    | .imm (width := w) bits => some (Word.mk w bits)
    | .value _ => none
  evalPure inst.op args

set_option exponentiation.threshold 65535
set_option maxRecDepth 4096
"#,
    );
    let mut add = |op, args: Vec<Bits>| {
        let widths = args.iter().map(Bits::width).collect::<Vec<_>>();
        let refs = args.iter().collect::<Vec<_>>();
        let mut expected = Vec::new();
        eval_pure(&op, &refs, &mut expected).unwrap();
        writeln!(assertions, "-- {op:?} {args:?}").unwrap();
        write!(assertions, "example : observed {} = some [", insts.len()).unwrap();
        for (i, word) in expected.iter().enumerate() {
            if i != 0 {
                assertions.push_str(", ");
            }
            write!(assertions, "Word.ofNat {} {word}", word.width().bits()).unwrap();
        }
        assertions.push_str("] := by decide\n");

        let results = result_widths(&op, &widths)
            .unwrap()
            .into_iter()
            .map(|width| {
                let binding = Binding {
                    id: ValueId(next),
                    width,
                };
                next += 1;
                binding
            })
            .collect();
        insts.push(Inst {
            results,
            op,
            args: args.into_iter().map(Operand::Imm).collect(),
        });
    };

    let w65 = Width::new(65).unwrap();
    let w129 = Width::new(129).unwrap();
    let wmax = Width::new(u16::MAX).unwrap();
    let bv = Bits::from_u64;
    let literal = |width, text| Bits::parse(width, text).unwrap();
    let one = bv(Width::B1, 1);
    let zero = bv(Width::B1, 0);
    let min64 = bv(Width::B64, 1 << 63);
    let min129 = Bits::one_hot(w129, 128).unwrap();
    let wide = literal(w129, "0x100000000000000010000000000000010");
    add(Op::Const(wide.clone()), vec![]);

    for &op in Unary::ALL {
        for input in [&zero, &one, &bv(Width::B64, 0), &min64, &bv(w129, 0), &wide] {
            add(Op::Unary(op), vec![input.clone()]);
        }
    }

    // Inline and wide zero divisors, signed minimum divided by -1, signed
    // truncation, shift boundaries, and a count with nonzero bits above bit 64.
    for (a, b) in [
        (bv(Width::B8, 251), bv(Width::B8, 2)),
        (bv(Width::B5, 17), bv(Width::B5, 4)),
        (bv(Width::B5, 17), bv(Width::B5, 5)),
        (bv(Width::B8, 11), bv(Width::B8, 0)),
        (min64.clone(), bv(Width::B64, 0)),
        (min64.clone(), bv(Width::B64, u64::MAX)),
        (bv(w129, 7), bv(w129, 0)),
        (min129.clone(), bv(w129, 0)),
        (min129.clone(), Bits::low_ones(w129, 129)),
        (wide.clone(), bv(w129, 3)),
        (wide.clone(), min129.clone()),
    ] {
        for &op in Binary::ALL {
            add(Op::Binary(op), vec![a.clone(), b.clone()]);
        }
    }
    add(Op::Binary(Binary::Shl), vec![bv(wmax, 1), bv(wmax, 63)]);
    add(Op::Binary(Binary::Sub), vec![bv(wmax, 2), bv(wmax, 1)]);
    add(Op::Unary(Unary::Clz), vec![bv(wmax, 1)]);
    add(Op::Unary(Unary::Ctz), vec![bv(wmax, 16)]);

    for op in [Op::Adc, Op::Sbb] {
        for (a, b, input) in [
            (one.clone(), one.clone(), zero.clone()),
            (one.clone(), one.clone(), one.clone()),
            (
                bv(Width::B64, (1 << 63) - 1),
                bv(Width::B64, 0),
                one.clone(),
            ),
            (min64.clone(), bv(Width::B64, 0), one.clone()),
            (min129.clone(), min129.clone(), zero.clone()),
            (min129.clone(), bv(w129, 0), one.clone()),
            (Bits::low_ones(w129, 129), bv(w129, 0), one.clone()),
            (bv(w129, 0), bv(w129, 0), one.clone()),
        ] {
            add(op.clone(), vec![a, b, input]);
        }
    }
    add(Op::Select, vec![one.clone(), wide.clone(), min129.clone()]);
    add(Op::Select, vec![zero, wide.clone(), min129]);
    add(Op::Extract { lo: 63, width: w65 }, vec![wide.clone()]);
    add(
        Op::Extract {
            lo: 128,
            width: Width::B1,
        },
        vec![wide.clone()],
    );
    add(Op::Trunc(w65), vec![wide]);
    add(Op::ZExt(w129), vec![one.clone()]);
    add(Op::SExt(w129), vec![one]);
    add(Op::Concat, vec![Bits::one_hot(w65, 64).unwrap(), min64]);

    let w72 = Width::new(72).unwrap();
    let w130 = Width::new(130).unwrap();
    add(
        Op::LaneMap {
            lane: Width::B3,
            op: Binary::Add,
        },
        vec![
            literal(w72, "0xabcdef0123456789ab"),
            literal(w72, "0x56789abcdef0123456"),
        ],
    );
    add(
        Op::LaneMap {
            lane: w65,
            op: Binary::SDiv,
        },
        vec![
            literal(w130, "0x20000000000000001ffffffffffffffff"),
            bv(w130, 3),
        ],
    );
    let w24 = Width::new(24).unwrap();
    let w80 = Width::new(80).unwrap();
    add(Op::ByteSelect, vec![bv(w24, 0xabcd12), bv(w24, 0x000302)]);
    add(
        Op::ByteSelect,
        vec![
            Bits::from_le_bytes(w80, &[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
            Bits::from_le_bytes(w80, &[9, 10, 4, 3, 2, 1, 0, 255, 8, 4]),
        ],
    );

    let function = Function {
        name: "pure oracle".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts,
            term: Term::Return(vec![]),
        }],
    };
    let source = ir_lean::export(&function).unwrap() + ir_lean::SEMANTICS;
    assertions.push_str(
        r#"
-- Even an oversized host mapping cannot make an access span 2^64.
example : (readMem [(2 ^ 64 - 1, [7, 8])] ⟨8, .little, 1⟩ (2 ^ 64 - 1)).map (fun w => w.bits.toNat) = some 7 := by decide
example : readMem [(2 ^ 64 - 1, [7, 8])] ⟨16, .little, 1⟩ (2 ^ 64 - 1) = none := by decide
example : writeMem [(2 ^ 64 - 1, [7, 8])] ⟨16, .little, 1⟩ (2 ^ 64 - 1) (Word.ofNat 16 0) = none := by decide
-- Malformed syntax and operations outside the integer model are not evaluated.
private def x8 := Word.ofNat 8 1
private def x16 := Word.ofNat 16 1
private def x1 := Word.ofNat 1 1
example : evalPure (.unary .not) [] = none := rfl
example : evalPure (.unary .not) [Word.ofNat 0 0] = none := rfl
example : evalPure (.binary .add) [x8, x16] = none := rfl
example : evalPure .adc [x8, x8, x8] = none := rfl
example : evalPure .select [x8, x8, x8] = none := rfl
example : evalPure .select [x1, x8, x16] = none := rfl
example : evalPure (.extract 7 2) [x8] = none := rfl
example : evalPure .concat [Word.ofNat 65535 1, x1] = none := rfl
example : evalPure (.zext 7) [x8] = none := rfl
example : evalPure (.sext 7) [x8] = none := rfl
example : evalPure (.trunc 9) [x8] = none := rfl
example : evalPure (.laneMap 2 .eq) [x8, x8] = none := rfl
example : evalPure (.laneMap 3 .and) [x8, x8] = none := rfl
example : evalPure .byteSelect [x1, x1] = none := rfl
example : evalPure (.event (.readInput 0 8)) [] = none := rfl
example : evalPure (.event (.trap .unimplemented)) [] = none := rfl
example : evalPure (.fp {kind := .add, format := .f32, policy := {
    daz := false, ftz := false, nan := .first, tininess := .after, trapSubnormal := false }})
    [Word.ofNat 32 0, Word.ofNat 32 0, Word.ofNat 3 0] = none := rfl
"#,
    );
    common::check(&source, &assertions);
}
