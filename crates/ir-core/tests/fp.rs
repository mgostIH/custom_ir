#![allow(clippy::unwrap_used)]

use ir_core::ast::{
    Binding, Block, FpFormat, FpInst, FpKind, FpPolicy, Function, Inst, NanPolicy, Op, Operand,
    Term, Tininess, ValueId, Width,
};
use ir_core::text::parse;
use ir_core::verify::{result_widths, verify};

fn single_inst(op: Op, args: &[Width], results: &[Width]) -> Function {
    let mut ids = (0..).map(ValueId);
    let mut bind = |width: &Width| Binding {
        id: ids.next().unwrap(),
        width: *width,
    };
    let params: Vec<_> = args.iter().map(&mut bind).collect();
    let bindings: Vec<_> = results.iter().map(bind).collect();
    let term = Term::Return(bindings.iter().map(|b| Operand::Value(b.id)).collect());
    let args = params.iter().map(|b| Operand::Value(b.id)).collect();
    Function {
        name: "fp".into(),
        params,
        returns: results.to_vec(),
        blocks: vec![Block {
            params: Vec::new(),
            insts: vec![Inst {
                op,
                args,
                results: bindings,
            }],
            term,
        }],
    }
}

#[test]
fn all_fp_signatures_roundtrip_for_both_formats_and_all_policies() {
    let nan_policies = [
        NanPolicy::First,
        NanPolicy::FirstNegative,
        NanPolicy::Canonical,
    ];
    for (format, float) in [(FpFormat::F32, Width::B32), (FpFormat::F64, Width::B64)] {
        for (bits, nan) in (0..16).flat_map(|bits| nan_policies.map(|nan| (bits, nan))) {
            let policy = FpPolicy {
                daz: bits & 1 != 0,
                ftz: bits & 2 != 0,
                trap_subnormal: bits & 4 != 0,
                nan,
                tininess: if bits & 8 == 0 {
                    Tininess::After
                } else {
                    Tininess::Before
                },
            };
            let check = |kind, args: &[Width], result| {
                let op = Op::Fp(FpInst {
                    kind,
                    format,
                    policy,
                });
                let results = [result, Width::B5];
                assert_eq!(result_widths(&op, args).unwrap(), results, "{op:?}");
                let function = single_inst(op, args, &results);
                verify(&function).unwrap();
                let text = function.to_string();
                assert_eq!(parse(&text).unwrap(), function, "{text}");
            };
            let binary = [float, float, Width::B3];
            let unary = [float, Width::B3];
            for kind in [FpKind::Add, FpKind::Sub, FpKind::Mul, FpKind::Div] {
                check(kind, &binary, float);
            }
            for kind in [FpKind::Eq, FpKind::Lt, FpKind::Le, FpKind::Unordered] {
                check(kind, &binary, Width::B1);
            }
            check(FpKind::Sqrt, &unary, float);
            check(FpKind::Fma, &[float, float, float, Width::B3], float);
            check(FpKind::Convert(FpFormat::F32), &unary, Width::B32);
            check(FpKind::Convert(FpFormat::F64), &unary, Width::B64);
            for signed in [false, true] {
                for width in [Width::B1, Width::new(7).unwrap(), Width::B64] {
                    check(FpKind::ToInt { width, signed }, &unary, width);
                    check(
                        FpKind::FromInt { width, signed },
                        &[width, Width::B3],
                        float,
                    );
                }
            }
        }
    }
}

#[test]
fn prints_four_operand_fma_and_source_first_conversions() {
    let source = "\
fn @fp(%0: bv32, %1: bv32, %2: bv32, %3: bv3) -> (bv32, bv5) {
  bb0:
    %4: bv32, %5: bv5 = ffma[f32, ieee] %0, %1, %2, %3
    %6: bv16, %7: bv5 = ftoi[f32, signed, bv16, ieee] %4, %3
    %8: bv64, %9: bv5 = itof[unsigned, bv16, f64, ieee] %6, %3
    %10: bv32, %11: bv5 = fconvert[f64, f32, daz=on, ftz=off, nan=canonical, tininess=before, trap_subnormal=on] %8, %3
    ret %10, %11
}
";
    let function = parse(source).unwrap();
    verify(&function).unwrap();
    assert_eq!(function.to_string(), source);
}

fn fp_body(instruction: &str) -> String {
    format!(
        "fn @fp(%a: bv32, %b: bv32, %c: bv32, %d: bv64, %i: bv16, %rm: bv3) -> () {{\n  bb0:\n    {instruction}\n    ret\n}}\n"
    )
}

#[test]
fn rejects_malformed_fp_attributes() {
    for (attrs, expected) in [
        ("fadd[f16, ieee]", "`f32` or `f64`"),
        ("fconvert[f32, bv64, ieee]", "`f32` or `f64`"),
        ("itof[f64, unsigned, bv16, ieee]", "`signed` or `unsigned`"),
        ("ftoi[f32, signed, bv0, ieee]", "a bitvector type"),
        ("fadd[f32, daz=maybe]", "`on` or `off`"),
        (
            "fadd[f32, daz=on, ftz=off, nan=last]",
            "`first`, `first_negative`, or `canonical`",
        ),
        (
            "fadd[f32, daz=on, ftz=off, nan=first, tininess=always]",
            "`before` or `after`",
        ),
        ("fadd[f32, ieee, daz=on]", "expected \u{22}]\u{22}"),
    ] {
        let error = parse(&fp_body(attrs)).unwrap_err();
        assert!(error.contains(expected), "{attrs}: {error}");
    }
}

#[test]
fn rejects_wrong_fp_operand_and_result_signatures() {
    for (instruction, expected) in [
        (
            "%r: bv32, %f: bv5 = ffma[f32, ieee] %a, %b, %rm",
            "expected 4 operand(s), found 3",
        ),
        (
            "%r: bv32, %f: bv5 = ffma[f32, ieee] %a, %b, %c, %rm, %rm",
            "expected 4 operand(s), found 5",
        ),
        (
            "%r: bv32, %f: bv5 = ffma[f32, ieee] %a, %b, %d, %rm",
            "expected bv32, found bv64",
        ),
        (
            "%r: bv32, %f: bv5 = ffma[f32, ieee] %a, %b, %rm, %c",
            "expected bv32, found bv3",
        ),
        (
            "%r: bv32, %f: bv5 = fsqrt[f32, ieee] %a, 0:bv2",
            "expected bv3, found bv2",
        ),
        (
            "%r: bv32 = fadd[f32, ieee] %a, %b, %rm",
            "expected 2 result(s), found 1",
        ),
        (
            "%r: bv32, %f: bv1 = fadd[f32, ieee] %a, %b, %rm",
            "result 1: expected bv5, found bv1",
        ),
        (
            "%f: bv5, %r: bv32 = fadd[f32, ieee] %a, %b, %rm",
            "result 0: expected bv32, found bv5",
        ),
        (
            "%r: bv32, %f: bv5 = flt[f32, ieee] %a, %b, %rm",
            "result 0: expected bv1, found bv32",
        ),
        (
            "%r: bv64, %f: bv5 = fconvert[f32, f64, ieee] %d, %rm",
            "expected bv32, found bv64",
        ),
        (
            "%r: bv32, %f: bv5 = fconvert[f32, f64, ieee] %a, %rm",
            "result 0: expected bv64, found bv32",
        ),
        (
            "%r: bv32, %f: bv5 = ftoi[f32, signed, bv16, ieee] %a, %rm",
            "result 0: expected bv16, found bv32",
        ),
        (
            "%r: bv64, %f: bv5 = itof[unsigned, bv16, f64, ieee] %a, %rm",
            "expected bv16, found bv32",
        ),
        (
            "%r: bv65, %f: bv5 = ftoi[f64, signed, bv65, ieee] %d, %rm",
            "requires 1..=64 bits, found bv65",
        ),
        (
            "%r: bv64, %f: bv5 = itof[unsigned, bv65, f64, ieee] 0:bv65, %rm",
            "requires 1..=64 bits, found bv65",
        ),
    ] {
        let function = parse(&fp_body(instruction)).unwrap();
        let error = verify(&function).unwrap_err();
        assert!(error.contains(expected), "{instruction}: {error}");
        assert_eq!(parse(&function.to_string()).unwrap(), function);
    }
}

#[test]
fn reserved_rounding_modes_are_runtime_faults_not_signature_errors() {
    let function = parse(&fp_body("%r: bv32, %f: bv5 = fsqrt[f32, ieee] %a, 7:bv3")).unwrap();
    verify(&function).unwrap();
}
