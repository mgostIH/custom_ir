use std::{
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
};

use ir_core::{
    ast::{Binary, Op, Operand, Term},
    text::parse,
    verify::verify,
};
use serde_json::{Value, json};

struct Temp(PathBuf);

impl Temp {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("custom-ir-opt-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        Self(dir)
    }

    fn write(&self, name: &str, data: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).expect("write IR fixture");
        path
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

use ir_sdk::opt::{Format, Passes, optimize};
fn opt(input: &Path, passes: Passes, format: Format) -> String {
    let source = fs::read_to_string(input).expect("IR");
    let result = optimize(parse(&source).expect("function"), passes).expect("pass pipeline");
    let mut bytes = Vec::new();
    result
        .write(&mut bytes, format)
        .expect("output")
        .into_result()
        .expect("not refuted");
    String::from_utf8(bytes).expect("text")
}
fn json_output(text: &str) -> Value {
    serde_json::from_str(text).expect("IR JSON")
}

#[test]
fn validates_all_enabled_passes_in_pipeline_order() {
    let dir = Temp::new();
    let input = dir.write(
        "mba.ir",
        "\
fn @mba(%a: bv8, %b: bv8) -> bv8 {
entry:
    %identity: bv8 = add %a, 0:bv8
    %xor: bv8 = xor %identity, %b
    %and: bv8 = and %identity, %b
    %twice: bv8 = mul 2:bv8, %and
    %sum: bv8 = add %xor, %twice
    %succ: bv8 = add %a, 1:bv8
    %product: bv8 = mul %a, %succ
    %odd: bv1 = trunc[bv1] %product
    br_if %odd, dead, good
 dead:
    ret 99:bv8
 good:
    ret %sum
}",
    );
    let output = opt(
        &input,
        Passes {
            simplify: true,
            cse: true,
            saturate: true,
            smt_prune: true,
            validate: true,
            ..Default::default()
        },
        Format::Ir,
    );
    let statuses: Vec<_> = output
        .lines()
        .filter(|line| line.ends_with(": Validated"))
        .collect();
    assert_eq!(
        statuses,
        [
            "// Opt simplify: Validated",
            "// Opt cse: Validated",
            "// Opt saturate: Validated",
            "// Opt smt-prune: Validated"
        ]
    );
    let f = parse(&output).expect("diagnostics leave L1 text parseable");
    verify(&f).expect("optimized function verifies");
    assert!(
        !f.blocks
            .iter()
            .any(|b| matches!(b.term, Term::BranchIf { .. })),
        "{output}"
    );
    let args: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| i.op == Op::Binary(Binary::Add)
                && (i.args == args || i.args.iter().rev().eq(args.iter()))),
        "{output}"
    );
}

#[test]
fn unsupported_validation_reports_exact_reason_and_next_pass_gets_its_own_input() {
    let dir = Temp::new();
    let input = dir.write(
        "cycle.ir",
        "\
fn @cycle() -> bv8 {
entry:
    br_if 0:bv1, spin, done
 spin:
    jump spin
 done:
    ret 4:bv8
}",
    );
    let result = json_output(&opt(
        &input,
        Passes {
            simplify: true,
            cse: true,
            validate: true,
            ..Default::default()
        },
        Format::IrJson,
    ));
    assert_eq!(
        result["opt_report"],
        json!({
            "validation_contract": "Normal",
            "passes": [
                {"pass": "simplify", "validation": {
                    "status": "Unsupported", "reason": "left: SAT equivalence requires an acyclic CFG"
                }},
                {"pass": "cse", "validation": {"status": "Validated"}}
            ]
        })
    );
    assert_eq!(
        result["functions"]
            .as_array()
            .expect("exported functions")
            .len(),
        1
    );
    let pseudo = opt(
        &input,
        Passes {
            simplify: true,
            cse: true,
            validate: true,
            ..Default::default()
        },
        Format::Pseudo,
    );
    assert!(
        pseudo.contains(
            "// Opt simplify: Unsupported: left: SAT equivalence requires an acyclic CFG"
        ),
        "{pseudo}"
    );
    assert!(pseudo.contains("// Opt cse: Validated"), "{pseudo}");
}

#[test]
fn pseudo_uses_infix_without_suppressing_machine_state() {
    let dir = Temp::new();
    let input = dir.write(
        "add.ir",
        "fn @sum(%a: bv32, %b: bv32) -> bv32 {
entry:
    %sum: bv32 = add %a, %b
    write_reg[17, bv32] %sum
    ret %sum
}",
    );
    let text = opt(&input, Default::default(), Format::Pseudo);
    assert!(
        text.contains("(%0 + %1)") && text.contains("write_reg[17, bv32] %2"),
        "{text}"
    );
}

#[test]
fn saturation_reports_fixed_point_and_exhausted_budget_in_all_formats() {
    let dir = Temp::new();
    let fixed = dir.write(
        "fixed.ir",
        "fn @fixed(%x: bv8) -> bv8 { entry:\n %out: bv8 = not %x\n ret %out\n}",
    );
    // xor-self exposes a zero e-class; shl-zero-input reaches only the next
    // shift each round. Distinct in-range amounts prevent congruence from
    // collapsing the rest of the chain as soon as the first shift hits zero.
    let mut source =
        String::from("fn @budget(%x: bv32) -> bv32 { entry:\n %z0: bv32 = xor %x, %x\n");
    for i in 1..=24 {
        writeln!(source, " %z{i}: bv32 = shl %z{}, {i}:bv32", i - 1).expect("write shift");
    }
    source.push_str(" ret %z24\n}");
    let exhausted = dir.write("budget.ir", &source);
    for (input, reason) in [(fixed, "fixed_point"), (exhausted, "budget_exhausted")] {
        for format in [Format::Ir, Format::Pseudo] {
            let text = opt(
                &input,
                Passes {
                    saturate: true,
                    ..Default::default()
                },
                format,
            );
            assert!(
                text.contains(&format!("// Opt saturate stop: {reason}")),
                "{text}"
            );
            assert!(!text.contains(": Validated"), "{text}");
        }
        let unvalidated = json_output(&opt(
            &input,
            Passes {
                saturate: true,
                ..Default::default()
            },
            Format::IrJson,
        ));
        let pass = &unvalidated["opt_report"]["passes"][0];
        assert_eq!(
            pass["saturation"],
            json!({"stop_reason": reason,
            "tuple_limited_regions": 0, "iteration_limited_regions": u8::from(reason == "budget_exhausted")})
        );
        assert!(pass.get("validation").is_none());
        let validated = json_output(&opt(
            &input,
            Passes {
                saturate: true,
                validate: true,
                ..Default::default()
            },
            Format::IrJson,
        ));
        assert_eq!(
            validated["opt_report"]["passes"][0]["saturation"],
            pass["saturation"]
        );
        assert_eq!(
            validated["opt_report"]["passes"][0]["validation"]["status"],
            "Validated"
        );
    }
}
