#![allow(clippy::unwrap_used)]

use ir_core::ast::{Bits, Block, Function, Operand, Term, Width};
use ir_core::text::parse;
use ir_core::verify::verify;
use ir_lean::export;

fn representative() -> String {
    export(&parse(include_str!("data.ir")).unwrap()).unwrap()
}

fn constant_function(name: &str, width: Width, literal: &str) -> Function {
    Function {
        name: name.into(),
        params: vec![],
        returns: vec![width],
        blocks: vec![Block {
            params: vec![],
            insts: vec![],
            term: Term::Return(vec![Operand::Imm(Bits::parse(width, literal).unwrap())]),
        }],
    }
}

#[test]
fn rejects_unverified_ast_with_the_verifier_diagnostic() {
    let mut function = constant_function("invalid", Width::B8, "1");
    function.returns[0] = Width::B16;
    assert_eq!(
        export(&function).unwrap_err(),
        verify(&function).unwrap_err()
    );
}

#[test]
#[ignore = "requires elan with leanprover/lean4:v4.35.0"]
fn lean_checks_emitted_data() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    fn check(source: &str, assertions: &str) {
        let mut lean = Command::new("elan")
            .args(["run", "leanprover/lean4:v4.35.0", "lean", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = lean.stdin.take().unwrap();
        input.write_all(source.as_bytes()).unwrap();
        input.write_all(assertions.as_bytes()).unwrap();
        drop(input);
        let output = lean.wait_with_output().unwrap();
        assert!(
            output.status.success(),
            "Lean rejected the export:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }

    check(
        &representative(),
        r#"
open CustomIR

example : exportedFunction.name.toList.map Char.toNat =
    [119, 105, 100, 101, 32, 34, 110, 97, 109, 101, 34, 32, 92, 10, 0x202e, 0] := by decide

example : (do
      let block ← exportedFunction.blocks[0]?
      let inst ← block.insts[0]?
      match inst.op with
      | .const (width := n) bits => some (n, bits.toNat)
      | _ => none) = some (129, 0x100000000000000010000000000000001) := rfl

example : (exportedFunction.blocks[0]?.bind fun block => block.insts[3]?) = some {
    results := [{ id := 5, width := 32 }, { id := 6, width := 5 }]
    op := .fp { kind := .convert .f32, format := .f64, policy := {
      daz := true, ftz := false, nan := .firstNegative, tininess := .before, trapSubnormal := true } }
    args := [.imm (BitVec.ofNat 64 1), .value 1]
  } := rfl
"#,
    );
    check(
        &export(&constant_function(
            "\"\\\n\u{10437}",
            Width::new(u16::MAX).unwrap(),
            &format!("0x4{:0>16382}1", ""),
        ))
        .unwrap(),
        r#"
open CustomIR
example : exportedFunction.name.toList.map Char.toNat = [34, 92, 10, 0x10437] := rfl
-- Allow the kernel to reduce BitVec.ofNat's 2^width at the largest IR width.
set_option exponentiation.threshold 65535 in
example : (do
      let block ← exportedFunction.blocks[0]?
      match block.term with
      | .ret [.imm (width := n) bits] => some (n, bits.toNat)
      | _ => none) = some (65535, 2^65534 + 1) := rfl
"#,
    );
}
