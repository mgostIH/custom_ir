use smoke_ir::Program;

const SUM_LOOP: &str = "\
fn @sum_loop(%n: bv32) -> bv32 {
  entry:
    %one: bv32 = const 1
    %zero: bv32 = xor %one, %one
    %step: bv32 = sub 2:bv32, %one
    jump loop(%zero, %zero)

  loop(%i: bv32, %acc: bv32):
    %more: bv1 = ult %i, %n
    %sum: bv32 = add %acc, %i
    %next: bv32 = add %i, %step
    br_if %more, loop(%next, %sum), done(%acc)

  done(%result: bv32):
    ret %result
}
";

#[test]
fn loop_round_trips_folds_and_runs() -> Result<(), String> {
    let mut program = Program::parse(SUM_LOOP)?;
    let printed = program.to_string();
    print!("{printed}");
    assert_eq!(Program::parse(&printed)?, program);
    let before = program.verify()?;
    let inputs = [(0, 0), (1, 0), (10, 45), (100, 4_950)];
    let original = inputs.map(|(n, _)| before.run(&[n], n as usize + 3));

    program.fold_constants();
    let expected = SUM_LOOP
        .replace("xor %one, %one", "const 0")
        .replace("sub 2:bv32, %one", "const 1");
    assert_eq!(program, Program::parse(&expected)?);
    let folded = program.verify()?;
    for ((n, expected), original) in inputs.into_iter().zip(original) {
        let original = original?;
        assert_eq!(original, expected);
        assert_eq!(folded.run(&[n], n as usize + 3)?, original);
    }
    Ok(())
}

#[test]
fn rejects_invalid_ssa() -> Result<(), String> {
    let cases = [
        (
            "entry: br_if 1:bv1, left, join left: %x: bv32 = const 1 jump join join: ret %x",
            "does not dominate",
        ),
        (
            "entry: %y: bv32 = add %x, 1:bv32 %x: bv32 = const 1 ret %y",
            "does not dominate",
        ),
        ("entry: ret %missing", "undefined value"),
        (
            "entry: jump done done(%x: bv32): ret %x",
            "expects 1 arguments",
        ),
        (
            "entry: jump done(1:bv1) done(%x: bv32): ret %x",
            "expected bv32, found bv1",
        ),
        ("entry: %x: bv1 = const 2 ret 0:bv32", "does not fit bv1"),
        (
            "entry: %x: bv32 = const 1 %x: bv32 = const 2 ret %x",
            "duplicate definition",
        ),
    ];
    for (body, expected) in cases {
        let program = Program::parse(&format!("fn @bad() -> bv32 {{ {body} }}"))?;
        assert!(
            matches!(program.verify(), Err(err) if err.contains(expected)),
            "{body}"
        );
    }
    Ok(())
}

#[test]
fn loop_arguments_are_assigned_in_parallel() -> Result<(), String> {
    let program = Program::parse(
        "fn @swap() -> bv32 {
            entry: jump loop(7:bv32, 3:bv32, 1:bv1)
            done: ret %b
            loop(%a: bv32, %b: bv32, %again: bv1):
                br_if %again, loop(%b, %a, 0:bv1), done
        }",
    )?;
    assert_eq!(program.verify()?.run(&[], 4)?, 7);
    Ok(())
}
