use ir_core::{
    ast::{Bits, Width},
    text::parse,
};
use ir_eval::{Executable, Exit, memory::Ram};

#[test]
fn mnemonic_loop_runs_after_roundtrip() -> Result<(), String> {
    let source = "fn @sum_loop(%n: bv32) -> bv32 {
        bb0:
            %zero: bv32 = const 0
            jump bb1(%zero, %zero)
        bb1(%i: bv32, %acc: bv32):
            %cond: bv1 = ult %i, %n
            br_if %cond, bb2, bb3(%acc)
        bb2:
            %acc2: bv32 = add %acc, %i
            %i2: bv32 = add %i, 1:bv32
            jump bb1(%i2, %acc2)
        bb3(%res: bv32):
            ret %res
    }";
    let function = parse(source)?;
    let text = function.to_string();
    let roundtrip = parse(&text)?;
    assert_eq!(roundtrip, function);
    let exe = Executable::new(&roundtrip)?;
    for (n, sum) in [(0, 0), (1, 0), (10, 45), (100, 4950)] {
        assert_eq!(
            exe.start(&[Bits::from_u64(Width::B32, n)])?
                .run(&mut Ram::default(), 1000)?,
            Exit::Return(vec![Bits::from_u64(Width::B32, sum)])
        );
    }
    println!("{text}");
    Ok(())
}
