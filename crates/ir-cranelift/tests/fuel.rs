use ir_core::{
    ast::{Bits, ContextId, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::Native;
use ir_eval::{Exit, memory::Ram};

#[test]
fn fuel_counts_entered_blocks_across_backedges_and_call_resumption() -> Result<(), String> {
    let f = parse(
        "fn @budget() -> bv8 {
        entry:
            jump count(2:bv8)
        count(%n: bv8):
            %zero: bv1 = eq %n, 0:bv8
            %next: bv8 = sub %n, 1:bv8
            br_if %zero, suspend, count(%next)
        suspend:
            call 1:bv32, 123:bv32, resume(1:bv8)
        resume(%arg: bv8):
            jump second(%arg)
        second(%i: bv8):
            %end: bv1 = eq %i, 0:bv8
            %dec: bv8 = sub %i, 1:bv8
            br_if %end, done, second(%dec)
        done:
            write_reg[7, bv8] 42:bv8
            ret 42:bv8
    }",
    )?;
    let native = Native::compile(&f)?;
    let call = Exit::Call(Address {
        context: ContextId(1),
        pc: 123,
    });
    let expected = Bits::from_u64(Width::B8, 42);
    let exhausted = Err("native block budget exhausted".to_owned());
    for first in [0, 4, 5, 11] {
        for resumed in [0, 3, 4, 9] {
            let mut env = Ram::default();
            let mut m = native.start(&[])?;
            let exit = m.run(&mut env, first);
            if first < 5 {
                assert_eq!(exit, exhausted);
                assert_eq!(m.remaining_fuel(), 0);
                assert!(env.regs.is_empty());
                continue;
            }
            assert_eq!(exit?, call);
            assert_eq!(m.remaining_fuel(), first - 5);
            let exit = m.run(&mut env, resumed);
            if resumed < 4 {
                assert_eq!(exit, exhausted);
                assert_eq!(m.remaining_fuel(), 0);
                assert!(env.regs.is_empty());
            } else {
                assert_eq!(exit?, Exit::Return(vec![expected.clone()]));
                assert_eq!(m.remaining_fuel(), resumed - 4);
                assert_eq!(env.regs.get(&RegId(7)), Some(&expected));
            }
        }
    }
    Ok(())
}

#[test]
fn dispatch_failure_trap_and_indirect_exit_publish_fuel() -> Result<(), String> {
    for term in [
        "trap_exit[9]",
        "indirect_jump 1:bv32, 42:bv64",
        "barrier[fence]\n %v: bv8 = read_input[5, bv8]\n ret",
    ] {
        let f = parse(&format!(
            "fn @terminal() -> () {{\nentry:\n jump leave\nleave:\n {term}\n}}"
        ))?;
        let native = Native::compile(&f)?;
        let mut m = native.start(&[])?;
        let outcome = m.run(&mut Ram::default(), 17);
        assert_eq!(outcome.is_err(), term.starts_with("barrier"));
        assert_eq!(m.remaining_fuel(), 15);
    }
    Ok(())
}
