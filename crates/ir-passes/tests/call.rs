use ir_core::{ast::*, provenance::Address, text::parse};
use ir_eval::{Executable, Exit, memory::Ram};
use ir_passes::canonical_body;

#[test]
fn a_callee_can_read_and_replace_promoted_registers() -> Result<(), String> {
    let original = parse(
        "fn @caller() -> bv32 {
        bb0:
            write_reg[0, bv32] 18:bv32
            call 1:bv32, 256:bv32, next(4:bv32)
        next(%n: bv32):
            %out: bv32 = read_reg[0, bv32]
            %sum: bv32 = add %out, %n
            ret %sum
    }",
    )?;
    for f in [&original, &canonical_body(&original, &ir_passes::CANONICAL)?] {
        let mut ram = Ram::default();
        let mut machine = Executable::new(f)?.start(&[])?;
        assert_eq!(
            machine.run(&mut ram, 10)?,
            Exit::Call(Address {
                context: ContextId(1),
                pc: 256
            })
        );
        assert_eq!(ram.regs[&RegId(0)].low_u64(), 18);
        ram.regs.insert(RegId(0), Bits::from_u64(Width::B32, 100));
        assert_eq!(
            machine.run(&mut ram, 10)?,
            Exit::Return(vec![Bits::from_u64(Width::B32, 104)])
        );
    }
    Ok(())
}
