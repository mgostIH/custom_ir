use ir_core::{ast::*, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::canonicalize;

fn val(n: u64) -> Bits {
    Bits::from_u64(Width::B32, n)
}
#[derive(Default)]
struct Host {
    ram: Ram,
    observed: Vec<u64>,
    fail: bool,
}
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::DeviceWrite(..) | Event::Barrier(_)) {
            let before = self.ram.regs[&RegId(0)].low_u64();
            self.observed.push(before);
            self.ram.regs.insert(RegId(0), val(before + 100));
            if self.fail {
                return Err("bus fault".into());
            }
            Ok(None)
        } else {
            self.ram.event(e)
        }
    }
}
type Outcome = (
    Result<Exit, String>,
    Vec<u64>,
    std::collections::BTreeMap<RegId, Bits>,
);
fn eval(f: &Function, args: &[Bits], fail: bool) -> Result<Outcome, String> {
    let mut h = Host {
        fail,
        ..Host::default()
    };
    h.ram.regs.insert(RegId(0), val(9));
    let x = Executable::new(f)?.start(args)?.run(&mut h, 1000);
    Ok((x, h.observed, h.ram.regs))
}
#[test]
fn external_observer_sees_latest_value_and_may_clobber_it() -> Result<(), String> {
    let f = parse(
        "fn @host(%n: bv32) -> bv32 {
     bb0:
        write_reg[0, bv32] 3:bv32
        write_reg[0, bv32] %n
        device_write[3, bv32] %n
        %r: bv32 = read_reg[0, bv32]
        write_reg[1, bv32] %r
        barrier[1]
        %r2: bv32 = read_reg[0, bv32]
        ret %r2
    }",
    )?;
    let l1 = canonicalize(&f)?;
    for fail in [true, false] {
        let before = eval(&f, &[val(7)], fail)?;
        assert_eq!(eval(&l1, &[val(7)], fail)?, before);
        if fail {
            assert_eq!(before.1, [7]);
            assert!(before.0.is_err());
        } else {
            assert_eq!(before.1, [7, 107]);
            assert_eq!(before.0, Ok(Exit::Return(vec![val(207)])));
        }
    }
    assert_eq!(
        l1.blocks[0]
            .insts
            .iter()
            .filter(|i| matches!(i.op, Op::WriteReg(RegId(0), _)))
            .count(),
        1
    );
    Ok(())
}
#[test]
fn diamond_and_loop_supply_registers_as_parallel_block_arguments() -> Result<(), String> {
    let f = parse(
        "fn @counter(%n: bv32, %start: bv1) -> bv32 {
     bb0:
        br_if %start, left, right
     left:
        write_reg[0, bv32] 10:bv32
        jump loop(0:bv32)
     right:
        write_reg[0, bv32] 2:bv32
        jump loop(0:bv32)
     loop(%i: bv32):
        %acc: bv32 = read_reg[0, bv32]
        %acc2: bv32 = add %acc, 1:bv32
        write_reg[0, bv32] %acc2
        %j: bv32 = add %i, 1:bv32
        %more: bv1 = ult %j, %n
        br_if %more, loop(%j), exit
     exit:
        %final: bv32 = read_reg[0, bv32]
        ret %final
    }",
    )?;
    let l1 = canonicalize(&f)?;
    assert!(l1.blocks.iter().any(|b| b.params.len() >= 2));
    assert!(
        !l1.blocks
            .iter()
            .flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::ReadReg(RegId(0), _)))
    );
    for n in [0, 1, 7, 10] {
        for b in [0, 1] {
            let args = [val(n), Bits::from_u64(Width::B1, b)];
            let before = eval(&f, &args, false)?;
            assert_eq!(eval(&l1, &args, false)?, before);
            assert_eq!(
                before.2[&RegId(0)],
                val(n.max(1) + if b == 1 { 10 } else { 2 })
            );
        }
    }
    Ok(())
}
#[test]
fn partial_join_does_not_invent_or_drop_a_register_value() -> Result<(), String> {
    let f = parse(
        "fn @partial(%pred: bv1) -> bv32 {
      entry:
        br_if %pred, changed, join
      changed:
        write_reg[0, bv32] 17:bv32
        jump join
      join:
        %4294967295: bv32 = read_reg[0, bv32]
        ret %4294967295
    }",
    )?;
    let l1 = canonicalize(&f)?;
    for b in [0, 1] {
        let args = [Bits::from_u64(Width::B1, b)];
        let r = eval(&l1, &args, false)?;
        assert_eq!(r, eval(&f, &args, false)?);
        assert_eq!(
            r.0,
            Ok(Exit::Return(vec![val(if b == 1 { 17 } else { 9 })]))
        );
    }
    Ok(())
}
