use ir_core::ast::*;
use ir_eval::{Event, Executable, MachineEnv, memory::Ram};

#[test]
fn wide_big_endian_load_and_store_are_inverse() -> Result<(), String> {
    let width = Width::new(136).ok_or("width")?;
    let a = Access {
        width,
        endian: Endian::Big,
        align: 1,
    };
    let data: Vec<u8> = (0..17).map(|i| (i * 13 + 19) as u8).collect();
    let mut ram = Ram {
        base: 0x100,
        bytes: data.clone(),
        ..Ram::default()
    };
    let value = ram
        .event(Event::ReadMem(0x100, a))?
        .ok_or("no read value")?;
    assert_eq!(
        value.to_le_bytes(),
        data.iter().rev().copied().collect::<Vec<_>>()
    );
    ram.bytes.fill(0);
    ram.event(Event::WriteMem(0x100, a, &value))?;
    assert_eq!(ram.bytes, data);
    Ok(())
}

#[test]
fn wrong_width_device_read_cannot_replay_or_reach_a_store() -> Result<(), String> {
    struct BadDevice(usize);
    impl MachineEnv for BadDevice {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            self.0 += 1;
            assert_eq!(e, Event::DeviceRead(3, Width::B32));
            Ok(Some(Bits::from_u64(Width::B1, 0)))
        }
    }
    let result = Binding {
        id: ValueId(4),
        width: Width::B32,
    };
    let f = Function {
        name: "host_fault".into(),
        params: vec![],
        returns: vec![],
        blocks: vec![Block {
            params: vec![],
            insts: vec![
                Inst {
                    results: vec![result],
                    op: Op::DeviceRead(3, Width::B32),
                    args: vec![],
                },
                Inst {
                    results: vec![],
                    op: Op::WriteReg(RegId(3), Width::B32),
                    args: vec![Operand::Value(result.id)],
                },
            ],
            term: Term::Return(vec![]),
        }],
    };
    let mut m = Executable::new(&f)?.start(&[])?;
    let mut env = BadDevice(0);
    assert!(m.run(&mut env, 3).is_err());
    assert!(m.step(&mut env).is_err());
    assert_eq!(env.0, 1);
    Ok(())
}
