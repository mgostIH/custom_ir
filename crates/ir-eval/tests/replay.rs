use ir_core::{ast::*, provenance::*};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step, memory::Ram};

fn imm(w: Width, n: u64) -> Operand {
    Operand::Imm(Bits::from_u64(w, n))
}
fn v(n: u32) -> Operand {
    Operand::Value(ValueId(n))
}
fn inst(binds: &[(u32, Width)], op: Op, args: Vec<Operand>) -> Inst {
    Inst {
        op,
        args,
        results: binds
            .iter()
            .map(|&(n, width)| Binding {
                id: ValueId(n),
                width,
            })
            .collect(),
    }
}
fn edge(n: u32, args: Vec<Operand>) -> Edge {
    Edge {
        block: BlockId(n),
        args,
    }
}
fn function(blocks: Vec<Block>, returns: Vec<Width>) -> Function {
    Function {
        name: "replay".into(),
        params: vec![],
        blocks,
        returns,
    }
}

#[derive(Default)]
struct Bus {
    ram: Ram,
    trace: Vec<&'static str>,
    device: u64,
}
impl MachineEnv for Bus {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        self.trace.push(match e {
            Event::ReadReg(..) => "reg?",
            Event::WriteReg(..) => "reg!",
            Event::ReadMem(..) => "mem?",
            Event::WriteMem(..) => "mem!",
            Event::ReadInput(..) => "input?",
            Event::Trap(_) => "trap",
            Event::Barrier(_) => "barrier",
            Event::DeviceRead(..) => "io?",
            Event::DeviceWrite(..) => "io!",
        });
        match e {
            Event::DeviceRead(7, w) => Ok(Some(Bits::from_u64(w, self.device))),
            Event::DeviceWrite(7, b) => {
                self.device = b.low_u64();
                Ok(None)
            }
            Event::Trap(TrapReason::Arch(11)) => {
                self.device += 1;
                Ok(None)
            }
            Event::Trap(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) => {
                Err("unexpected test device or trap".into())
            }
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Barrier(_) => self.ram.event(e),
        }
    }
}
#[test]
fn replay_respects_register_flags_memory_endianness_and_order() -> Result<(), String> {
    let (b1, b16) = (Width::B1, Width::B16);
    let a = Access {
        width: b16,
        endian: Endian::Big,
        align: 2,
    };
    let addr = imm(Width::B64, 0x8002);
    let f = function(
        vec![Block {
            params: vec![],
            insts: vec![
                inst(&[(0, b16)], Op::ReadReg(RegId(3), b16), vec![]),
                inst(
                    &[(1, b16), (2, b1), (3, b1)],
                    Op::Adc,
                    vec![v(0), imm(b16, 0), imm(b1, 1)],
                ),
                inst(&[], Op::WriteReg(RegId(4), b1), vec![v(2)]),
                inst(&[], Op::WriteReg(RegId(5), b1), vec![v(3)]),
                inst(&[], Op::WriteMem(a), vec![addr.clone(), v(1)]),
                inst(&[], Op::Barrier(BarrierReason::Arch(3)), vec![]),
                inst(
                    &[(4, b16)],
                    Op::ReadMem(Access {
                        endian: Endian::Little,
                        ..a
                    }),
                    vec![addr],
                ),
                inst(&[], Op::DeviceWrite(7, b16), vec![v(4)]),
                inst(&[], Op::Trap(TrapReason::Arch(11)), vec![]),
                inst(&[(5, b16)], Op::DeviceRead(7, b16), vec![]),
                inst(&[], Op::WriteReg(RegId(3), b16), vec![v(5)]),
            ],
            term: Term::Return(vec![v(5)]),
        }],
        vec![b16],
    );
    let exec = Executable::new(&f)?;
    for _ in 0..2 {
        let mut bus = Bus {
            ram: Ram {
                base: 0x8000,
                bytes: vec![0xff; 6],
                ..Ram::default()
            },
            ..Bus::default()
        };
        bus.ram.regs.insert(RegId(3), Bits::from_u64(b16, 32767));
        let mut machine = exec.start(&[])?;
        assert_eq!(
            machine.step(&mut bus)?,
            Step::Advanced(Site::Inst(BlockId(0), 0))
        );
        assert_eq!(bus.trace, ["reg?"]);
        assert_eq!(
            machine.run(&mut bus, 20)?,
            Exit::Return(vec![Bits::from_u64(b16, 129)])
        );
        assert_eq!(
            bus.trace,
            [
                "reg?", "reg!", "reg!", "mem!", "barrier", "mem?", "io!", "trap", "io?", "reg!"
            ]
        );
        assert_eq!(bus.ram.bytes, [0xff, 0xff, 0x80, 0, 0xff, 0xff]);
        for (reg, value) in [(3, 129), (4, 0), (5, 1)] {
            assert_eq!(bus.ram.regs[&RegId(reg)].low_u64(), value);
        }
    }
    Ok(())
}
#[test]
fn loop_edges_copy_in_parallel_and_calls_suspend() -> Result<(), String> {
    let (b, w) = (Width::B1, Width::B32);
    let binds = |id, width| Binding {
        id: ValueId(id),
        width,
    };
    let f = function(
        vec![
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Jump(edge(1, vec![imm(w, 7), imm(w, 3), imm(b, 1)])),
            },
            Block {
                params: vec![binds(0, w), binds(1, w), binds(2, b)],
                insts: vec![],
                term: Term::BranchIf {
                    cond: v(2),
                    yes: edge(1, vec![v(1), v(0), imm(b, 0)]),
                    no: edge(2, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Call {
                    context: imm(w, 4),
                    target: v(1),
                    continuation: edge(3, vec![]),
                },
            },
            Block {
                params: vec![],
                insts: vec![],
                term: Term::IndirectJump {
                    context: imm(w, 2),
                    target: v(0),
                },
            },
        ],
        vec![],
    );
    let mut m = Executable::new(&f)?.start(&[])?;
    let mut env = Ram::default();
    assert_eq!(
        m.run(&mut env, 10)?,
        Exit::Call(Address {
            context: ContextId(4),
            pc: 7
        })
    );
    assert_eq!(
        m.run(&mut env, 1)?,
        Exit::IndirectJump(Address {
            context: ContextId(2),
            pc: 3
        })
    );
    assert!(m.step(&mut env).is_err());
    Ok(())
}
#[test]
fn misaligned_write_is_atomic_and_fault_is_not_replayed() -> Result<(), String> {
    let a = Access {
        width: Width::B32,
        align: 4,
        endian: Endian::Little,
    };
    let f = function(
        vec![Block {
            params: vec![],
            insts: vec![inst(
                &[],
                Op::WriteMem(a),
                vec![imm(Width::B32, 1), imm(Width::B32, 0)],
            )],
            term: Term::TrapExit(TrapReason::Arch(19)),
        }],
        vec![],
    );
    let mut bus = Bus {
        ram: Ram {
            bytes: vec![0xab; 8],
            ..Ram::default()
        },
        ..Bus::default()
    };
    let mut m = Executable::new(&f)?.start(&[])?;
    assert!(m.run(&mut bus, 2).is_err());
    assert!(m.run(&mut bus, 2).is_err());
    assert_eq!(bus.trace, ["mem!"]);
    assert_eq!(bus.ram.bytes, [0xab; 8]);
    let f = function(
        vec![Block {
            params: vec![],
            insts: vec![],
            term: Term::TrapExit(TrapReason::Arch(19)),
        }],
        vec![],
    );
    assert_eq!(
        Executable::new(&f)?.start(&[])?.run(&mut bus, 1)?,
        Exit::Trap(TrapReason::Arch(19))
    );
    Ok(())
}

#[test]
fn replay_keeps_trap_events_and_exits_distinct() -> Result<(), String> {
    #[derive(Default)]
    struct Host {
        traps: Vec<TrapReason>,
        barriers: Vec<BarrierReason>,
    }

    impl MachineEnv for Host {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::Trap(reason) => self.traps.push(reason),
                Event::Barrier(reason) => self.barriers.push(reason),
                Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadMem(..)
                | Event::WriteMem(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..) => return Err(format!("unexpected event {event:?}")),
            }
            Ok(None)
        }
    }

    use BarrierReason::Fence;
    use TrapReason::{Arch, FpControlState, FpRoundingMode, FpSubnormal, Unimplemented};
    for (trap, exit, barrier) in [
        (Unimplemented, Arch(1), Fence),
        (FpSubnormal, Arch(2), BarrierReason::Arch(0)),
        (FpRoundingMode, Arch(3), Fence),
        (FpControlState, FpControlState, Fence),
        (Arch(1), Unimplemented, BarrierReason::Arch(0)),
        (Arch(2), FpSubnormal, Fence),
        (Arch(3), FpRoundingMode, BarrierReason::Arch(0)),
    ] {
        let f = function(
            vec![Block {
                params: vec![],
                insts: vec![
                    inst(&[], Op::Barrier(barrier), vec![]),
                    inst(&[], Op::Trap(trap), vec![]),
                ],
                term: Term::TrapExit(exit),
            }],
            vec![],
        );
        let mut host = Host::default();
        assert_eq!(
            Executable::new(&f)?.start(&[])?.run(&mut host, 3)?,
            Exit::Trap(exit)
        );
        assert_eq!(host.traps, [trap]);
        assert_eq!(host.barriers, [barrier]);
    }
    Ok(())
}

#[test]
fn interrupted_publication_cannot_restore_an_invalid_carrier() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::observation::*;
    #[derive(Default)]
    struct StatusHost {
        state: ir_eval::ObservationState,
        ram: Ram,
        fail: bool,
    }
    impl MachineEnv for StatusHost {
        fn observations(&mut self) -> Option<&mut ir_eval::ObservationState> { Some(&mut self.state) }
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            let value = self.ram.event(e)?;
            if self.fail { Err("write interrupted".into()) } else { Ok(value) }
        }
    }
    let slot = StatusSlot::new(2)?;
    let reg = RegId(0xf040);
    let layout = ReplayLayout::new([StatusBinding::new(slot, reg)], [])?;
    let put = ir_core::text::parse("fn @set() -> () {
entry:
 write_status[2] 1:bv1, 1:bv1
 ret
}")?;
    let read = ir_core::text::parse("fn @read() -> bv1 {
entry:
 require_valid[2]
 %r:bv1 = read_reg[61504, bv1]
 ret %r
}")?;
    let write = Executable::bind(&put, Some(&layout))?;
    let read = Executable::bind(&read, Some(&layout))?;
    let mut host = StatusHost { fail: true, ..Default::default() };
    assert_eq!(write.start(&[])?.run(&mut host, 4), Err("write interrupted".into()));
    assert!(!host.state.valid(slot));
    assert_eq!(host.ram.regs.len(), 1);
    host.fail = false;
    assert_eq!(read.start(&[])?.run(&mut host, 4)?, Exit::Trap(TrapReason::Unimplemented));
    let mut frame = write.start(&[])?;
    frame.step(&mut host)?;
    assert!(host.state.valid(slot));
    assert_eq!(read.start(&[])?.run(&mut host, 4)?, Exit::Return(vec![Bits::from_u64(Width::B1, 1)]));
    Ok(())
}
