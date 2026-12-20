use ir_core::{MemoryContract, ast::*, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{canonical_body, optimize_with_contract};

struct Host {
    ram: Ram,
    log: Vec<&'static str>,
    fault: bool,
}
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        match e {
            Event::ReadReg(..) => self.log.push("reg?"),
            Event::WriteReg(..) => self.log.push("reg!"),
            Event::ReadMem(..) => {
                self.log.push("mem?");
                if self.fault {
                    return Err("bus fault".into());
                }
            }
            Event::WriteMem(..) => self.log.push("mem!"),
            Event::ReadInput(7, Width::B8) => {
                self.log.push("input?");
                return if self.fault {
                    Err("input unavailable".into())
                } else {
                    Ok(Some(Bits::from_u64(Width::B8, 42)))
                };
            }
            Event::Barrier(..)
            | Event::Trap(..)
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => panic!("unexpected {e:?}"),
        }
        self.ram.event(e)
    }
}
#[test]
fn ordinary_memory_never_clobbers_and_precise_commits_only_dirty_registers() -> Result<(), String> {
    let f = parse(
        "fn @access() -> bv8 {\n bb0:\n %start: bv8 = read_reg[0, bv8]\n %v: bv8 = add %start, 1:bv8\n write_reg[0, bv8] %v\n %load: bv8 = read_mem[bv8, le, align=1] 0:bv32\n %cached: bv8 = read_reg[0, bv8]\n write_mem[bv8, le, align=1] 1:bv32, %cached\n %again: bv8 = read_reg[0, bv8]\n write_reg[0, bv8] %load\n ret %again\n }",
    )?;
    for contract in [MemoryContract::Normal, MemoryContract::PreciseFaults] {
        let optimized = ir_passes::canonical_body(&f, &ir_passes::ObservationContract::canonical(contract, ir_passes::HostBus::GenericBus))?;
        if contract == MemoryContract::Normal {
            assert_eq!(optimized, canonical_body(&f, &ir_passes::CANONICAL)?);
        }
        for fault in [false, true] {
            let mut h = Host {
                ram: Ram {
                    bytes: vec![42, 0],
                    ..Default::default()
                },
                log: vec![],
                fault,
            };
            h.ram.regs.insert(RegId(0), Bits::from_u64(Width::B8, 5));
            let exit = Executable::new(&optimized)?.start(&[])?.run(&mut h, 100);
            let precise = contract == MemoryContract::PreciseFaults;
            if fault {
                assert!(exit.is_err());
                assert_eq!(h.ram.regs[&RegId(0)].low_u64(), if precise { 6 } else { 5 });
            } else {
                assert_eq!(exit?, Exit::Return(vec![Bits::from_u64(Width::B8, 6)]));
                assert_eq!(h.ram.bytes, [42, 6]);
                assert_eq!(h.ram.regs[&RegId(0)].low_u64(), 42);
            }
            let mut expected = vec!["reg?"];
            if precise {
                expected.push("reg!");
            }
            expected.push("mem?");
            if !fault {
                expected.extend(["mem!", "reg!"]);
            }
            assert_eq!(h.log, expected);
        }
    }
    Ok(())
}

#[test]
fn inputs_preserve_cached_registers_and_expose_precise_fault_snapshots() -> Result<(), String> {
    let f = parse(
        "fn @inputs() -> (bv8, bv8) {
        bb0:
            write_reg[0, bv8] 6:bv8
            %unused: bv8 = read_input[7, bv8]
            %value: bv8 = read_input[7, bv8]
            %cached: bv8 = read_reg[0, bv8]
            ret %cached, %value
        }",
    )?;
    for contract in [MemoryContract::Normal, MemoryContract::PreciseFaults] {
        let optimized = optimize_with_contract(&f, contract)?;
        let exec = Executable::new(&optimized)?;
        let precise = contract == MemoryContract::PreciseFaults;
        for fault in [false, true] {
            let mut h = Host {
                ram: Ram::default(),
                log: vec![],
                fault,
            };
            h.ram.regs.insert(RegId(0), Bits::from_u64(Width::B8, 5));
            let exit = exec.start(&[])?.run(&mut h, 100);
            if fault {
                assert_eq!(exit, Err("input unavailable".into()));
                assert_eq!(h.ram.regs[&RegId(0)].low_u64(), if precise { 6 } else { 5 });
                if precise {
                    assert_eq!(h.log, ["reg!", "input?"]);
                } else {
                    assert_eq!(h.log, ["input?"]);
                }
            } else {
                let values = [6, 42].map(|value| Bits::from_u64(Width::B8, value));
                assert_eq!(exit?, Exit::Return(values.to_vec()));
                assert_eq!(h.ram.regs[&RegId(0)].low_u64(), 6);
                assert_eq!(
                    h.log,
                    if precise {
                        ["reg!", "input?", "input?"]
                    } else {
                        ["input?", "input?", "reg!"]
                    }
                );
            }
        }
    }
    Ok(())
}
