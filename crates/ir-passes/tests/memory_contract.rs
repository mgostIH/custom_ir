use ir_core::{MemoryContract, ast::*, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{canonicalize, canonicalize_with_contract};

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
            Event::Barrier(..)
            | Event::Trap(..)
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
        let optimized = canonicalize_with_contract(&f, contract)?;
        if contract == MemoryContract::Normal {
            assert_eq!(optimized, canonicalize(&f)?);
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
