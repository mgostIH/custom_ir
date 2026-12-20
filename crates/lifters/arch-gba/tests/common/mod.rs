use arch_common::{Lifter, Window};
use arch_common::registers::gba::{C, N, T, THUMB, V, Z};
use arch_gba::{Gba, bus::GbaBus};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

pub fn state() -> Ram {
    let mut ram = Ram {
        base: 0x0200_0000,
        bytes: vec![0; 4096],
        ..Ram::default()
    };
    for id in 0..16 {
        ram.regs.insert(RegId(id), Bits::from_u64(Width::B32, 0));
    }
    for id in [N, Z, C, V, T] {
        ram.regs.insert(id, Bits::from_u64(Width::B1, 0));
    }
    ram
}
pub fn run(code: &[u8], ctx: ContextId, pc: u32, ram: &mut Ram) -> Result<Exit, String> {
    struct Bus<'a>(&'a mut Ram);
    impl MachineEnv for Bus<'_> {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            if let Event::Trap(_) = e {
                Ok(None)
            } else {
                self.0.event(e)
            }
        }
    }
    ram.regs
        .insert(RegId(15), Bits::from_u64(Width::B32, pc.into()));
    ram.regs
        .insert(T, Bits::from_u64(Width::B1, (ctx == THUMB).into()));
    let lifted = Gba.lift(Window {
        address: Address {
            context: ctx,
            pc: pc.into(),
        },
        bytes: code,
    })?;
    Executable::new(&lifted.function)?
        .start(&[])?
        .run(&mut GbaBus { inner: Bus(ram) }, 4096)
}
