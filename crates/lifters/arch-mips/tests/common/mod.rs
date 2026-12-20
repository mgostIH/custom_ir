use arch_common::{Lifter, Window};
use arch_common::registers::mips::{MIPS, PC};
use arch_mips::Vr4300;
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step, memory::Ram};

pub fn run(words: &[u32], regs: &[(u16, u64)], ram: &[u8]) -> Result<(Exit, Ram), String> {
    run_observed(words, regs, ram, |_| {})
}

pub fn run_observed(
    words: &[u32],
    regs: &[(u16, u64)],
    ram: &[u8],
    observe: impl FnMut(Event<'_>),
) -> Result<(Exit, Ram), String> {
    run_observed_in_context(MIPS, words, regs, ram, observe)
}

pub fn run_observed_in_context(
    context: ContextId,
    words: &[u32],
    regs: &[(u16, u64)],
    ram: &[u8],
    observe: impl FnMut(Event<'_>),
) -> Result<(Exit, Ram), String> {
    struct Host<F> {
        ram: Ram,
        observe: F,
    }

    impl<F: FnMut(Event<'_>)> MachineEnv for Host<F> {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            (self.observe)(e);
            if matches!(e, Event::Trap(_)) {
                Ok(None)
            } else {
                self.ram.event(e)
            }
        }
    }
    let mut host = Host {
        ram: Ram {
            base: 0x2000,
            bytes: ram.to_vec(),
            ..Ram::default()
        },
        observe,
    };
    for desc in (0..).map(RegId).map_while(|r| Vr4300.register(r)) {
        host.ram.regs.insert(
            desc.id,
            Bits::from_u64(desc.width, if desc.id == PC { 0x1000 } else { 0 }),
        );
    }
    for &(r, n) in regs {
        let id = RegId(r);
        let width = Vr4300.register(id).ok_or("invalid MIPS register")?.width;
        host.ram.regs.insert(id, Bits::from_u64(width, n));
    }
    let bytes: Vec<_> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
    let unit = Vr4300.lift(Window {
        address: Address {
            context,
            pc: 0x1000,
        },
        bytes: &bytes,
    })?;
    let mut machine = Executable::new(&unit.function)?.start(&[])?;
    for _ in 0..2048 {
        if let Step::Exit(exit) = machine.step(&mut host)? {
            return Ok((exit, host.ram));
        }
    }
    Err("single MIPS bundle exceeded step budget".into())
}
