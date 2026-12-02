use arch_common::{Lifted, Lifter, Window};
use arch_x86::{GP, LONG, RIP, SS, X86};
use ir_core::{ast::*, provenance::Address};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const RSP: RegId = RegId(4);
const ENTRY: Address = Address {
    context: LONG,
    pc: 0x4000,
};
struct Host(Ram);
impl MachineEnv for Host {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(e, Event::Trap(_)) {
            Ok(None)
        } else {
            self.0.event(e)
        }
    }
}
fn host(base: u64, sp: u64, data: &[u8]) -> Host {
    Host(Ram {
        base,
        bytes: data.to_vec(),
        regs: [
            (RSP, Bits::from_u64(Width::B64, sp)),
            (RIP, Bits::from_u64(Width::B64, ENTRY.pc)),
        ]
        .into(),
    })
}
fn lift(bytes: &[u8]) -> Result<Lifted, String> {
    X86.lift(Window {
        address: ENTRY,
        bytes,
    })
}
fn exec(unit: &Lifted, host: &mut Host) -> Result<Exit, String> {
    Executable::new(&unit.function)?.start(&[])?.run(host, 256)
}

#[test]
fn call_and_ret_commit_the_return_address_and_stack_cleanup() -> Result<(), String> {
    let mut h = host(0x1000, 0x1010, &[0; 16]);
    let call = lift(&[0xe8, 0xfb, 0x0f, 0, 0])?;
    let meta = call.direct_call.ok_or("missing direct call")?;
    assert_eq!(meta.target.pc, 0x5000);
    assert_eq!(meta.resume.pc, 0x4005);
    assert!(matches!(
        call.function.blocks[meta.block.0 as usize].term,
        Term::IndirectJump { .. }
    ));
    assert_eq!(exec(&call, &mut h)?, Exit::IndirectJump(meta.target));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1008);
    assert_eq!(&h.0.bytes[8..], &0x4005u64.to_le_bytes());
    assert_eq!(
        exec(&lift(&[0xc2, 0x01, 0x80])?, &mut h)?,
        Exit::IndirectJump(meta.resume)
    );
    // Intel's imm16 is unsigned; Unicorn 2.1.4 sign-extends this encoding.
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1010 + 0x8001);
    Ok(())
}

#[test]
fn stack_and_target_faults_do_not_commit_partial_state() -> Result<(), String> {
    let bad = 1u64 << 47;
    let mut h = host(0x1000, 0x1010, &[0x55; 16]);
    h.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, bad));
    let indirect = lift(&[0xff, 0xd0])?; // call rax
    assert_eq!(indirect.direct_call, None);
    assert_eq!(exec(&indirect, &mut h)?, Exit::Trap(GP));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1010);
    assert_eq!(h.0.bytes, [0x55; 16]);
    assert_eq!(h.0.regs[&RIP].low_u64(), ENTRY.pc);
    let mut both = host(0x1000, bad + 16, &[]);
    both.0.regs.insert(RegId(0), Bits::from_u64(Width::B64, bad));
    assert_eq!(exec(&indirect, &mut both)?, Exit::Trap(SS));
    assert_eq!(both.0.regs[&RSP].low_u64(), bad + 16);
    let mut h = host(0x1000, 0x1000, &bad.to_le_bytes());
    assert_eq!(exec(&lift(&[0xc3])?, &mut h)?, Exit::Trap(GP));
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1000);
    // The implicit stack read succeeds. The destination is post-pop [rsp]
    // and unmapped; the fault must leave the pre-instruction stack intact.
    assert!(exec(&lift(&[0x8f, 0x04, 0x24])?, &mut h).is_err());
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1000);
    assert_eq!(h.0.bytes, bad.to_le_bytes());
    let mut h = host(0x1000, bad - 1, &[]);
    assert_eq!(exec(&lift(&[0x58])?, &mut h)?, Exit::Trap(SS));
    assert_eq!(h.0.regs[&RSP].low_u64(), bad - 1);
    Ok(())
}

#[test]
fn word_pop_sp_preserves_high_bits_from_incremented_pointer() -> Result<(), String> {
    let mut h = host(0xfffe, 0xfffe, &[0x34, 0x12]);
    exec(&lift(&[0x66, 0x5c])?, &mut h)?;
    assert_eq!(h.0.regs[&RSP].low_u64(), 0x1_1234);
    Ok(())
}
