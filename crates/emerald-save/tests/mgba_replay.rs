use arch_gba::trace::{Boundary, Step, Trace};
use emerald_save::trace_replay::{Stats, verify};

const THUMB_ARM_IRQ: &str = include_str!("../../lifters/arch-gba/tests/fixtures/mgba-trace-v1.txt");

// Executed ARM loads/stores: a mirrored unaligned LDR, DMA to a mirrored
// destination, naturally aligned LDR/STR hits, then a cold KEYINPUT LDRH.
const ARM_DMA: &str = "\
mgba-trace 1 gba-le
meta synthetic-arm-dma e96af03d49709aa72b0b00e0563b8db2dad5f248 1 1
initial 1f 0 02040001 02000004 0 03000004 04000130 0 0 0 0 0 0 0 03000080 0 08000000
ram 02000000 1122334400000000
ram 03000000 4433221100000000
step 08000000 a e5910000
read 4 02040000 44332211
state 1f 11443322 02040001 02000004 0 03000004 04000130 0 0 0 0 0 0 0 03000080 0 08000004
dma 3 r 4 03008000 11223344
dma 3 w 4 02080004 11223344
step 08000004 a e5923000
read 4 02000004 11223344
state 1f 11443322 02040001 02000004 11223344 03000004 04000130 0 0 0 0 0 0 0 03000080 0 08000008
step 08000008 a e5843000
write 4 03000004 11223344
state 1f 11443322 02040001 02000004 11223344 03000004 04000130 0 0 0 0 0 0 0 03000080 0 0800000c
step 0800000c a e1d560b0
read 2 04000130 03fe
state 1f 11443322 02040001 02000004 11223344 03000004 04000130 03fe 0 0 0 0 0 0 03000080 0 08000010
final 1f 11443322 02040001 02000004 11223344 03000004 04000130 03fe 0 0 0 0 0 0 03000080 0 08000010
endram 02000000 1122334444332211
endram 03000000 4433221144332211
end
";

fn assert_divergence(trace: &Trace, diagnostic: &str) {
    match verify(trace) {
        Ok(stats) => panic!("expected {diagnostic:?} divergence, got {stats}"),
        Err(error) => assert!(error.contains(diagnostic), "expected {diagnostic:?}, got {error:?}"),
    }
}

#[test]
fn arm_dma_is_visible_only_at_the_recorded_boundary() -> Result<(), String> {
    let mut trace = Trace::parse(ARM_DMA.as_bytes())?;
    assert_eq!(verify(&trace)?, Stats { steps: 4, bus: 4, dma: 2, irq: 0, fast_hits: 2 });

    let late = std::mem::take(&mut trace.steps[0].after);
    trace.steps[1].after = late;
    assert_divergence(&trace, "RAM read at 0x02000004");
    Ok(())
}

#[test]
fn physical_alias_and_backing_oracle_must_both_match() -> Result<(), String> {
    let mut trace = Trace::parse(ARM_DMA.as_bytes())?;
    trace.steps[0].bus[0].address = 0x0200_0000; // Same backing, wrong transaction.
    assert_divergence(&trace, "trace event 0: expected");
    trace.steps[0].bus[0].address = 0x0204_0000;
    trace.steps[0].bus[0].value ^= 1;
    trace.steps[0].state.regs[0] ^= 0x0100_0000; // Also fake the compatible CPU result.
    assert_divergence(&trace, "RAM read at 0x02040000");
    Ok(())
}

#[test]
fn extra_actions_and_corrupted_independent_ram_are_rejected() -> Result<(), String> {
    let mut trace = Trace::parse(ARM_DMA.as_bytes())?;
    let extra = trace.steps[2].bus[0];
    trace.steps[2].bus.push(extra);
    assert_divergence(&trace, "unconsumed trace at event 1");
    trace.steps[2].bus.pop();
    let iwram = trace.final_ram.get_mut(&0x0300_0000).ok_or("test fixture lacks IWRAM")?;
    iwram[0] ^= 1;
    assert_divergence(&trace, "final RAM at 0x03000000");
    Ok(())
}

#[test]
fn thumb_branch_and_irq_keep_architectural_banks() -> Result<(), String> {
    let mut trace = Trace::parse(THUMB_ARM_IRQ.as_bytes())?;
    assert_eq!(verify(&trace)?, Stats { steps: 5, bus: 2, dma: 4, irq: 1, fast_hits: 1 });

    // Execute an ARM NOP in IRQ mode and then observe an external return. The
    // CPU starts with the IRQ SP/LR, but must recover the previous Thumb bank.
    let irq_entry = trace.final_state;
    let mut irq_result = irq_entry;
    irq_result.regs[15] += 4;
    let restored = trace.steps.last().ok_or("test fixture lacks steps")?.state;
    trace.steps.push(Step {
        address: irq_entry.address(), opcode: 0xe1a0_0000, bus: vec![], state: irq_result,
        indirect: None, after: vec![Boundary::Irq { entered: false, state: restored }],
    });
    trace.final_state = restored;
    assert_eq!(verify(&trace)?, Stats { steps: 6, bus: 2, dma: 4, irq: 2, fast_hits: 1 });

    let last = trace.steps.last_mut().ok_or("test fixture lacks IRQ exit")?;
    let Some(Boundary::Irq { state, .. }) = last.after.first_mut() else { return Err("test fixture lacks IRQ state".into()); };
    state.regs[13] = irq_entry.regs[13];
    trace.final_state = *state;
    assert_divergence(&trace, "boundary event 0: R13");
    Ok(())
}

#[test]
fn pre_irq_state_and_unrelated_registers_cannot_be_injected() -> Result<(), String> {
    let mut trace = Trace::parse(THUMB_ARM_IRQ.as_bytes())?;
    let last = trace.steps.last_mut().ok_or("test fixture lacks steps")?;
    last.state.cpsr ^= 0x8000_0000;
    assert_divergence(&trace, "CPSR: expected");
    let last = trace.steps.last_mut().ok_or("test fixture lacks steps")?;
    last.state.cpsr ^= 0x8000_0000;
    let Some(Boundary::Irq { state, .. }) = last.after.last_mut() else { return Err("test fixture lacks IRQ entry".into()); };
    state.regs[7] = 100;
    trace.final_state = *state;
    assert_divergence(&trace, "boundary event 2: R7");
    Ok(())
}

#[test]
fn fallthrough_may_not_be_marked_indirect() -> Result<(), String> {
    let mut trace = Trace::parse(ARM_DMA.as_bytes())?;
    trace.steps[0].indirect = Some(trace.steps[0].state.address());
    assert_divergence(&trace, "indirect edge annotation on an executed non-branch");
    Ok(())
}

#[test]
fn unsupported_io_write_does_not_create_memory() -> Result<(), String> {
    let mut trace = Trace::parse(ARM_DMA.as_bytes())?;
    let unmodeled = 0x0400_0400;
    trace.initial.regs[4] = unmodeled;
    for step in &mut trace.steps {
        step.state.regs[4] = unmodeled;
    }
    trace.final_state.regs[4] = unmodeled;
    trace.steps[2].bus[0].address = unmodeled;
    assert_divergence(&trace, "unsupported Io access at 0x04000400");
    Ok(())
}
