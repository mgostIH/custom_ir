use arch_gba::trace::{Boundary, Bus, Cpu, Step, Trace};
use emerald_save::button::{Solution, solve, verify_counterfactual};
use ir_core::provenance::Address;
use std::collections::BTreeMap;

const CODE: u32 = 0x0300_0000;
const INTERNAL: u32 = CODE + 0x20;
const EXTERNAL: u32 = 0x0200_0000;
const LITERAL: u32 = 0x0800_0040;
const KEYINPUT: u32 = 0x0400_0130;
const RELEASED: u16 = 0xa7ff; // Deliberately nonzero high bits, fixed by the capture.
const SEED: u16 = 1;
const OTHER: u16 = 0x020;

fn bus(write: bool, bytes: u8, address: u32, value: u32) -> Bus {
    Bus { write, bytes, address, value }
}

fn step(state: &mut Cpu, steps: &mut Vec<Step>, opcode: u16, bus: Option<Bus>, registers: &[(usize, u32)], cpsr: u32, pc: u32) {
    let address = state.address();
    for &(reg, value) in registers {
        state.regs[reg] = value;
    }
    state.regs[15] = pc;
    state.cpsr = cpsr;
    steps.push(Step { address, opcode: u32::from(opcode), bus: bus.into_iter().collect(), state: *state, indirect: None, after: Vec::new() });
}

fn fixture(keys: u16, literal: u16) -> Trace {
    // Independently assembled Thumb instructions and expected bus actions;
    // code runs in IWRAM and the single immutable cartridge reply is captured.
    let mut initial = Cpu { cpsr: 0x3f, regs: [0; 16] };
    initial.regs[0] = KEYINPUT;
    initial.regs[2] = EXTERNAL;
    initial.regs[3] = LITERAL;
    initial.regs[6] = INTERNAL;
    initial.regs[15] = CODE;
    let word = u32::from(RELEASED ^ keys);
    let literal = u32::from(literal);
    let zero = word == literal;
    // Both fixture calls compare unsigned halfwords where r5 >= r4.
    let flags = if zero { 0x6000_003f } else { 0x2000_003f };
    let exit = if zero { CODE + 0x16 } else { CODE + 0x10 };
    let mut state = initial;
    let mut steps = Vec::new();
    step(&mut state, &mut steps, 0x8801, Some(bus(false, 2, KEYINPUT, word)), &[(1, word)], 0x3f, CODE + 2); // ldrh r1, [r0]
    step(&mut state, &mut steps, 0x8011, Some(bus(true, 2, EXTERNAL, word)), &[], 0x3f, CODE + 4); // strh r1, [r2]
    step(&mut state, &mut steps, 0x8815, Some(bus(false, 2, EXTERNAL, word)), &[(5, word)], 0x3f, CODE + 6); // ldrh r5, [r2]
    step(&mut state, &mut steps, 0x8035, Some(bus(true, 2, INTERNAL, word)), &[], 0x3f, CODE + 8); // strh r5, [r6]
    step(&mut state, &mut steps, 0x8835, Some(bus(false, 2, INTERNAL, word)), &[(5, word)], 0x3f, CODE + 10); // ldrh r5, [r6]
    step(&mut state, &mut steps, 0x681c, Some(bus(false, 4, LITERAL, literal)), &[(4, literal)], 0x3f, CODE + 12); // ldr r4, [r3]
    step(&mut state, &mut steps, 0x42a5, None, &[], flags, CODE + 14); // cmp r5, r4
    step(&mut state, &mut steps, 0xd002, None, &[], flags, exit); // beq CODE+0x16
    let code = [0x01, 0x88, 0x11, 0x80, 0x15, 0x88, 0x35, 0x80, 0x35, 0x88, 0x1c, 0x68, 0xa5, 0x42, 0x02, 0xd0];
    Trace {
        version: "offline-thumb".into(), rom_sha1: [0xbc; 20], frame: 3, keys, initial, final_state: state,
        initial_ram: BTreeMap::from([(CODE, code.to_vec()), (INTERNAL, vec![0; 4]), (EXTERNAL, vec![0; 4])]),
        final_ram: BTreeMap::from([(CODE, code.to_vec()), (INTERNAL, word.to_le_bytes().to_vec()), (EXTERNAL, word.to_le_bytes().to_vec())]),
        initial_events: Vec::new(), steps,
    }
}

fn original() -> Trace { fixture(SEED, RELEASED ^ OTHER) }
fn changed() -> Trace { fixture(OTHER, RELEASED ^ OTHER) }

fn assert_error<T>(result: Result<T, String>, diagnostic: &str) {
    match result {
        Ok(_) => panic!("expected {diagnostic:?} failure"),
        Err(error) => assert!(error.contains(diagnostic), "expected {diagnostic:?}, got {error:?}"),
    }
}

#[test]
fn solves_and_reexecutes_key_through_both_ram_banks() -> Result<(), String> {
    let trace = original();
    let result = solve(&trace)?;
    let branch = Address { context: arch_common::registers::gba::THUMB, pc: u64::from(CODE + 14) };
    assert_eq!(result.branch, branch);
    assert_eq!(result.baseline_destination.pc, u64::from(CODE + 0x10));
    assert_eq!(result.solved_destination.pc, u64::from(CODE + 0x16));
    assert_eq!(result.override_keys, OTHER);
    assert_ne!(trace.final_ram, changed().final_ram);
    verify_counterfactual(&trace, &changed(), &result)
}

#[test]
fn rejects_initial_context_live_device_branch_and_strict_replay_divergence() -> Result<(), String> {
    let trace = original();
    let result: Solution<'_> = solve(&trace)?;
    let check = |actual: &Trace, error| assert_error(verify_counterfactual(&trace, actual, &result), error);

    let mut actual = changed();
    actual.initial.regs[7] = 1;
    check(&actual, "initial CPU or RAM snapshot changed");
    actual = changed();
    actual.initial_ram.get_mut(&EXTERNAL).ok_or("fixture missing EWRAM")?[0] ^= 1;
    check(&actual, "initial CPU or RAM snapshot changed");
    actual = changed();
    actual.rom_sha1[0] ^= 1;
    check(&actual, "ROM digest");
    actual = changed();
    actual.keys = SEED;
    check(&actual, "exact solved key mask");
    actual = changed();
    actual.steps[0].bus[0].value ^= 1;
    check(&actual, "disagrees with the captured held key mask");
    actual.steps[0].bus[0].value = u32::from((RELEASED ^ OTHER) ^ 0x8000);
    check(&actual, "ordered bus event 0 (KEYINPUT)");
    actual = changed();
    actual.steps[5].bus[0].value ^= 1;
    check(&actual, "ordered bus event 5");
    actual = changed();
    actual.steps[2].opcode ^= 1;
    check(&actual, "instruction context changed");
    actual = changed();
    actual.steps.last_mut().ok_or("fixture missing last step")?.state.regs[15] = CODE + 0x10;
    check(&actual, "did not take the opposite branch");
    actual = changed();
    actual.steps[1].state.regs[7] ^= 1;
    check(&actual, "M4 counterfactual");
    actual = changed();
    actual.final_ram.get_mut(&EXTERNAL).ok_or("fixture missing EWRAM")?[0] ^= 1;
    check(&actual, "M4 counterfactual");
    Ok(())
}

#[test]
fn rejects_missing_backing_boundaries_unmodeled_devices_and_fixed_high_bit_goals() -> Result<(), String> {
    let mut trace = original();
    trace.initial_ram.remove(&EXTERNAL);
    trace.final_ram.remove(&EXTERNAL);
    assert_error(solve(&trace), "work RAM backing not captured");
    trace = original();
    trace.steps[0].after.push(Boundary::Dma { channel: 0, event: bus(true, 2, EXTERNAL, 0) });
    assert_error(solve(&trace), "DMA or IRQ");
    trace = original();
    trace.steps[0].bus[0].address = KEYINPUT + 2;
    assert_error(solve(&trace), "unmodeled device/access");
    trace = original();
    trace.steps[5].bus.clear();
    assert_error(solve(&trace), "M4 original");
    trace = original();
    trace.steps[1].state.regs[7] ^= 1;
    assert_error(solve(&trace), "M4 original");
    let different_high_bit = (RELEASED ^ OTHER) ^ 0x2000;
    assert_error(solve(&fixture(SEED, different_high_bit)), "no concolic alternative");
    Ok(())
}

#[test]
fn rejects_witness_telling_two_reads_different_held_keys() {
    let mut trace = original();
    let keys = u32::from(RELEASED ^ SEED);
    let mut state = trace.initial;
    let mut steps = Vec::new();
    step(&mut state, &mut steps, 0x8801, Some(bus(false, 2, KEYINPUT, keys)), &[(1, keys)], 0x3f, CODE + 2); // ldrh r1, [r0]
    step(&mut state, &mut steps, 0x8805, Some(bus(false, 2, KEYINPUT, keys)), &[(5, keys)], 0x3f, CODE + 4); // ldrh r5, [r0]
    step(&mut state, &mut steps, 0x428d, None, &[], 0x6000_003f, CODE + 6); // cmp r5, r1
    step(&mut state, &mut steps, 0xd102, None, &[], 0x6000_003f, CODE + 8); // bne CODE+0xe
    let code = vec![0x01, 0x88, 0x05, 0x88, 0x8d, 0x42, 0x02, 0xd1];
    trace.initial_ram.insert(CODE, code);
    trace.final_ram.clone_from(&trace.initial_ram);
    trace.steps = steps;
    trace.final_state = state;
    assert_error(solve(&trace), "do not represent one held key mask");
}

#[test]
fn selects_last_conditional_and_compares_only_the_common_prefix() -> Result<(), String> {
    fn surround_branch(mut trace: Trace) -> Result<Trace, String> {
        let last = trace.steps.pop().ok_or("fixture missing branch")?;
        let mut state = trace.steps.last().ok_or("fixture missing compare")?.state;
        let flags = state.cpsr;
        let destination = last.state.regs[15] + 2;
        // BCC could take an earlier exit for other inputs. Both captures here
        // pass it, take the selected BEQ differently, and execute a trailing NOP.
        step(&mut state, &mut trace.steps, 0xd302, None, &[], flags, CODE + 16);
        step(&mut state, &mut trace.steps, 0xd002, None, &[], flags, destination);
        step(&mut state, &mut trace.steps, 0x46c0, None, &[], flags, destination + 2);
        trace.final_state = state;
        for ram in [&mut trace.initial_ram, &mut trace.final_ram] {
            let code = ram.get_mut(&CODE).ok_or("fixture missing Thumb code")?;
            code.truncate(14);
            code.extend([0x02, 0xd3, 0x02, 0xd0, 0xc0, 0x46]);
            code.resize(24, 0);
            code.extend([0xc0, 0x46]);
        }
        Ok(trace)
    }

    let trace = surround_branch(original())?;
    let actual = surround_branch(changed())?;
    let result = solve(&trace)?;
    assert_eq!(result.branch.pc, u64::from(CODE + 16));
    assert_eq!(result.override_keys, OTHER);
    verify_counterfactual(&trace, &actual, &result)
}
