//! RAM-level translation validation: memory passes checked against final RAM state.
use ir_sat::receipt::{Answer, AbstractReason, ChannelId, Coupling, MachineKind, Program, RamPlan, SymbolId, environment};

use arch_common::abi::AAPCS;
use ir_analysis::mem2reg::promote;
use ir_core::{
    ast::{Bits, ContextId, Function, Op, RegId, Width},
    provenance::{Address, Provenance},
    text::parse,
};
use ir_sat::equiv::{
    PrivateStack, RamContract, RamCounterexample, RamExit, RamLimits, verify_ram_conditional, verify_ram_equivalence,
};

const SP: RegId = RegId(13);
const PRIVATE: RamContract = RamContract { private_stack: Some(PrivateStack { sp: SP, frame: 4096, alignment: 8 }), calls: [None;2] };
const FLAT: RamContract = RamContract { private_stack: None, calls: [None;2] };

fn memory_count(f: &Function) -> usize {
    f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_))).count()
}

fn promoted(text: &str) -> Result<(Function, Function), String> {
    let before = parse(text)?;
    let mut after = before.clone();
    after = promote(ir_passes::VerifiedBody::canonical(after, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    assert!(memory_count(&after) < memory_count(&before), "mem2reg should remove accesses");
    Ok((before, after))
}

fn equivalent(left: &Function, right: &Function, contract: &RamContract) -> Result<(), String> {
    match verify_ram_equivalence(left, right, contract, RamLimits::default())? {
        None => Ok(()),
        Some(cex) => Err(format!("unexpected counterexample: {cex:#?}")),
    }
}

fn mismatch(left: &Function, right: &Function, contract: &RamContract) -> Result<RamCounterexample, String> {
    let cex = verify_ram_equivalence(left, right, contract, RamLimits::default())?
        .ok_or("expected a counterexample")?;
    assert_ne!(cex.left, cex.right, "returned witnesses are concretely replayed differences");
    Ok(cex)
}

const DIAMOND: &str = "fn @diamond(%choose: bv1, %left: bv32, %right: bv32) -> bv32 {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 16:bv32
        write_reg[13, bv32] %slot
        br_if %choose, lhs, rhs
    lhs:
        write_mem[bv32, le, align=4] %slot, %left
        jump join(1:bv32)
    rhs:
        write_mem[bv32, le, align=4] %slot, %right
        jump join(2:bv32)
    join(%tag: bv32):
        %reload: bv32 = read_mem[bv32, le, align=4] %slot
        write_mem[bv32, le, align=4] 0x1000:bv32, %reload
        %result: bv32 = add %reload, %tag
        ret %result
}";

/// The loop from the mem2reg tests, with at most seven iterations.
const CYCLE: &str = "fn @cycle(%n: bv32) -> (bv32, bv32, bv32, bv32) {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %a: bv32 = sub %sp, 16:bv32
        %b: bv32 = add %a, 4:bv32
        %m: bv32 = and %n, 7:bv32
        write_reg[13, bv32] %a
        write_mem[bv32, le, align=4] %a, 3:bv32
        write_mem[bv32, le, align=4] %b, 7:bv32
        jump spin(%m, 11:bv32, 13:bv32)
    spin(%remaining: bv32, %left: bv32, %right: bv32):
        %x: bv32 = read_mem[bv32, le, align=4] %a
        %y: bv32 = read_mem[bv32, le, align=4] %b
        %zero: bv1 = eq %remaining, 0:bv32
        br_if %zero, exit, latch
    latch:
        %next: bv32 = sub %remaining, 1:bv32
        write_mem[bv32, le, align=4] %a, %y
        write_mem[bv32, le, align=4] %b, %x
        %route: bv1 = eq %x, 3:bv32
        br_if %route, spin(%next, %right, %left), spin(%next, %left, %right)
    exit:
        ret %x, %y, %left, %right
}";

const ENTRY_VERSION: &str = "fn @entry_version(%new: bv32) -> (bv32, bv32) {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 16:bv32
        write_reg[13, bv32] %slot
        %incoming: bv32 = read_mem[bv32, le, align=4] %slot
        write_mem[bv32, le, align=4] %slot, %new
        %after: bv32 = read_mem[bv32, le, align=4] %slot
        ret %incoming, %after
}";

#[test]
fn mem2reg_promotions_are_ram_equivalent_under_the_private_frame() -> Result<(), String> {
    for text in [DIAMOND, CYCLE, ENTRY_VERSION] {
        let (before, after) = promoted(text)?;
        equivalent(&before, &after, &PRIVATE)?;
        // The removed spills are real (possibly faulting) RAM accesses: without the
        // private-frame contract the outcomes differ.
        mismatch(&before, &after, &FLAT)?;
    }
    Ok(())
}

#[test]
fn flat_ram_refutes_the_promotion_that_the_private_contract_permits() -> Result<(), String> {
    let (before, after) = promoted("fn @alias(%other: bv32) -> (bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, 41:bv32
            %observed: bv32 = read_mem[bv32, le, align=4] %other
            %own: bv32 = read_mem[bv32, le, align=4] %slot
            ret %observed, %own
    }")?;
    equivalent(&before, &after, &PRIVATE)?;
    // In flat RAM %other may alias the spill (or the spill may fault).
    mismatch(&before, &after, &FLAT)?;
    Ok(())
}

#[test]
fn correct_store_forwarding_and_store_merging_are_equivalent() -> Result<(), String> {
    let before = parse("fn @f(%p: bv32, %v: bv32) -> bv32 {
        entry:
            write_mem[bv32, le, align=4] %p, %v
            %x: bv32 = read_mem[bv32, le, align=4] %p
            ret %x
    }")?;
    let after = parse("fn @f(%p: bv32, %v: bv32) -> bv32 {
        entry:
            write_mem[bv32, le, align=4] %p, %v
            ret %v
    }")?;
    equivalent(&before, &after, &FLAT)?;
    // Two halfword stores and one word store leave the same bytes (and fault alike).
    let halves = parse("fn @h(%p: bv32, %v: bv32) -> () {
        entry:
            %lo: bv16 = trunc[bv16] %v
            %shifted: bv32 = lshr %v, 16:bv32
            %hi: bv16 = trunc[bv16] %shifted
            %q: bv32 = add %p, 2:bv32
            write_mem[bv16, le, align=4] %p, %lo
            write_mem[bv16, le, align=2] %q, %hi
            ret
    }")?;
    let whole = parse("fn @w(%p: bv32, %v: bv32) -> () {
        entry:
            write_mem[bv32, le, align=4] %p, %v
            ret
    }")?;
    equivalent(&halves, &whole, &FLAT)
}

#[test]
fn unsound_forwarding_across_an_aliasing_store_is_refuted() -> Result<(), String> {
    let before = parse("fn @f(%p: bv32, %q: bv32, %a: bv32, %b: bv32) -> bv32 {
        entry:
            write_mem[bv32, le, align=4] %p, %a
            write_mem[bv32, le, align=4] %q, %b
            %x: bv32 = read_mem[bv32, le, align=4] %p
            ret %x
    }")?;
    // A buggy forwarding pass assumes %p and %q never alias.
    let buggy = parse("fn @f(%p: bv32, %q: bv32, %a: bv32, %b: bv32) -> bv32 {
        entry:
            write_mem[bv32, le, align=4] %p, %a
            write_mem[bv32, le, align=4] %q, %b
            ret %a
    }")?;
    let cex = mismatch(&before, &buggy, &FLAT)?;
    let [p, q, a, b] = [0, 1, 2, 3].map(|i| cex.inputs[i].clone());
    assert_eq!(p, q, "only an alias distinguishes them");
    assert_ne!(a, b);
    assert_eq!(cex.left.exit, RamExit::Return(vec![b]));
    assert_eq!(cex.right.exit, RamExit::Return(vec![a]));
    Ok(())
}

#[test]
fn unsound_dead_store_elimination_is_refuted_by_final_ram() -> Result<(), String> {
    let before = parse("fn @f(%p: bv32, %v: bv32) -> () {
        entry:
            write_mem[bv32, be, align=1] %p, %v
            ret
    }")?;
    let buggy = parse("fn @f(%p: bv32, %v: bv32) -> () { entry: ret }")?;
    let cex = mismatch(&before, &buggy, &FLAT)?;
    assert_eq!(cex.left.exit, RamExit::Return(Vec::new()));
    assert_ne!(cex.left.memory, cex.right.memory);
    // A wrong byte order in the store is also visible in RAM.
    let swapped = parse("fn @f(%p: bv32, %v: bv32) -> () {
        entry:
            write_mem[bv32, le, align=1] %p, %v
            ret
    }")?;
    mismatch(&before, &swapped, &FLAT)?;
    Ok(())
}

#[test]
fn unsound_promotion_of_an_escaping_slot_is_refuted() -> Result<(), String> {
    // The slot address escapes through global memory, so the reload sees the later
    // store through the loaded pointer. Promoting it is wrong even for a private frame.
    let before = parse("fn @escape(%a: bv32, %b: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %a
            write_mem[bv32, le, align=4] 0x3000:bv32, %slot
            %p: bv32 = read_mem[bv32, le, align=4] 0x3000:bv32
            write_mem[bv32, le, align=4] %p, %b
            %x: bv32 = read_mem[bv32, le, align=4] %slot
            ret %x
    }")?;
    let mut sound = before.clone();
    sound = promote(ir_passes::VerifiedBody::canonical(sound, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    equivalent(&before, &sound, &PRIVATE)?;
    let buggy = parse("fn @escape(%a: bv32, %b: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] 0x3000:bv32, %slot
            %p: bv32 = read_mem[bv32, le, align=4] 0x3000:bv32
            write_mem[bv32, le, align=4] %p, %b
            ret %a
    }")?;
    let cex = mismatch(&before, &buggy, &PRIVATE)?;
    assert_ne!(cex.inputs[0], cex.inputs[1]);
    assert_eq!(cex.left.exit, RamExit::Return(vec![cex.inputs[1].clone()]));
    Ok(())
}

#[test]
fn faults_and_host_events_are_observations() -> Result<(), String> {
    // Dropping a load that can fault changes the outcome for misaligned pointers.
    let load = parse("fn @f(%p: bv32) -> bv32 {
        entry:
            %x: bv32 = read_mem[bv32, le, align=4] %p
            ret 0:bv32
    }")?;
    let dropped = parse("fn @f(%p: bv32) -> bv32 { entry: ret 0:bv32 }")?;
    let cex = mismatch(&load, &dropped, &FLAT)?;
    assert_eq!(cex.left.exit, RamExit::Fault);
    assert_ne!(cex.inputs[0].low_u64() % 4, 0);
    // Device writes stay ordered events, unlike RAM stores.
    let ordered = parse("fn @d(%a: bv8, %b: bv8) -> () {
        entry:
            device_write[1, bv8] %a
            device_write[1, bv8] %b
            ret
    }")?;
    let swapped = parse("fn @d(%a: bv8, %b: bv8) -> () {
        entry:
            device_write[1, bv8] %b
            device_write[1, bv8] %a
            ret
    }")?;
    let cex = mismatch(&ordered, &swapped, &FLAT)?;
    assert_ne!(cex.inputs[0], cex.inputs[1]);
    Ok(())
}

#[test]
fn host_events_observe_live_ram_even_when_final_ram_agrees() -> Result<(), String> {
    let program = |at_event: u8, event: &str| parse(&format!("fn @f() -> () {{
        entry:
            write_mem[bv8, le, align=1] 0x1000:bv32, {at_event}:bv8
            {event}
            write_mem[bv8, le, align=1] 0x1000:bv32, 0:bv8
            ret
    }}"));
    for event in [
        "barrier[fence]",
        "%unused: bv8 = read_input[1, bv8]",
        "%unused: bv8 = device_read[1, bv8]",
        "device_write[1, bv8] 0:bv8",
    ] {
        let cex = mismatch(&program(1, event)?, &program(2, event)?, &FLAT)?;
        assert_eq!(cex.left.events, cex.right.events, "{event}");
        assert_eq!(cex.left.memory, cex.right.memory, "{event}");
        assert_eq!(cex.left.host_state[&0].memory[&0x1000], 1, "{event}");
        assert_eq!(cex.right.host_state[&0].memory[&0x1000], 2, "{event}");
    }
    Ok(())
}

#[test]
fn devices_and_barriers_observe_and_replace_registers() -> Result<(), String> {
    let program = |before: u8, event: &str, result: &str| parse(&format!("fn @f() -> bv8 {{
        entry:
            write_reg[3, bv8] {before}:bv8
            {event}
            %after: bv8 = read_reg[3, bv8]
            write_reg[3, bv8] 0:bv8
            ret {result}
    }}"));
    let reg = RegId(3);
    for event in ["barrier[fence]", "%unused: bv8 = device_read[1, bv8]", "device_write[1, bv8] 0:bv8"] {
        let constant = program(1, event, "1:bv8")?;
        let cex = mismatch(&constant, &program(2, event, "1:bv8")?, &FLAT)?;
        assert_eq!(cex.left.events, cex.right.events, "{event}");
        assert_eq!(cex.left.exit, cex.right.exit, "{event}");
        assert_eq!(cex.left.registers, cex.right.registers, "{event}");
        assert_eq!(cex.left.host_state[&0].registers[&reg].low_u64(), 1, "{event}");
        assert_eq!(cex.right.host_state[&0].registers[&reg].low_u64(), 2, "{event}");

        let cex = mismatch(&program(1, event, "%after")?, &constant, &FLAT)?;
        assert_eq!(cex.left.host_state, cex.right.host_state, "{event}");
        let replacement = &cex.host_registers[&0][&reg];
        assert_ne!(replacement.low_u64(), 1, "{event}");
        assert_eq!(cex.left.exit, RamExit::Return(vec![replacement.clone()]), "{event}");
    }
    let input = "%unused: bv8 = read_input[1, bv8]";
    equivalent(&program(1, input, "%after")?, &program(2, input, "1:bv8")?, &FLAT)
}

#[test]
fn host_reads_replay_the_response_at_the_event_ordinal() -> Result<(), String> {
    let program = |event: &str, result: &str| parse(&format!("fn @f() -> bv8 {{
        entry:
            barrier[fence]
            %r: bv8 = {event}
            ret {result}
    }}"));
    for event in ["read_input[1, bv8]", "device_read[1, bv8]"] {
        let cex = mismatch(&program(event, "%r")?, &program(event, "0:bv8")?, &FLAT)?;
        let response = &cex.host_reads[&(1, Width::B8)];
        assert_ne!(response.low_u64(), 0, "{event}");
        assert_eq!(cex.left.exit, RamExit::Return(vec![response.clone()]), "{event}");
    }
    Ok(())
}

#[test]
fn the_private_frame_stays_hidden_at_host_events() -> Result<(), String> {
    let program = |value: u8| parse(&format!("fn @f() -> () {{
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 1:bv32
            write_mem[bv8, le, align=1] %slot, {value}:bv8
            barrier[fence]
            ret
    }}"));
    equivalent(&program(1)?, &program(2)?, &PRIVATE)
}

#[test]
fn an_empty_private_frame_excludes_no_access() -> Result<(), String> {
    // A read exactly at the entry SP only differs when SP is 0x1000; an empty frame
    // must not assume that access away.
    let reads_at_sp = parse("fn @f() -> bv8 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %hit: bv1 = eq %sp, 0x1000:bv32
            br_if %hit, hit, miss
        hit:
            %x: bv8 = read_mem[bv8, le, align=1] 0x1000:bv32
            ret 1:bv8
        miss:
            ret 0:bv8
    }")?;
    let zero = parse("fn @f() -> bv8 { entry: ret 0:bv8 }")?;
    let empty = RamContract { private_stack: Some(PrivateStack { sp: SP, frame: 0, alignment: 8 }), calls: [None;2] };
    let cex = mismatch(&reads_at_sp, &zero, &empty)?;
    assert_eq!(cex.registers[&SP].low_u64(), 0x1000);
    Ok(())
}

#[test]
fn the_frame_contract_never_assumes_a_fault_away() -> Result<(), String> {
    // With sp == frame == 8 the frame is [0, 8). A misaligned read at 1 and a read
    // wrapping past the top both fault before touching memory, so the contract must not
    // exclude them.
    let tight = RamContract { private_stack: Some(PrivateStack { sp: SP, frame: 8, alignment: 8 }), calls: [None;2] };
    let quiet = parse("fn @f() -> bv8 { entry: ret 0:bv8 }")?;
    for read in ["read_mem[bv16, le, align=2] 1:bv64", "read_mem[bv16, le, align=1] 0xffffffffffffffff:bv64"] {
        let probe = parse(&format!("fn @f() -> bv8 {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %hit: bv1 = eq %sp, 8:bv32
                br_if %hit, probe, done
            probe:
                %x: bv16 = {read}
                ret 0:bv8
            done:
                ret 0:bv8
        }}"))?;
        let cex = mismatch(&probe, &quiet, &tight)?;
        assert_eq!((cex.left.exit, cex.registers[&SP].low_u64()), (RamExit::Fault, 8), "{read}");
    }
    Ok(())
}

#[test]
fn accesses_after_a_branch_on_the_stack_pointer_are_not_assumed_outside_the_frame() -> Result<(), String> {
    // After a branch on `sp == 8`, which blocks ran, and so any later value, may depend
    // on the stack pointer. Each load below reads address 0 at sp == 8, inside the frame
    // [0, 8). Whether the contract allows that run depends on how the address was
    // chosen, so a difference that needs it is inconclusive, never a proof.
    let frame = RamContract { private_stack: Some(PrivateStack { sp: SP, frame: 8, alignment: 8 }), calls: [None;2] };
    let inconclusive = |left: &Function, right: &Function| -> Result<(), String> {
        let error = verify_ram_equivalence(left, right, &frame, RamLimits::default())
            .err()
            .ok_or("expected an inconclusive check")?;
        assert!(error.contains("branch on the stack pointer"), "{error}");
        Ok(())
    };
    let never = parse("fn @f() -> bv1 { entry: ret 0:bv1 }")?;
    // An argument picked by the branch.
    let picked = parse("fn @f() -> bv1 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %hit: bv1 = eq %sp, 8:bv32
            br_if %hit, load(0:bv64), load(0xffffffffffffffff:bv64)
        load(%at: bv64):
            %x: bv8 = read_mem[bv8, le, align=1] %at
            ret %hit
    }")?;
    inconclusive(&picked, &never)?;
    // XORed with a `select` on the same condition, the address depends on the stack
    // pointer through its terms: the run at sp == 8 is allowed, a definite difference.
    let cancelled = parse("fn @f() -> bv1 {
        entry:
            %sp: bv64 = read_reg[13, bv64]
            %hit: bv1 = eq %sp, 8:bv64
            %mask: bv64 = select %hit, 0:bv64, 0xffffffffffffffff:bv64
            br_if %hit, load(0:bv64), load(1:bv64)
        load(%p: bv64):
            %at: bv64 = xor %p, %mask
            %x: bv8 = read_mem[bv8, le, align=1] %at
            ret %hit
    }")?;
    let cex = mismatch(&cancelled, &never, &frame)?;
    assert_eq!(cex.registers[&SP].low_u64(), 8);
    // A register written differently on each side of the branch.
    let arms = |tail: &str| format!("fn @f() -> bv1 {{
        entry:
            %sp: bv64 = read_reg[13, bv64]
            %hit: bv1 = eq %sp, 8:bv64
            br_if %hit, low, high
        low:
            write_reg[14, bv64] 0:bv64
            jump join
        high:
            write_reg[14, bv64] 0xffffffffffffffff:bv64
            jump join
        join:
            {tail}
    }}");
    let through_register = parse(&arms("%p: bv64 = read_reg[14, bv64]
            %x: bv8 = read_mem[bv8, le, align=1] %p
            ret %hit"))?;
    inconclusive(&through_register, &parse(&arms("ret 0:bv1"))?)?;
    // Differences and equivalences that do not need the frame stay decided.
    let plain = parse("fn @f() -> bv1 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %hit: bv1 = eq %sp, 8:bv32
            br_if %hit, done, done
        done:
            ret %hit
    }")?;
    let cex = mismatch(&plain, &never, &frame)?;
    assert_eq!(cex.registers[&SP].low_u64(), 8);
    equivalent(&picked, &plain, &frame)?;
    // A stack pointer wider than 64 bits has no frame in the 64-bit address space.
    let wide = parse("fn @f() -> bv8 { entry: %sp: bv128 = read_reg[13, bv128]\n ret 0:bv8 }")?;
    let error = verify_ram_equivalence(&wide, &wide, &frame, RamLimits::default()).err().ok_or("expected an error")?;
    assert!(error.contains("wider than 64 bits"), "{error}");
    Ok(())
}

#[test]
fn unbounded_loops_are_inconclusive_not_equivalent() -> Result<(), String> {
    let spin = parse("fn @spin(%n: bv32) -> bv32 {
        entry:
            jump head(%n)
        head(%i: bv32):
            %done: bv1 = eq %i, 0:bv32
            %next: bv32 = sub %i, 1:bv32
            br_if %done, out, head(%next)
        out:
            ret 0:bv32
    }")?;
    let limits = RamLimits { max_blocks: 16, ..RamLimits::default() };
    let error = verify_ram_equivalence(&spin, &spin, &FLAT, limits).expect_err("a cut loop is not a proof");
    assert!(error.contains("incomplete"), "{error}");
    Ok(())
}

/// Sixteen iterations, each storing to `p` only when one bit of `x` is set: 2^16 paths
/// unless the arms merge at the join before the back edge.
const CONDITIONAL_STORES: &str = "fn @stores(%x: bv32, %p: bv32) -> bv32 {
    entry:
        jump head(0:bv8, 0:bv32)
    head(%i: bv8, %acc: bv32):
        %done: bv1 = eq %i, 10:bv8
        br_if %done, end(%acc), body
    body:
        %wide: bv32 = zext[bv32] %i
        %shifted: bv32 = lshr %x, %wide
        %set: bv1 = trunc[bv1] %shifted
        br_if %set, store, next(%acc)
    store:
        write_mem[bv8, le, align=1] %p, %i
        %seen: bv8 = read_mem[bv8, le, align=1] %p
        %seen32: bv32 = zext[bv32] %seen
        %sum: bv32 = xor %acc, %seen32
        jump next(%sum)
    next(%a: bv32):
        %step: bv8 = add %i, 1:bv8
        jump head(%step, %a)
    end(%r: bv32):
        ret %r
}";

/// The same effect without a branch: read the byte, store it back or replace it.
const SELECTED_STORES: &str = "fn @stores(%x: bv32, %p: bv32) -> bv32 {
    entry:
        jump head(0:bv8, 0:bv32)
    head(%i: bv8, %acc: bv32):
        %done: bv1 = eq %i, 10:bv8
        br_if %done, end(%acc), body
    body:
        %wide: bv32 = zext[bv32] %i
        %shifted: bv32 = lshr %x, %wide
        %set: bv1 = trunc[bv1] %shifted
        %old: bv8 = read_mem[bv8, le, align=1] %p
        %new: bv8 = select %set, STORED, %old
        write_mem[bv8, le, align=1] %p, %new
        %add: bv32 = select %set, %wide, 0:bv32
        %sum: bv32 = xor %acc, %add
        %step: bv8 = add %i, 1:bv8
        jump head(%step, %sum)
    end(%r: bv32):
        ret %r
}";

#[test]
fn conditional_stores_in_a_loop_merge_per_iteration() -> Result<(), String> {
    let branching = parse(CONDITIONAL_STORES)?;
    let selected = parse(&SELECTED_STORES.replace("STORED", "%i"))?;
    // Far fewer states than paths are explored.
    let limits = RamLimits { max_states: 256, ..RamLimits::default() };
    assert!(verify_ram_equivalence(&branching, &selected, &FLAT, limits)?.is_none());
    let off_by_one = parse(&SELECTED_STORES.replace("STORED", "%i1").replace(
        "%new: bv8 = select",
        "%i1: bv8 = add %i, 1:bv8\n        %new: bv8 = select",
    ))?;
    let cex = verify_ram_equivalence(&branching, &off_by_one, &FLAT, limits)?.ok_or("expected a difference")?;
    assert_ne!(cex.left, cex.right);
    Ok(())
}

/// Merged states keep each path's own reading of stack provenance: the constant address
/// on one arm stays outside the frame although the other arm's address is a frame slot.
#[test]
fn joins_keep_per_path_stack_provenance() -> Result<(), String> {
    let tight = RamContract { private_stack: Some(PrivateStack { sp: SP, frame: 8, alignment: 8 }), calls: [None;2] };
    let probe = parse("fn @probe(%x: bv1) -> bv1 {
        entry:
            %sp: bv64 = read_reg[13, bv64]
            %slot: bv64 = sub %sp, 8:bv64
            br_if %x, load(%slot), load(0:bv64)
        load(%p: bv64):
            %byte: bv8 = read_mem[bv8, le, align=1] %p
            %low: bv1 = eq %sp, 8:bv64
            %other: bv1 = not %x
            %r: bv1 = and %low, %other
            ret %r
    }")?;
    let zero = parse("fn @zero(%x: bv1) -> bv1 { entry: ret 0:bv1 }")?;
    equivalent(&probe, &zero, &tight)?;
    // Each path's address folds (to 0 or 8, neither mentioning SP); a merged one would not.
    let folded = parse("fn @folded(%x: bv1) -> bv1 {
        entry:
            %sp: bv64 = read_reg[13, bv64]
            %above: bv64 = add %sp, 8:bv64
            br_if %x, load(%sp), load(%above)
        load(%a: bv64):
            %p: bv64 = sub %a, %sp
            %byte: bv8 = read_mem[bv8, le, align=1] %p
            %low: bv1 = eq %sp, 8:bv64
            %r: bv1 = and %x, %low
            ret %r
    }")?;
    equivalent(&folded, &zero, &tight)
}

/// Both paths enter four blocks, through prefixes of three and two blocks.
const SKIP: &str = "fn @skip(%x: bv1) -> bv1 {
    entry:
        br_if %x, long, join(0:bv1)
    long:
        jump join(1:bv1)
    join(%skip: bv1):
        br_if %skip, end, extra
    extra:
        jump end
    end:
        ret 0:bv1
}";

#[test]
fn merged_paths_keep_their_own_block_counts() -> Result<(), String> {
    let skip = parse(SKIP)?;
    let zero = parse("fn @zero(%x: bv1) -> bv1 { entry: ret 0:bv1 }")?;
    let limits = RamLimits { max_blocks: 4, ..RamLimits::default() };
    assert!(verify_ram_equivalence(&skip, &zero, &FLAT, limits)?.is_none());
    let short = RamLimits { max_blocks: 3, ..RamLimits::default() };
    let error = verify_ram_equivalence(&skip, &zero, &FLAT, short).expect_err("clipped paths are not equivalence");
    assert!(error.contains("incomplete"), "{error}");
    Ok(())
}

/// A merged state can carry an arm that no single path takes: reaching an operation
/// outside the model there is no error, and an arm that folds away costs no states.
#[test]
fn arms_no_path_takes_do_not_stop_the_check() -> Result<(), String> {
    let zero = parse("fn @zero(%x: bv1, %v: bv8, %w: bv8) -> bv1 { entry: ret 0:bv1 }")?;
    // 5 * 9 and 7 * 11 are never 55.
    let constant = "fn @constant(%x: bv1, %v: bv8, %w: bv8) -> bv1 {
        entry:
            br_if %x, join(5:bv8, 9:bv8), join(7:bv8, 11:bv8)
        join(%a: bv8, %b: bv8):
            %product: bv8 = mul %a, %b
            %hit: bv1 = eq %product, 55:bv8
            br_if %hit, trap, ok
        ok:
            ret 0:bv1
        trap:
            trap_exit[7]
    }";
    equivalent(&parse(constant)?, &zero, &FLAT)?;
    let long = parse(&constant.replace("trap_exit[7]", "jump d1\n d1:\n jump d2\n d2:\n jump d3\n d3:\n ret 1:bv1"))?;
    let limits = RamLimits { max_states: 5, ..RamLimits::default() };
    assert!(verify_ram_equivalence(&long, &zero, &FLAT, limits)?.is_none());
    // b - a is 1 on both arms, though not as one constant.
    let symbolic = "fn @symbolic(%x: bv1, %v: bv8, %w: bv8) -> bv1 {
        entry:
            %v1: bv8 = add %v, 1:bv8
            %w1: bv8 = add %w, 1:bv8
            br_if %x, join(%v, %v1), join(%w, %w1)
        join(%a: bv8, %b: bv8):
            %gap: bv8 = sub %b, %a
            %one: bv1 = eq %gap, 1:bv8
            br_if %one, ok, trap
        ok:
            ret 0:bv1
        trap:
            trap_exit[7]
    }";
    equivalent(&parse(symbolic)?, &zero, &FLAT)?;
    let reachable = parse(&symbolic.replace("eq %gap, 1:bv8", "eq %gap, 2:bv8"))?;
    let witness = mismatch(&reachable, &zero, &FLAT)?;
    assert_eq!(witness.left.exit, RamExit::Trap(ir_core::ast::TrapReason::Arch(7)));
    assert!(witness.left.events.is_empty());
    // An arm that folds away on each path does not spend the state budget when merged.
    let long = parse(&symbolic.replace("trap_exit[7]", "jump d1\n d1:\n jump d2\n d2:\n ret 0:bv1"))?;
    let limits = RamLimits { max_states: 5, max_blocks: 5, ..RamLimits::default() };
    assert!(verify_ram_equivalence(&long, &zero, &FLAT, limits)?.is_none());
    // `and %a, %b` is zero on each arm, which the merged operands do not fold to.
    let masked = |dead: &str| parse(&format!("fn @masked(%x: bv1, %v: bv64, %w: bv64) -> bv1 {{
        entry:
            %nv: bv64 = not %v
            %nw: bv64 = not %w
            br_if %x, join(%v, %nv), join(%w, %nw)
        join(%a: bv64, %b: bv64):
            %mask: bv64 = and %a, %b
            %zero: bv1 = eq %mask, 0:bv64
            br_if %zero, ok, dead
        ok:
            ret 0:bv1
        dead:
            {dead}
    }}"));
    let zero = parse("fn @zero(%x: bv1, %v: bv64, %w: bv64) -> bv1 { entry: ret 0:bv1 }")?;
    // An operation without a lowering on the dead arm.
    let wide = masked("%s: bv65535, %c: bv1, %o: bv1 = adc 0:bv65535, 0:bv65535, 0:bv1\n ret 0:bv1")?;
    equivalent(&wide, &zero, &FLAT)?;
    // Deciding the arm is dead needs gates; without them the check is inconclusive.
    let limits = RamLimits { max_gates: 0, ..RamLimits::default() };
    let error = verify_ram_equivalence(&masked("trap_exit[unimplemented]")?, &zero, &FLAT, limits).expect_err("no gates");
    assert!(error.contains("inconclusive"), "{error}");
    Ok(())
}

fn original(f: Function, target: Address, body: Function) -> Result<RamPlan,String> {
    let program = |at,f| Program::supplied(at,MachineKind::GbaAapcs,&AAPCS,f);
    RamPlan::originals(program(Address { pc: 0, context: ContextId(1) },f)?,[program(target,body)?]).map_err(|e|e.to_string())
}

fn opaque(left: &Function, right: &Function, stack: Option<PrivateStack>, equivalent: bool) -> Result<(),String> {
    let arg = left.blocks.iter().flat_map(|b|&b.insts).any(|i|matches!(i.op, Op::ReadReg(RegId(0),_) | Op::WriteReg(RegId(0),_)));
    let external = environment::external(SymbolId::new(0,0),arg.then_some(RegId(0)),[4,5,6,7,8,9,10,11,13].map(RegId),Coupling::SharedChannel(ChannelId(0)));
    let c = RamContract { private_stack:stack,..Default::default() };
    match verify_ram_conditional(left,right,&c,RamLimits::default(),&external)? {
        Answer::Abstract(m) if !equivalent => assert!(m.reasons.contains(&AbstractReason::OpaqueExternal)),
        Answer::Proved(ir_sat::receipt::EquationProof::Conditional(e)) if equivalent => {
            assert!(e.premises().contains(&ir_sat::receipt::PremiseId::declaration(&ir_sat::receipt::Axiom::External(external))));
        }
        other @ (Answer::Abstract(_) | Answer::Refuted(_) | Answer::Proved(_) | Answer::Inconclusive(_)) => panic!("unexpected conditional result: {other:?}"),
    }
    Ok(())
}

#[test]
fn abstract_replies_retain_sparse_ram_and_both_occurrence_clocks() -> Result<(),String> {
    let source = environment::external(SymbolId::new(0,7),[RegId(7),RegId(6),RegId(7)],[],Coupling::SharedChannel(ChannelId(5)));
    assert_eq!(&*source.arguments,&[RegId(6),RegId(7)]);
    let body = |out:&str| parse(&format!("fn @draw() -> bv8 {{ entry:
        %a:bv8 = read_mem[bv8, le, align=1] 16:bv64
        write_reg[7,bv8] %a
        %r:bv8 = read_input[1,bv8]
        write_reg[6,bv8] %r
        call 1:bv32, 0x2000:bv32, back
    back:
        %b:bv8 = read_mem[bv8, le, align=1] 17:bv64
        device_write[2,bv8] %b
        %after:bv8 = read_reg[7,bv8]
        %x:bv8 = and %a, %b
        %y:bv8 = and %x, %r
        %z:bv8 = and %y, %after
        ret {out}
    }}"));
    let Answer::Abstract(m) = verify_ram_conditional(&body("%z")?, &body("0:bv8")?, &FLAT, RamLimits::default(), &source)?
        else { panic!("external replies must remain abstract") };
    let ram = m.ram.expect("structured assignment");
    let initial = ram.initial.memory.get(&16).copied().or(ram.initial.default_byte).expect("initial byte");
    let replacement = ram.external[&(environment::Stream::Shared(5),0)].memory.as_ref().expect("external RAM");
    let after = replacement.bytes.get(&17).copied().or(replacement.default_byte).expect("replacement byte");
    assert_ne!(initial & after & ram.reads[&(0,Width::B8)].low_u64() as u8 & ram.replacements[&2][&RegId(7)].low_u64() as u8,0);
    Ok(())
}

/// Spills `x` below the stack pointer, calls out with r0 = x, and adds the reloaded spill
/// to the callee's r0.
const SPILL_ACROSS_CALL: &str = "fn @spill(%x: bv32) -> bv32 {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %slot: bv32 = sub %sp, 8:bv32
        %low: bv32 = sub %sp, 16:bv32
        write_reg[13, bv32] %low
        write_mem[bv32, le, align=4] %slot, %x
        write_reg[0, bv32] %x
        call 1:bv32, 0x2000:bv32, back
    back:
        %reload: bv32 = read_mem[bv32, le, align=4] %slot
        %r0: bv32 = read_reg[0, bv32]
        %sum: bv32 = add %reload, %r0
        write_reg[13, bv32] %sp
        ret %sum
}";

#[test]
fn spill_promotion_across_an_opaque_call_holds_only_with_a_private_frame() -> Result<(), String> {
    let (before, after) = promoted(SPILL_ACROSS_CALL)?;
    let private = Some(PrivateStack { sp: SP, frame: 4096, alignment: 8 });
    opaque(&before,&after,private,true)?;
    opaque(&before,&after,None,false)?;
    // A different argument is a different call, frame or not.
    let shifted = parse(&SPILL_ACROSS_CALL.replace(
        "write_reg[0, bv32] %x",
        "%x1: bv32 = add %x, 1:bv32\n        write_reg[0, bv32] %x1",
    ))?;
    opaque(&before,&shifted,private,false)?;
    // So is different RAM outside the frame, even when it is overwritten afterwards.
    let global = |before_call: &str| parse(&format!("fn @global(%x: bv32) -> () {{
        entry:
            write_mem[bv32, le, align=4] 0x1000:bv32, {before_call}:bv32
            call 1:bv32, 0x2000:bv32, back
        back:
            write_mem[bv32, le, align=4] 0x1000:bv32, 2:bv32
            ret
    }}"));
    opaque(&global("1")?,&global("3")?,private,false)?;
    // Only the preserved registers survive the call.
    let reload = |reg: u32, result: &str| parse(&format!("fn @reg(%x: bv32) -> bv32 {{
        entry:
            write_reg[{reg}, bv32] %x
            call 1:bv32, 0x2000:bv32, back
        back:
            %after: bv32 = read_reg[{reg}, bv32]
            ret {result}
    }}"));
    opaque(&reload(4,"%after")?,&reload(4,"%x")?,private,true)?;
    opaque(&reload(1,"%after")?,&reload(1,"%x")?,private,false)?;
    let source = environment::external(SymbolId::new(0,1),[],[],Coupling::Independent);
    let read = reload(1,"%after")?;
    assert!(matches!(verify_ram_conditional(&read,&read,&FLAT,RamLimits::default(),&source)?,Answer::Abstract(_)));
    Ok(())
}

/// Divides r0 by r1 through a call; a zero divisor gives 0.
const DIVIDE_CALL: &str = "fn @quotient(%n: bv32, %d: bv32) -> bv32 {
    entry:
        write_reg[0, bv32] %n
        write_reg[1, bv32] %d
        call 1:bv32, 0x3000:bv32, back
    back:
        %q: bv32 = read_reg[0, bv32]
        ret %q
}";

const DIVIDE_BODY: &str = "fn @divide() -> () {
    entry:
        %n: bv32 = read_reg[0, bv32]
        %d: bv32 = read_reg[1, bv32]
        %zero: bv1 = eq %d, 0:bv32
        br_if %zero, by_zero, divide
    by_zero:
        write_reg[0, bv32] 0:bv32
        ret
    divide:
        %q: bv32 = sdiv %n, %d
        write_reg[0, bv32] %q
        ret
}";

/// The call replaced by an inline `sdiv`, as a pass that knows the helper would.
const DIVIDE_INLINE: &str = "fn @quotient(%n: bv32, %d: bv32) -> bv32 {
    entry:
        write_reg[0, bv32] %n
        write_reg[1, bv32] %d
        %zero: bv1 = eq %d, 0:bv32
        %raw: bv32 = sdiv %n, %d
        %q: bv32 = select %zero, 0:bv32, %raw
        write_reg[0, bv32] %q
        ret %q
}";

#[test]
fn a_helper_call_and_its_replacement_are_checked_through_the_callee_body() -> Result<(), String> {
    let helper = Address { context: ContextId(1), pc: 0x3000 };
    let plan = original(parse(DIVIDE_CALL)?,helper,parse(DIVIDE_BODY)?)?;
    let contract = RamContract { calls:[Some(&plan),None],..Default::default() };
    let (call,inline) = (plan.original(),parse(DIVIDE_INLINE)?);
    equivalent(call,&inline,&contract)?;
    // Dropping the zero-divisor case differs at d = 0, replayed through the body.
    let unguarded = parse(&DIVIDE_INLINE.replace("select %zero, 0:bv32, %raw", "select %zero, %raw, %raw"))?;
    let cex = mismatch(call, &unguarded, &contract)?;
    assert_eq!(cex.inputs[1].low_u64(), 0, "{cex:#?}");
    assert_eq!(cex.left.exit, RamExit::Return(vec![Bits::from_u64(Width::B32, 0)]));
    // A helper body that is itself wrong is caught the same way.
    let wrong = DIVIDE_BODY.replace("sdiv %n, %d", "udiv %n, %d");
    let wrong = original(call.clone(),helper,parse(&wrong)?)?;
    let contract = RamContract { calls:[Some(&wrong),None],..Default::default() };
    mismatch(wrong.original(),&inline,&contract)?;
    assert!(verify_ram_equivalence(call,&inline,&contract,RamLimits::default()).is_err());
    Ok(())
}

#[test]
fn calls_without_a_callee_contract_are_rejected() -> Result<(), String> {
    let call = parse(DIVIDE_CALL)?;
    let error = verify_ram_equivalence(&call, &call, &FLAT, RamLimits::default()).expect_err("no call contract");
    assert!(error.contains("does not model calls"), "{error}");
    // Bodies for other targets do not cover this call.
    let plan = original(call.clone(),Address { context: ContextId(1), pc: 0x4000 },parse(DIVIDE_BODY)?)?;
    let elsewhere = RamContract { calls:[Some(&plan);2],..Default::default() };
    let error = verify_ram_equivalence(plan.original(),plan.original(),&elsewhere,RamLimits::default()).expect_err("no contract here");
    assert!(error.contains("does not model calls"), "{error}");
    // A callee that calls itself is cut off, not unrolled forever.
    let recursive = DIVIDE_BODY.replace("    by_zero:\n", "    by_zero:\n        call 1:bv32, 0x3000:bv32, again\n    again:\n");
    let plan = original(call,Address { context: ContextId(1), pc: 0x3000 },parse(&recursive)?)?;
    let looping = RamContract { calls:[Some(&plan);2],..Default::default() };
    let error = verify_ram_equivalence(plan.original(),plan.original(),&looping,RamLimits::default()).expect_err("recursive callee");
    assert!(error.contains("incomplete"), "{error}");
    Ok(())
}

#[test]
fn opaque_calls_keep_the_whole_allocated_frame() -> Result<(), String> {
    // An 8-bit stack pointer whose entry value is 128: the frame [0, 128) is fully
    // allocated at the call, and the spill at its bottom survives.
    let stack = PrivateStack { sp: SP, frame: 128, alignment: 128 };
    let deep = |depth: u32, value: u32| parse(&format!("fn @deep() -> bv8 {{
        entry:
            %sp: bv8 = read_reg[13, bv8]
            %low: bv8 = sub %sp, {depth}:bv8
            write_reg[13, bv8] %low
            write_mem[bv8, le, align=1] %low, {value}:bv8
            call 1:bv32, 0x2000:bv32, back
        back:
            %v: bv8 = read_mem[bv8, le, align=1] %low
            write_reg[13, bv8] %sp
            ret %v
    }}"));
    opaque(&deep(128,1)?,&deep(128,2)?,Some(stack),false)?;
    let error = opaque(&deep(130,1)?,&deep(130,1)?,Some(stack),true).expect_err("stack pointer below the frame");
    assert!(error.contains("outside the private frame"), "{error}");
    // Unless no input reaches the call: entry SP is 128 in every input of this contract.
    let dead = parse("fn @dead() -> bv8 {
        entry:
            %sp: bv8 = read_reg[13, bv8]
            %bottom: bv1 = eq %sp, 0:bv8
            br_if %bottom, low, done
        low:
            %up: bv8 = add %sp, 1:bv8
            write_reg[13, bv8] %up
            call 1:bv32, 0x2000:bv32, back
        back:
            write_reg[13, bv8] %sp
            ret 0:bv8
        done:
            ret 0:bv8
    }")?;
    opaque(&dead,&dead,Some(stack),true)?;
    Ok(())
}

#[test]
fn a_computed_call_target_that_names_a_body_is_not_treated_as_opaque() -> Result<(), String> {
    let computed = |r0: u32| parse(&format!("fn @computed() -> bv32 {{
        entry:
            %t: bv32 = add 0x2ff0:bv32, 16:bv32
            write_reg[0, bv32] {r0}:bv32
            call 1:bv32, %t, back
        back:
            %r: bv32 = read_reg[0, bv32]
            ret %r
    }}"));
    // The body keeps r0, so these differ; an opaque call would clobber r0 on both sides.
    let plan = original(computed(1)?,Address { context:ContextId(1), pc:0x3000 },parse("fn @nothing() -> () { entry: ret }")?)?;
    let contract = RamContract { calls:[Some(&plan),None],..Default::default() };
    let external = environment::external(SymbolId::new(0,0),[],[],Coupling::SharedChannel(ChannelId(0)));
    let error = verify_ram_conditional(plan.original(), &computed(2)?, &contract, RamLimits::default(),&external)
        .expect_err("a computed target that runs a body");
    assert!(error.contains("computed call target"), "{error}");
    Ok(())
}

#[test]
fn opaque_call_arguments_are_compared_word_by_word() -> Result<(), String> {
    // Packed behind the call's 96-bit address, this argument would not fit a bitvector.
    let wide = parse("fn @wide() -> () {
        entry:
            %x: bv65535 = read_reg[0, bv65535]
            call 1:bv32, 0x2000:bv32, back
        back:
            ret
    }")?;
    opaque(&wide,&wide,None,true)
}

#[test]
fn architectural_traps_preserve_prefix_and_do_not_certify_lift_bailouts() -> Result<(), String> {
    use ir_core::ast::TrapReason::Arch;
    use ir_sat::equiv::ObservationKind;
    let left = parse("fn @prefix() -> () { entry:
        trap[2]
        write_mem[bv8, le, align=1] 3:bv64, 42:bv8
        trap[3]
        trap_exit[3] }")?;
    equivalent(&left, &left, &FLAT)?;
    let right = parse("fn @early() -> () { entry: trap_exit[2] }")?;
    let w = mismatch(&left, &right, &FLAT)?;
    assert_eq!(w.left.exit, RamExit::Trap(Arch(3)));
    assert_eq!(w.right.exit, RamExit::Trap(Arch(2)));
    assert_eq!(w.left.events, [(ObservationKind::Trap(Arch(2)), None), (ObservationKind::Trap(Arch(3)), None)]);
    assert!(w.right.events.is_empty());
    assert_eq!(w.left.host_state[&1].memory[&3], 42);
    assert_eq!(w.left.memory[&3], 42);
    for body in ["trap_exit[unimplemented]", "trap[unimplemented]\n ret"] {
        let f = parse(&format!("fn @bail() -> () {{ entry: {body} }}"))?;
        let err = verify_ram_equivalence(&f, &f, &FLAT, RamLimits::default()).expect_err("synthetic trap");
        assert!(err.contains("unimplemented"), "{err}");
    }
    Ok(())
}

/// Floating point is lowered exactly; a reachable trap (a rounding mode above 3) is not
/// modeled and ends the check instead of proving it.
#[test]
fn floating_point_is_compared_and_traps_are_refused() -> Result<(), String> {
    let program = |op: &str, rm: &str| {
        parse(&format!("fn @f(%x: bv64, %rm: bv3) -> (bv64, bv5) {{
            entry:
                %r: bv64, %fl: bv5 = {op} %rm
                ret %r, %fl
        }}").replace("%rm\n", &format!("{rm}\n")))
    };
    let (added, doubled) = (program("fadd[f64, ieee] %x, %x,", "0:bv3")?, program(&format!("fmul[f64, ieee] %x, {:#x}:bv64,", 2.0f64.to_bits()), "0:bv3")?);
    equivalent(&added, &doubled, &FLAT)?;
    let tripled = program(&format!("fmul[f64, ieee] %x, {:#x}:bv64,", 3.0f64.to_bits()), "0:bv3")?;
    mismatch(&added, &tripled, &FLAT)?;
    let symbolic = program("fadd[f64, ieee] %x, %x,", "%rm")?;
    let error = verify_ram_equivalence(&symbolic, &symbolic, &FLAT, RamLimits::default());
    assert!(error.as_ref().is_err_and(|e| e.contains("floating-point traps")), "{error:?}");
    Ok(())
}
