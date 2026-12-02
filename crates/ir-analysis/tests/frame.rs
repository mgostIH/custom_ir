use arch_common::Abi;
use arch_gba::AAPCS;
use arch_x86::SYSV;
use ir_analysis::frame::{SlotKind, recover};
use ir_core::{
    ast::{BlockId, RegId, Width},
    provenance::Site,
    text::parse,
};

fn inst(block: u32, index: usize) -> Site {
    Site::Inst(BlockId(block), index)
}

#[test]
fn tracks_arm_writeback_frame_pointer_and_spills() -> Result<(), String> {
    let f = parse(
        "fn @spills(%v: bv32) -> () {
        bb0:
            %entry: bv32 = read_reg[13, bv32]
            %bytes: bv32 = const 8
            %allocated: bv32, %borrow: bv1, %overflow: bv1 = sbb %entry, %bytes, 0:bv1
            write_reg[13, bv32] %allocated
            write_reg[11, bv32] %allocated
            %spill: bv32 = add 4:bv32, %allocated
            write_mem[bv32, le, align=4] %spill, %v
            %fp: bv32 = read_reg[11, bv32]
            %reload: bv32 = sub %fp, 0xfffffffc:bv32
            %value: bv32 = read_mem[bv32, le, align=4] %reload
            %narrow: bv16 = read_mem[bv16, le, align=2] %reload
            %sp: bv32 = read_reg[13, bv32]
            %arg: bv32 = add %sp, 12:bv32
            %incoming: bv32 = read_mem[bv32, le, align=4] %arg
            %restored: bv32 = sub %sp, 0xfffffff8:bv32
            write_reg[13, bv32] %restored
            %end: bv32 = read_reg[13, bv32]
            %base: bv32 = read_mem[bv32, le, align=4] %end
            ret
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(frame.slots.len(), 4);
    let spill = &frame.slots[&(-4, Width::B32)];
    assert_eq!(
        (spill.offset, spill.width, spill.kind),
        (-4, Width::B32, SlotKind::Local)
    );
    assert_eq!(spill.writes, [inst(0, 6)]);
    assert_eq!(spill.reads, [inst(0, 9)]);
    assert_eq!(frame.slots[&(-4, Width::B16)].reads, [inst(0, 10)]);
    assert_eq!(frame.slots[&(0, Width::B32)].kind, SlotKind::Incoming);
    assert_eq!(frame.slots[&(0, Width::B32)].reads, [inst(0, 17)]);
    assert_eq!(frame.slots[&(4, Width::B32)].kind, SlotKind::Incoming);
    assert_eq!(frame.slots[&(4, Width::B32)].reads, [inst(0, 13)]);
    Ok(())
}

#[test]
fn uses_the_x86_abi_stack_register_and_pointer_width() -> Result<(), String> {
    let f = parse(
        "fn @x86() -> () {
        bb0:
            %rsp: bv64 = read_reg[4, bv64]
            %other: bv64 = read_reg[13, bv64]
            %allocated: bv64, %borrow: bv1, %overflow: bv1 = sbb %rsp, 16:bv64, 0:bv1
            write_reg[4, bv64] %allocated
            %next: bv64 = read_reg[4, bv64]
            %address: bv64 = add %next, 0xfffffffffffffff8:bv64
            %stack: bv64 = read_mem[bv64, le, align=8] %address
            %unknown: bv64 = read_mem[bv64, le, align=8] %other
            ret
        }",
    )?;
    let frame = recover(&f, &SYSV)?;
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(frame.slots[&(-24, Width::B64)].reads, [inst(0, 6)]);
    assert!(recover(&f, &AAPCS)?.slots.is_empty());
    Ok(())
}

#[test]
fn preserves_agreeing_register_and_ssa_facts_across_a_loop() -> Result<(), String> {
    let f = parse(
        "fn @stable(%again: bv1) -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %initial: bv32 = sub %sp, 8:bv32
            write_reg[13, bv32] %initial
            jump loop(%initial, %initial)
        loop(%current: bv32, %alias: bv32):
            %reg: bv32 = read_reg[13, bv32]
            %from_reg: bv32 = read_mem[bv32, le, align=4] %reg
            %from_phi: bv32 = read_mem[bv32, le, align=4] %current
            %lower: bv32 = sub %alias, 4:bv32
            write_reg[13, bv32] %lower
            %restore: bv32 = add %lower, 4:bv32
            write_reg[13, bv32] %restore
            br_if %again, loop(%alias, %current), exit
        exit:
            %end: bv32 = read_reg[13, bv32]
            %value: bv32 = read_mem[bv32, le, align=4] %end
            ret
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(
        frame.slots[&(-8, Width::B32)].reads,
        [inst(1, 1), inst(1, 2), inst(2, 1)]
    );
    Ok(())
}

#[test]
fn discards_provisional_facts_when_backedge_swaps_distinct_offsets() -> Result<(), String> {
    let f = parse(
        "fn @changing(%stop: bv32) -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %local: bv32 = sub %sp, 16:bv32
            jump loop(%sp, %local, 0:bv32)
        loop(%first: bv32, %second: bv32, %i: bv32):
            %a: bv32 = add %first, 4:bv32
            %b: bv32 = add %second, 4:bv32
            %done: bv1 = eq %i, %stop
            %next: bv32 = add %i, 1:bv32
            br_if %done, observe, latch
        observe:
            %a_addr: bv32 = add %a, 4:bv32
            %b_addr: bv32 = add %b, 4:bv32
            %x: bv32 = read_mem[bv32, le, align=4] %a_addr
            %y: bv32 = read_mem[bv32, le, align=4] %b_addr
            %still_sp: bv32 = read_reg[13, bv32]
            %stable: bv32 = read_mem[bv32, le, align=4] %still_sp
            ret
        latch:
            jump loop(%second, %first, %next)
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(frame.slots[&(0, Width::B32)].reads, [inst(2, 5)]);
    Ok(())
}

#[test]
fn entry_backedge_joins_against_the_external_stack_pointer() -> Result<(), String> {
    let f = parse(
        "fn @entry_cycle(%again: bv1) -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %v: bv32 = read_mem[bv32, le, align=4] %sp
            %new: bv32 = sub %sp, 4:bv32
            write_reg[13, bv32] %new
            br_if %again, entry, exit
        exit:
            ret
        }",
    )?;
    assert!(recover(&f, &AAPCS)?.slots.is_empty());
    Ok(())
}

#[test]
fn merges_only_agreeing_register_and_ssa_facts_at_a_diamond() -> Result<(), String> {
    let f = parse(
        "fn @diamond(%branch: bv1) -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %shallow: bv32 = sub %sp, 8:bv32
            %deep: bv32 = sub %sp, 16:bv32
            br_if %branch, left, right
        left:
            write_reg[13, bv32] %shallow
            write_reg[11, bv32] %shallow
            jump join(%shallow, %shallow)
        right:
            write_reg[13, bv32] %deep
            write_reg[11, bv32] %shallow
            jump join(%deep, %shallow)
        join(%ambiguous: bv32, %known: bv32):
            %reg: bv32 = read_reg[13, bv32]
            %unknown_reg: bv32 = read_mem[bv32, le, align=4] %reg
            %unknown_phi: bv32 = read_mem[bv32, le, align=4] %ambiguous
            %from_phi: bv32 = read_mem[bv32, le, align=4] %known
            %agreed: bv32 = read_reg[11, bv32]
            %from_reg: bv32 = read_mem[bv32, le, align=4] %agreed
            ret
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(
        frame.slots[&(-8, Width::B32)].reads,
        [inst(3, 3), inst(3, 5)]
    );
    Ok(())
}

#[test]
fn rounds_down_only_where_the_abi_guarantees_entry_alignment() -> Result<(), String> {
    let f = parse(
        "fn @aligned() -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %unaligned: bv32 = sub %sp, 5:bv32
            %aligned: bv32 = and 0xfffffff8:bv32, %unaligned
            write_reg[13, bv32] %aligned
            %known: bv32 = read_reg[13, bv32]
            %value: bv8 = read_mem[bv8, le, align=1] %known
            %too_strict: bv32 = and %known, 0xfffffff0:bv32
            write_reg[13, bv32] %too_strict
            %unknown: bv32 = read_reg[13, bv32]
            %other: bv8 = read_mem[bv8, le, align=1] %unknown
            ret
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(frame.slots[&(-8, Width::B8)].reads, [inst(0, 5)]);
    Ok(())
}

#[test]
fn calls_invalidate_caller_saved_registers_but_not_ssa_snapshots() -> Result<(), String> {
    let f = parse(
        "fn @call() -> () {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %local: bv32 = sub %sp, 4:bv32
            write_reg[11, bv32] %local
            write_reg[0, bv32] %local
            call 0:bv32, 0x1000:bv32, resume(%local)
        resume(%before: bv32):
            %volatile: bv32 = read_reg[0, bv32]
            %x: bv32 = read_mem[bv32, le, align=4] %volatile
            %saved: bv32 = read_reg[11, bv32]
            %y: bv32 = read_mem[bv32, le, align=4] %saved
            %after: bv32 = read_reg[13, bv32]
            %z: bv32 = read_mem[bv32, le, align=4] %after
            %original: bv32 = read_mem[bv32, le, align=4] %before
            ret
        }",
    )?;
    let abi = Abi {
        callee_saved: &[RegId(11)],
        ..AAPCS
    };
    let frame = recover(&f, &abi)?;
    assert_eq!(frame.slots.len(), 2);
    assert_eq!(
        frame.slots[&(-4, Width::B32)].reads,
        [inst(1, 3), inst(1, 6)]
    );
    assert_eq!(frame.slots[&(0, Width::B32)].reads, [inst(1, 5)]);
    Ok(())
}

#[test]
fn opaque_events_drop_register_facts_but_keep_immutable_addresses() -> Result<(), String> {
    for event in [
        "%device: bv32 = device_read[7, bv32]",
        "device_write[7, bv32] 0:bv32",
        "barrier[7]",
        "trap[7]",
    ] {
        let f = parse(&format!(
            "fn @opaque() -> () {{
            entry:
                %entry_sp: bv32 = read_reg[13, bv32]
                write_reg[11, bv32] %entry_sp
                {event}
                %sp: bv32 = read_reg[13, bv32]
                %x: bv32 = read_mem[bv32, le, align=4] %sp
                %fp: bv32 = read_reg[11, bv32]
                %y: bv32 = read_mem[bv32, le, align=4] %fp
                %snapshot: bv32 = read_mem[bv32, le, align=4] %entry_sp
                write_reg[13, bv32] %entry_sp
                %restored: bv32 = read_reg[13, bv32]
                %z: bv32 = read_mem[bv32, le, align=4] %restored
                ret
            }}",
        ))?;
        let frame = recover(&f, &AAPCS)?;
        assert_eq!(frame.slots.len(), 1, "{event}");
        assert_eq!(
            frame.slots[&(0, Width::B32)].reads,
            [inst(0, 7), inst(0, 10)],
            "{event}"
        );
    }
    Ok(())
}
