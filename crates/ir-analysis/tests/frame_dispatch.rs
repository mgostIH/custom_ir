use arch_common::abi::AAPCS;
use ir_analysis::frame::recover;
use ir_core::{
    ast::{BlockId, Width},
    provenance::Site,
    text::parse,
};

#[test]
fn exact_slices_and_zero_extension_supply_stack_displacements() -> Result<(), String> {
    let function = parse(
        "fn @offsets() -> () {
        bb0:
            %sp: bv32 = read_reg[13, bv32]
            %high: bv8 = extract[8, bv8] 0x80f0ff:bv32
            %size: bv32 = zext[bv32] %high
            %local: bv32 = sub %sp, %size
            write_mem[bv32, le, align=4] %local, 0:bv32
            %low: bv8 = trunc[bv8] 0x1234:bv32
            %delta: bv32 = zext[bv32] %low
            %next: bv32 = add %local, %delta
            %value: bv32 = read_mem[bv32, le, align=4] %next
            ret
        }",
    )?;
    let frame = recover(&function, &AAPCS)?;
    assert_eq!(frame.slots.len(), 2);
    assert_eq!(
        frame.slots[&(-240, Width::B32)].writes,
        [Site::Inst(BlockId(0), 4)]
    );
    assert_eq!(
        frame.slots[&(-188, Width::B32)].reads,
        [Site::Inst(BlockId(0), 8)]
    );
    Ok(())
}
