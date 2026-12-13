use ir_core::{ast::{RegId, Width}, text::parse};
use ir_sat::{
    compare::{Contract, Observe, Proof, Side, Table, Verdict, compare},
    equiv::{RamExit, RamLimits},
};

fn run(left: &str, right: &str, contract: &Contract) -> Result<Verdict, String> {
    Ok(compare(&parse(left)?, &parse(right)?, contract, RamLimits { max_blocks: 8, ..RamLimits::default() }))
}

#[test]
fn first_fault_is_observed_even_when_neither_side_returns() -> Result<(), String> {
    let pair = |a, b| format!("fn @fault() -> () {{
        entry:
          %x:bv32 = read_mem[bv32, le, align=4] {a}:bv64
          %y:bv32 = read_mem[bv32, le, align=4] {b}:bv64
          ret
    }}");
    let Verdict::Divergent(d) = run(&pair(1, 3), &pair(3, 1), &Contract::default())? else { panic!("lost first fault") };
    assert_eq!(d.first, "exit.fault");
    assert_eq!(d.faults.map(|f| f.expect("fault").address), [1, 3]);
    assert_eq!(d.replay.left.exit, RamExit::Fault);
    assert_eq!(d.replay.right.exit, RamExit::Fault);
    assert!(matches!(run(&pair(1, 3), &pair(1, 4), &Contract::default())?, Verdict::Equivalent(_)));
    Ok(())
}

#[test]
fn hidden_snapshot_is_not_a_replayed_difference() -> Result<(), String> {
    let left = "fn @events() -> bv8 {
        entry:
          write_reg[7, bv8] 7:bv8
          device_write[2, bv8] 4:bv8
          %a:bv8 = read_input[1, bv8]
          ret %a
    }";
    let right = left.replace("7:bv8", "8:bv8");
    assert!(matches!(run(left, &right, &Contract::default())?, Verdict::Equivalent(_)));
    let c = Contract { observe: Observe::Events, ..Contract::default() };
    let Verdict::Divergent(d) = run(left, &right, &c)? else { panic!("missing host snapshot") };
    assert_eq!(d.first, "event[0].reg7");
    assert_eq!(d.replay.left.host_state[&0].registers[&RegId(7)].low_u64(), 7);
    assert_eq!(d.replay.right.host_state[&0].registers[&RegId(7)].low_u64(), 8);
    assert_eq!(d.replay.left.exit, RamExit::Return(vec![d.replay.host_reads[&(1, Width::B8)].clone()]));
    Ok(())
}

#[test]
fn immutable_byte_overlap_and_wrap_are_atomic_faults() -> Result<(), String> {
    let c = Contract { sides: [Side { table: Some(Table { base: 4, bytes: vec![99] }) }, Side::default()], ..Contract::default() };
    let store = |at| format!("fn @f() -> () {{ entry:
        write_mem[bv16, le, align=1] {at}:bv64, 1:bv16
        ret
    }}");
    let v = run(&store(3), &store(3), &c)?;
    let Verdict::Divergent(d) = v else { panic!("{v:?}") };
    assert!(d.faults[0].expect("write fault").write);
    assert!(d.faults[1].is_none());
    assert_eq!(d.replay.left.memory[&3], d.replay.memory.get(&3).copied().unwrap_or(d.replay.default_byte));
    assert!(matches!(run(&store(u64::MAX), &store(u64::MAX), &c)?, Verdict::Equivalent(_)));
    Ok(())
}

#[test]
fn neither_a_cut_model_nor_an_incomplete_entry_proves_a_result() -> Result<(), String> {
    let l = "fn @f(%x:bv1) -> bv8 { entry:
        br_if %x, again, exit
        again: jump again
        exit: ret 1:bv8
    }";
    let r = "fn @f(%x:bv1) -> bv8 { entry: ret 1:bv8 }";
    assert!(matches!(run(l, r, &Contract::default())?, Verdict::Unknown { kind: "loop", .. }));
    let f = parse("fn @slow() -> bv8 { entry: jump done\n done: ret 0:bv8 }")?;
    let limits = RamLimits { max_blocks: 1, ..RamLimits::default() };
    assert!(matches!(compare(&f, &f, &Contract::default(), limits), Verdict::Unknown { kind: "budget", .. }));
    let trap = "fn @t() -> () { entry: trap_exit[1] }";
    assert!(matches!(run(trap, trap, &Contract::default())?, Verdict::Unknown { .. }));
    Ok(())
}

#[test]
fn cut_requires_every_host_prefix_not_just_equal_terminal_values() -> Result<(), String> {
    let loop_ir = "fn @forever() -> () { entry: jump header
        header:
          %x:bv8 = read_input[1, bv8]
          device_write[2, bv8] %x
          jump header
    }";
    let c = Contract { observe: Observe::Events, ..Contract::default() };
    assert!(matches!(run(loop_ir, loop_ir, &c)?, Verdict::Equivalent(Proof::Lockstep { .. })));
    let changed = loop_ir.replace("write[2", "write[3");
    assert!(matches!(run(loop_ir, &changed, &c)?, Verdict::Unknown { .. }));
    Ok(())
}

#[test]
fn private_spills_across_a_table_lowering_need_only_public_ram_equality() -> Result<(), String> {
    let f = |slot, body: &str| format!("fn @lookup(%n:bv32) -> bv8 {{
        entry:
          %sp:bv64 = read_reg[4, bv64]
          %addr:bv64 = sub %sp, {slot}:bv64
          jump loop(%n, 0:bv8)
        loop(%i:bv32, %result:bv8):
          %done:bv1 = eq %i, 0:bv32
          br_if %done, exit, update
        update:
          %idx:bv32 = and %i, 1:bv32
          {body}
        save(%value:bv8):
          write_mem[bv8, le, align=1] %addr, %value
          %reload:bv8 = read_mem[bv8, le, align=1] %addr
          %next:bv32 = sub %i, 1:bv32
          jump loop(%next, %reload)
        exit: ret %result
    }}");
    let branch = f(1, "%even:bv1 = eq %idx, 0:bv32\n br_if %even, save(3:bv8), save(5:bv8)");
    let table = f(8, "%at:bv32 = add %idx, 4096:bv32\n %byte:bv8 = read_mem[bv8, le, align=1] %at\n jump save(%byte)");
    let c = Contract { private_stack: Some(ir_sat::equiv::PrivateStack { sp: RegId(4), frame: 8, alignment: 8 }),
        observe: Observe::Ram, sides: [Side::default(), Side { table: Some(Table { base: 4096, bytes: vec![3, 5] }) }],
        ..Contract::default() };
    let result = run(&branch, &table, &c)?;
    assert!(matches!(result, Verdict::Equivalent(Proof::Lockstep { .. })), "{result:?}");
    Ok(())
}
