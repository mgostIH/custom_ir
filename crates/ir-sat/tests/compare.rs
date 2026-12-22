use ir_core::{ast::{RegId, Width}, text::parse};
use ir_sat::{
    compare::{Contract, MAX_ROM_BYTES, Observe, Proof, SEGMENT_WORK, Side, Table, Verdict, compare},
    equiv::{PrivateStack, RamExit, RamLimits},
};

fn run(left: &str, right: &str, contract: &Contract) -> Result<Verdict, String> {
    Ok(compare(&parse(left)?, &parse(right)?, contract, RamLimits { max_blocks: 8, ..RamLimits::default() }))
}

#[test]
fn checked_invocations_keep_side_owners_faults_and_cut_writes() -> Result<(), Box<dyn std::error::Error>> {
    use ir_sat::receipt::{MachineKind,Program,RamPlan};
    use ir_core::{ast::ContextId,provenance::Address};
    let bind = |looping:bool,byte:u8| -> Result<RamPlan,Box<dyn std::error::Error>> {
        let program = |pc,text:&str| Program::supplied(Address { context:ContextId(1),pc },MachineKind::GbaAapcs,&arch_common::abi::AAPCS,parse(text)?);
        let root = program(0,if looping { "fn @root() -> () { entry: jump head
                 head: call 1:bv32, 32:bv32, back
                 back: %more:bv1 = read_input[1,bv1]
                 br_if %more, head, exit
                 exit: ret }" } else { "fn @root() -> () { entry: call 1:bv32, 32:bv32, exit
                 exit: ret }" })?;
        let mid = program(32,"fn @mid() -> () { entry: call 1:bv32, 64:bv32, exit
                 exit: ret }")?;
        let leaf = program(64,&format!("fn @leaf() -> () {{ entry:
                 %x:bv8 = read_input[1,bv8]
                 write_reg[7,bv8] {byte}:bv8
                 write_mem[bv16, le, align=1] 3:bv64, {byte}:bv16
                 ret }}"))?;
        Ok(RamPlan::originals(root,[mid,leaf])?)
    };
    let (a,b)=(bind(false,1)?,bind(false,2)?);
    let mut c = Contract { calls:[Some(&a),Some(&b)],..Contract::default() };
    let check = |c:&Contract|compare(a.original(),b.original(),c,RamLimits::default());
    assert!(matches!(check(&c),Verdict::Equivalent(_)));
    c.registers.insert(RegId(7));
    let Verdict::Divergent(d)=check(&c) else {panic!("callee register ignored")};
    assert_eq!(d.replay.left.registers[&RegId(7)].low_u64(),1);
    assert_eq!(d.replay.right.registers[&RegId(7)].low_u64(),2);
    c.sides[0].table=Some(Table {base:4,bytes:vec![0]});
    let Verdict::Divergent(d)=check(&c) else {panic!("callee overlay ignored")};
    assert!(d.faults[0].is_some_and(|f| f.address==3 && f.write));
    assert!(d.faults[1].is_none());
    assert_eq!(d.replay.left.memory[&3],d.replay.memory.get(&3).copied().unwrap_or(d.replay.default_byte));
    let (a,b)=(bind(true,1)?,bind(true,2)?);
    for other in [&a,&b] {
        let c=Contract { calls:[Some(&a),Some(other)], observe:Observe::Ram, ..Contract::default() };
        let v=compare(a.original(),other.original(),&c,RamLimits::default());
        if std::ptr::eq(other,&a) {
            assert!(matches!(v,Verdict::Equivalent(Proof::Lockstep{..})),"{v:?}");
        } else {
            let Verdict::Divergent(d)=v else {panic!("{v:?}")};
            assert_eq!(d.replay.left.memory[&3],1);
            assert_eq!(d.replay.right.memory[&3],2);
        }
    }
    Ok(())
}

#[test]
fn notifications_and_terminating_exceptions_are_different_observations() -> Result<(), String> {
    use ir_core::ast::TrapReason::Arch;
    let exit = "fn @gp() -> () { entry: trap_exit[2] }";
    let ss = "fn @ss() -> () { entry: trap_exit[3] }";
    let notify = "fn @notify() -> () { entry: trap[2]\n ret }";
    let resume = "fn @resume() -> () { entry: ret }";
    let c = Contract::default();
    assert!(matches!(run(exit, exit, &c)?, Verdict::Equivalent(_)));
    let Verdict::Divergent(d) = run(exit, ss, &c)? else { panic!("distinct exits") };
    assert_eq!(d.first, "exit.trap");
    assert_eq!(d.replay.left.exit, RamExit::Trap(Arch(2)));
    assert_eq!(d.replay.right.exit, RamExit::Trap(Arch(3)));
    let Verdict::Divergent(d) = run(notify, exit, &c)? else { panic!("notification must resume") };
    assert_eq!(d.replay.left.exit, RamExit::Return(vec![]));
    assert_eq!(d.replay.right.exit, RamExit::Trap(Arch(2)));
    assert!(matches!(run(notify, resume, &c)?, Verdict::Divergent(_)));
    let bailout = "fn @bail() -> () { entry: trap[unimplemented]\n ret }";
    assert!(matches!(run(bailout, bailout, &c)?, Verdict::Unknown { .. }));
    let write = |v, event| format!("fn @write() -> () {{ entry:
        write_mem[bv8, le, align=1] 3:bv64, {v}:bv8
        {event}
        trap_exit[2] }}");
    for (observe, event) in [(Observe::Ram, ""), (Observe::Events, "trap[2]")] {
        let c = Contract { observe, ..Contract::default() };
        let Verdict::Divergent(d) = run(&write(7,event), &write(9,event), &c)? else { panic!("lost committed write") };
        assert_eq!(d.replay.left.memory[&3], 7);
        assert_eq!(d.replay.right.memory[&3], 9);
        assert_eq!(d.replay.left.exit, d.replay.right.exit);
    }
    Ok(())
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
    let c = Contract { sides: [Side { table: Some(Table { base: 4, bytes: vec![99] }), ..Side::default() }, Side::default()], ..Contract::default() };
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
    let trap = "fn @t() -> () { entry: trap_exit[unimplemented] }";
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
        observe: Observe::Ram, sides: [Side::default(), Side { table: Some(Table { base: 4096, bytes: vec![3, 5] }), ..Side::default() }],
        ..Contract::default() };
    let result = run(&branch, &table, &c)?;
    assert!(matches!(result, Verdict::Equivalent(Proof::Lockstep { .. })), "{result:?}");
    Ok(())
}

#[test]
fn wrapping_access_is_an_observed_fault_even_with_canonical_addresses() -> Result<(), String> {
    let c = Contract { canonical_48: true, ..Contract::default() };
    for (access, write) in [
        ("%v:bv16 = read_mem[bv16, le, align=1] 0xffffffffffffffff:bv64", false),
        ("write_mem[bv16, le, align=1] 0xffffffffffffffff:bv64, 1:bv16", true),
    ] {
        let left = format!("fn @wrap() -> () {{ entry:\n {access}\n ret\n}}");
        let result = run(&left, "fn @plain() -> () { entry: ret }", &c)?;
        let Verdict::Divergent(d) = result else { panic!("{result:?}") };
        assert_eq!(d.first, "exit.fault");
        let fault = d.faults[0].expect("fault in the left execution");
        assert_eq!((fault.address, fault.access.width, fault.write), (u64::MAX, Width::B16, write));
        assert_eq!(d.replay.left.exit, RamExit::Fault);
        assert_eq!(d.replay.right.exit, RamExit::Return(vec![]));
    }
    Ok(())
}

#[test]
fn empty_canonical_step_domain_cannot_prove_a_loop() -> Result<(), String> {
    let c = Contract { canonical_48: true, ..Contract::default() };
    // The second address is symbolic at the cut. Only the retained equality
    // with its initial value makes the canonical step domain empty.
    for address in ["0x800000000000:bv64", "%addr"] {
        let program = format!("fn @loop() -> () {{
            entry: jump header(0x800000000000:bv64)
            header(%addr:bv64):
              %x:bv8 = read_mem[bv8, le, align=1] {address}
              jump header(%addr)
        }}");
        let result = run(&program, &program, &c)?;
        assert!(matches!(result, Verdict::Unknown { kind: "loop", .. }), "{result:?}");
        let valid = program.replace("0x800000000000", "0xffff800000000000");
        assert!(matches!(run(&valid, &valid, &c)?, Verdict::Equivalent(Proof::Lockstep { .. })));
    }
    Ok(())
}

#[test]
fn canonical_domain_guards_access_endpoints_stores_and_near_targets() -> Result<(), String> {
    let binary = Contract { canonical_48: true, ..Contract::default() };
    for (op, addr) in [
        ("%v:bv16 = read_mem[bv16, le, align=1] %a", "0x7fffffffffff"),
        ("write_mem[bv8, le, align=1] %a, 1:bv8", "0xffff7fffffffffff"),
        ("indirect_jump 0:bv32, %a", "0x800000000000"),
    ] {
        let terminal = if op.starts_with("indirect") { "" } else { "\n ret 1:bv8" };
        let left = format!("fn @f(%a:bv64) -> bv8 {{
            entry:
              %invalid:bv1 = eq %a, {addr}:bv64
              br_if %invalid, special, valid
            special:
              {op}{terminal}
            valid: ret 0:bv8
        }}");
        let right = "fn @g(%a:bv64) -> bv8 { entry: ret 0:bv8 }";
        assert!(matches!(run(&left, right, &Contract::default())?, Verdict::Divergent(_)), "{left}");
        assert!(matches!(run(&left, right, &binary)?, Verdict::Equivalent(_)), "{left}");
        let high = left.replace(addr, "0xffff800000000000");
        let Verdict::Divergent(d) = run(right, &high, &binary)? else { panic!("{high}") };
        assert_eq!(d.replay.inputs[0].low_u64(), 0xffff800000000000);
    }
    Ok(())
}

#[test]
fn exact_image_excludes_noncanonical_paths_from_comparison() -> Result<(), String> {
    // The true byte forces bit 47. Only the skip path is in the domain.
    let ranges = [(0x4000, &[1_u8; 4096][..])];
    let image = ir_passes::ReadOnlyImage::new(&ranges)?;
    let c = Contract { canonical_48: true, sides: [Side::default(), Side { image: (&image).into(), ..Side::default() }],
        ..Contract::default() };
    for terminal in ["indirect_jump 0:bv32, %address", "%v:bv8 = read_mem[bv8, le, align=1] %address\n ret 1:bv8"] {
        let right = format!("fn @f(%p:bv64) -> bv8 {{
            entry:
              %selected:bv1 = eq %p, 16384:bv64
              br_if %selected, lookup, skip
            lookup:
              %b:bv8 = read_mem[bv8, le, align=1] %p
              %w:bv64 = zext[bv64] %b
              %address:bv64 = shl %w, 47:bv64
              {terminal}
            skip: ret 0:bv8
        }}");
        let result = run("fn @g(%p:bv64) -> bv8 { entry: ret 0:bv8 }", &right, &c)?;
        assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
    }
    Ok(())
}

#[test]
fn large_immutable_image_cannot_certify_vacuous_canonical_domain() -> Result<(), String> {
    let body = "fn @f(%i:bv64) -> bv8 {
        entry:
          %off:bv64 = and %i, 1:bv64
          %ptr:bv64 = add 16384:bv64, %off
          %b:bv8 = read_mem[bv8, le, align=1] %ptr
          %w:bv64 = zext[bv64] %b
          %addr:bv64 = shl %w, 47:bv64
          %v:bv8 = read_mem[bv8, le, align=1] %addr
          ret %v
    }";
    let ones = [(0x4000, &[1_u8; 257][..])];
    let img_ones = ir_passes::ReadOnlyImage::new(&ones)?;
    let c_ones = Contract {
        canonical_48: true,
        sides: [
            Side { image: (&img_ones).into(), ..Side::default() },
            Side { image: (&img_ones).into(), ..Side::default() },
        ],
        ..Contract::default()
    };
    let vacuous = run(body, body, &c_ones)?;
    assert!(matches!(vacuous, Verdict::Unknown { kind: "contract", .. }), "{vacuous:?}");

    let zeros = [(0x4000, &[0_u8; 257][..])];
    let img_zeros = ir_passes::ReadOnlyImage::new(&zeros)?;
    let c_zeros = Contract {
        canonical_48: true,
        sides: [
            Side { image: (&img_zeros).into(), ..Side::default() },
            Side { image: (&img_zeros).into(), ..Side::default() },
        ],
        ..Contract::default()
    };
    assert!(matches!(run(body, body, &c_zeros)?, Verdict::Equivalent(_)));

    // Lockstep entry loading from an all-ones large span cannot certify an empty step domain.
    let vacuous_loop = "fn @loop_store(%i:bv64) -> bv8 {
        entry:
          %off:bv64 = and %i, 1:bv64
          %ptr:bv64 = add 16384:bv64, %off
          %b:bv8 = read_mem[bv8, le, align=1] %ptr
          %w:bv64 = zext[bv64] %b
          %addr:bv64 = shl %w, 47:bv64
          jump head(%addr)
        head(%p:bv64):
          write_mem[bv8, le, align=1] %p, 0:bv8
          jump head(%p)
    }";
    let vacuous_step = run(vacuous_loop, vacuous_loop, &c_ones)?;
    assert!(
        matches!(vacuous_step, Verdict::Unknown { kind: "loop", ref reason } if reason.contains("empty paired step domain")),
        "{vacuous_step:?}"
    );

    // An unrelated large span at 0x4000 must not block lockstep on reads confined to i & 1.
    let disjoint_loop = "fn @loop_disjoint(%i:bv64, %n:bv64) -> bv8 {
        entry:
          jump head(%n, 0:bv8)
        head(%rem:bv64, %acc:bv8):
          %done:bv1 = eq %rem, 0:bv64
          br_if %done, exit, step
        step:
          %addr:bv64 = and %i, 1:bv64
          %v:bv8 = read_mem[bv8, le, align=1] %addr
          %next_acc:bv8 = add %acc, %v
          %next_rem:bv64 = sub %rem, 1:bv64
          jump head(%next_rem, %next_acc)
        exit:
          ret %acc
    }";
    assert!(matches!(run(disjoint_loop, disjoint_loop, &c_ones)?, Verdict::Equivalent(Proof::Lockstep { .. })));

    // Exact table overlays covering a large span must still certify lockstep.
    let overlay_loop = "fn @loop_overlay(%i:bv64, %n:bv64) -> bv8 {
        entry:
          jump head(%n, 0:bv8)
        head(%rem:bv64, %acc:bv8):
          %done:bv1 = eq %rem, 0:bv64
          br_if %done, exit, step
        step:
          %off:bv64 = and %i, 1:bv64
          %addr:bv64 = add 16384:bv64, %off
          %v:bv8 = read_mem[bv8, le, align=1] %addr
          %next_acc:bv8 = add %acc, %v
          %next_rem:bv64 = sub %rem, 1:bv64
          jump head(%next_rem, %next_acc)
        exit:
          ret %acc
    }";
    let c_overlay = Contract {
        canonical_48: true,
        sides: [
            Side { table: Some(Table { base: 0x4000, bytes: vec![3, 5] }), image: (&img_ones).into() },
            Side { table: Some(Table { base: 0x4000, bytes: vec![3, 5] }), image: (&img_ones).into() },
        ],
        ..Contract::default()
    };
    assert!(matches!(run(overlay_loop, overlay_loop, &c_overlay)?, Verdict::Equivalent(Proof::Lockstep { .. })));

    // A valid 257-byte span ending at u64::MAX must not overflow.
    let top = [(u64::MAX - 256, &[0_u8; 257][..])];
    let img_top = ir_passes::ReadOnlyImage::new(&top)?;
    let c_top = Contract {
        canonical_48: true,
        sides: [
            Side { image: (&img_top).into(), ..Side::default() },
            Side { image: (&img_top).into(), ..Side::default() },
        ],
        ..Contract::default()
    };
    assert!(matches!(run(disjoint_loop, disjoint_loop, &c_top)?, Verdict::Equivalent(Proof::Lockstep { .. })));
    Ok(())
}

#[test]
fn symbolic_word_table_matches_arithmetic_until_high_entry_changes() -> Result<(), String> {
    let direct = "fn @direct(%i:bv32) -> bv32 {
        entry:
          %n:bv32 = and %i, 255:bv32
          %result:bv32 = mul %n, 257:bv32
          ret %result
    }";
    let lookup = "fn @lookup(%i:bv32) -> bv32 {
        entry:
          %n:bv32 = and %i, 255:bv32
          %offset:bv32 = shl %n, 2:bv32
          %p:bv32 = add %offset, 4096:bv32
          %result:bv32 = read_mem[bv32, le, align=4] %p
          ret %result
    }";
    let mut bytes: Vec<_> = (0..256u32).flat_map(|i| (i * 257).to_le_bytes()).collect();
    for changed in [false, true] {
        if changed { bytes[4 * 247 + 3] ^= 1; }
        let ranges = [(4096, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&ranges)?;
        let c = Contract { sides: [Side::default(), Side { image: (&image).into(), ..Side::default() }], ..Contract::default() };
        let result = run(direct, lookup, &c)?;
        if changed {
            let Verdict::Divergent(d) = result else { panic!("{result:?}") };
            assert_eq!(d.first, "return[0]");
            assert_eq!(d.replay.inputs[0].low_u64() & 255, 247);
        } else {
            assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
        }
    }
    Ok(())
}

#[test]
fn large_overlay_charges_only_visible_loader_bytes() -> Result<(), String> {
    let bytes = vec![3; 160_002];
    let spans = [(0, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let contract = Contract { sides: [Side { image: (&image).into(),
        table: Some(Table { base: 1, bytes: vec![7; 160_000] }) }, Side::default()], ..Default::default() };
    let load = "fn @visible(%i:bv64) -> bv8 { entry:
        %x:bv8 = read_mem[bv8, le, align=1] %i
        ret 42:bv8
    }";
    let result = run(load, load, &contract)?;
    assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
    for (i, expected) in [(0,3),(1,7),(160000,7),(160001,3)] {
        let left = load.replace("%i\n", &format!("{i}:bv64\n")).replace("ret 42:bv8", "ret %x");
        let right = load.replace("42:bv8", &format!("{expected}:bv8"));
        assert!(matches!(run(&left, &right, &contract)?, Verdict::Equivalent(_)));
    }
    Ok(())
}

const IMAGE_BASE: u64 = 0x100000;
const IMAGE_LEN: usize = 0x80001;
const READ_BYTE: &str = "fn @load(%p:bv64) -> bv8 { entry:
    %x:bv8 = read_mem[bv8, le, align=1] %p
    ret %x
}";

fn returned(exit: &RamExit) -> u64 {
    let RamExit::Return(values) = exit else { panic!("{exit:?}") };
    values[0].low_u64()
}

#[test]
fn large_identical_images_share_symbolic_reads_but_not_offsets() -> Result<(), String> {
    let bytes: Vec<_> = (0..IMAGE_LEN).map(|i| i as u8).collect();
    let copy = bytes.clone();
    let left = [(IMAGE_BASE, bytes.as_slice())];
    let right = [(IMAGE_BASE, copy.as_slice())];
    let images = [ir_passes::ReadOnlyImage::new(&left)?, ir_passes::ReadOnlyImage::new(&right)?];
    let c = Contract { sides: images.each_ref().map(|img| Side { image: img.into(), ..Side::default() }), ..Contract::default() };
    let result = run(READ_BYTE, READ_BYTE, &c)?;
    assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");

    // Keep both loads unconstrained during construction, but allow a
    // difference to be observed only when both bytes are in the image.
    let shifted = |offset| format!("fn @next(%p:bv64) -> bv8 {{ entry:
        %q:bv64 = add %p, {offset}:bv64
        %x:bv8 = read_mem[bv8, le, align=1] %q
        %index:bv64 = sub %p, {IMAGE_BASE}:bv64
        %inside:bv1 = ult %index, {}:bv64
        br_if %inside, observe, skip
      observe: ret %x
      skip: ret 0:bv8
    }}", IMAGE_LEN - 1);
    let result = run(&shifted(0), &shifted(1), &c)?;
    let Verdict::Divergent(d) = result else { panic!("{result:?}") };
    assert_eq!(d.first, "return[0]");
    let p = d.replay.inputs[0].low_u64();
    assert!((IMAGE_BASE..IMAGE_BASE + IMAGE_LEN as u64 - 1).contains(&p));
    let index = (p - IMAGE_BASE) as usize;
    assert_eq!(returned(&d.replay.left.exit), u64::from(bytes[index]));
    assert_eq!(returned(&d.replay.right.exit), u64::from(bytes[index + 1]));
    assert_ne!(returned(&d.replay.left.exit), returned(&d.replay.right.exit));
    Ok(())
}

#[test]
fn one_changed_byte_in_large_coincident_images_has_an_exact_witness() -> Result<(), String> {
    let bytes = vec![0x51; IMAGE_LEN];
    let mut changed = bytes.clone();
    let offset = 0x52345;
    changed[offset] ^= 0x80;
    let left = [(IMAGE_BASE, bytes.as_slice())];
    let right = [(IMAGE_BASE, changed.as_slice())];
    let images = [ir_passes::ReadOnlyImage::new(&left)?, ir_passes::ReadOnlyImage::new(&right)?];
    let c = Contract { sides: images.each_ref().map(|img| Side { image: img.into(), ..Side::default() }), ..Contract::default() };
    let result = run(READ_BYTE, READ_BYTE, &c)?;
    let Verdict::Divergent(d) = result else { panic!("{result:?}") };
    let at = IMAGE_BASE + offset as u64;
    assert_eq!(d.first, "return[0]");
    assert_eq!(d.replay.inputs[0].low_u64(), at);
    assert!(!d.replay.memory.contains_key(&at));
    assert_eq!(returned(&d.replay.left.exit), 0x51);
    assert_eq!(returned(&d.replay.right.exit), 0xd1);
    Ok(())
}

#[test]
fn explicit_overlays_split_large_images_and_override_partial_reads() -> Result<(), String> {
    let bytes = vec![0x33; IMAGE_LEN];
    let spans = [(IMAGE_BASE, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let base = IMAGE_BASE + 0x42345;
    let sides = [0x11, 0x22].map(|b| Side { image: (&image).into(), table: Some(Table { base, bytes: vec![b] }) });
    let c = Contract { sides, ..Contract::default() };
    let word = READ_BYTE.replace("bv8", "bv16");
    let result = run(&word, &word, &c)?;
    let Verdict::Divergent(d) = result else { panic!("{result:?}") };
    let at = d.replay.inputs[0].low_u64();
    let expected = if at == base { [0x3311, 0x3322] } else {
        assert_eq!(at, base - 1);
        [0x1133, 0x2233]
    };
    assert_eq!([returned(&d.replay.left.exit), returned(&d.replay.right.exit)], expected);

    // A replay at just one boundary cannot certify the other fragment. Keep
    // the load symbolic and check each side against the concrete word.
    for (at, left, right) in [(base - 1, 0x1133, 0x2233), (base, 0x3311, 0x3322)] {
        let read = word.replace("ret %x", &format!("%hit:bv1 = eq %p, {at}:bv64
            br_if %hit, observe, skip
          observe: ret %x
          skip: ret 0:bv16"));
        for (value, left_side) in [(left, true), (right, false)] {
            let literal = read.replace("ret %x", &format!("ret {value}:bv16"));
            let result = if left_side { run(&read, &literal, &c)? } else { run(&literal, &read, &c)? };
            assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
        }
    }
    Ok(())
}

#[test]
fn partial_writes_fault_atomically_on_large_images_and_overlay_extensions() -> Result<(), String> {
    let bytes = vec![0; IMAGE_LEN];
    let spans = [(IMAGE_BASE, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let end = IMAGE_BASE + IMAGE_LEN as u64;
    let side = || Side { image: (&image).into(), ..Side::default() };
    let store = |at| format!("fn @store() -> () {{ entry:
        write_mem[bv16, le, align=1] {at}:bv64, 0x1234:bv16
        ret
    }}");
    let both = Contract { sides: [side(), side()], observe: Observe::Ram, ..Contract::default() };
    let first = store(IMAGE_BASE - 1);
    // The low byte is mutable but the high byte faults. Neither low byte
    // may become observable in the terminal RAM snapshot.
    let result = run(&first, &first.replace("0x1234", "0x12ab"), &both)?;
    assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");

    let extension = Side { table: Some(Table { base: end - 1, bytes: vec![1, 2] }), ..side() };
    for (at, sides) in [(IMAGE_BASE - 1, [side(), Side::default()]), (end, [extension, side()])] {
        let c = Contract { sides, observe: Observe::Ram, ..Contract::default() };
        let write = store(at);
        let result = run(&write, &write, &c)?;
        let Verdict::Divergent(d) = result else { panic!("{result:?}") };
        assert_eq!(d.first, "exit.fault");
        let fault = d.faults[0].expect("immutable write");
        assert_eq!((fault.address, fault.write), (at, true));
        assert_eq!(d.replay.left.exit, RamExit::Fault);
        assert_eq!(d.replay.right.exit, RamExit::Return(vec![]));
        for (i, byte) in [0x34, 0x12].into_iter().enumerate() {
            let addr = at + i as u64;
            assert_eq!(d.replay.left.memory[&addr], d.replay.memory.get(&addr).copied().unwrap_or(d.replay.default_byte));
            assert_eq!(d.replay.right.memory[&addr], byte);
        }
    }
    Ok(())
}

#[test]
fn retained_byte_limit_counts_distinct_mappings_across_sides_and_cuts() -> Result<(), String> {
    let bytes = vec![0; MAX_ROM_BYTES / 2 + 1];
    let left = [(0, bytes.as_slice())];
    let right = [(1, bytes.as_slice())];
    let first = ir_passes::ReadOnlyImage::new(&left)?;
    let shifted = ir_passes::ReadOnlyImage::new(&right)?;
    let mut c = Contract { sides: std::array::from_fn(|_| Side { image: (&first).into(), ..Side::default() }), ..Contract::default() };
    // Only one copy fits. Both sides load it before and after the paired cut.
    let loop_ir = "fn @probe(%p:bv64) -> () { entry:
        %x:bv8 = read_mem[bv8, le, align=1] %p
        jump head
      head:
        %y:bv8 = read_mem[bv8, le, align=1] %p
        jump head
    }";
    let result = run(loop_ir, loop_ir, &c)?;
    assert!(matches!(result, Verdict::Equivalent(Proof::Lockstep { .. })), "{result:?}");
    c.sides[1].image = (&shifted).into();
    let result = run(READ_BYTE, READ_BYTE, &c)?;
    assert!(matches!(result, Verdict::Unknown { kind: "budget", ref reason } if reason.contains("retained ROM")), "{result:?}");
    Ok(())
}

#[test]
fn retained_byte_limit_accumulates_distinct_slices_across_a_cut() -> Result<(), String> {
    // Split a single mapping around 2^32. Entry can reach only the lower
    // half and the step only the upper half. Each fits, but not their sum.
    let bytes = vec![0; MAX_ROM_BYTES + 2];
    let spans = [((1u64 << 32) - (bytes.len() / 2) as u64, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract { sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }), ..Contract::default() };
    let lower = "%x:bv8 = read_mem[bv8, le, align=1] %p";
    let upper = "%y:bv8 = read_mem[bv8, le, align=1] %q";
    let probe = |entry: &str, step: &str| {
        let body = format!("fn @probe(%p:bv32) -> () {{ entry:
            {entry}
            jump head
          head:
            %wide:bv64 = zext[bv64] %p
            %q:bv64 = add %wide, 4294967296:bv64
            {step}
            jump head
        }}");
        run(&body, &body, &c)
    };
    for result in [probe(lower, "")?, probe("", upper)?] {
        assert!(matches!(result, Verdict::Equivalent(Proof::Lockstep { .. })), "{result:?}");
    }
    let result = probe(lower, upper)?;
    assert!(matches!(result, Verdict::Unknown { kind: "loop", ref reason }
        if reason.starts_with("lockstep: retained ROM byte budget exhausted")), "{result:?}");
    Ok(())
}

#[test]
fn repeated_wide_constant_reads_consume_segment_work_without_rom() -> Result<(), String> {
    use std::fmt::Write;
    let mut body = String::from("fn @wide() -> () { entry:\n");
    for i in 0..=SEGMENT_WORK / 512 {
        writeln!(body, "%x{i}:bv4096 = read_mem[bv4096, le, align=1] 0:bv64").expect("write to string");
    }
    body.push_str("ret\n}");
    let result = run(&body, &body, &Contract::default())?;
    assert!(matches!(result, Verdict::Unknown { kind: "budget", ref reason }
        if reason.contains("segment work")), "{result:?}");
    Ok(())
}

#[test]
fn private_stack_disjointness_bounds_the_combined_span_scan() -> Result<(), String> {
    let spans: Vec<_> = (0..=SEGMENT_WORK / 2).map(|i| (i as u64 * 2, &[1u8][..])).collect();
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract {
        sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }),
        private_stack: Some(PrivateStack { sp: RegId(4), frame: 8, alignment: 8 }),
        ..Contract::default()
    };
    let body = "fn @stack() -> bv64 { entry:
        %sp:bv64 = read_reg[4, bv64]
        ret %sp
    }";
    let result = run(body, body, &c)?;
    assert!(matches!(result, Verdict::Unknown { kind: "budget", ref reason }
        if reason.contains("stack disjointness")), "{result:?}");
    Ok(())
}

#[test]
fn impossible_aligned_path_does_not_materialize_rom() -> Result<(), String> {
    let bytes = vec![0; 300_000];
    let spans = [(0, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract { sides: [Side { image: (&image).into(), ..Default::default() }, Side::default()], ..Default::default() };
    let load = "fn @misaligned(%i:bv64) -> bv32 { entry:
        %odd:bv64 = or %i, 1:bv64
        %x:bv32 = read_mem[bv32, le, align=4] %odd
        ret %x
    }";
    let result = run(load, &load.replace("ret %x", "ret 7:bv32"), &c)?;
    assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
    Ok(())
}

#[test]
fn private_stack_nonzero_residue_enforces_congruence_and_rejects_invalid() -> Result<(), String> {
    let sp_mod = "fn @sp_mod() -> bv64 {
        entry:
            %sp:bv64 = read_reg[4, bv64]
            %rem:bv64 = urem %sp, 16:bv64
            ret %rem
    }";
    let eight = "fn @eight() -> bv64 { entry: ret 8:bv64 }";
    let c = Contract {
        private_stack: Some(PrivateStack { sp: RegId(4), frame: 64, alignment: 16 }),
        entry_stack_residue: 8,
        ..Contract::default()
    };
    let result = run(sp_mod, eight, &c)?;
    assert!(matches!(result, Verdict::Equivalent(_)), "{result:?}");
    let bad = Contract { entry_stack_residue: 16, ..c };
    let res = run(sp_mod, eight, &bad)?;
    assert!(matches!(res, Verdict::Unknown { kind: "contract", ref reason } if reason.contains("residue")),
        "unexpected verdict: {res:?}");
    Ok(())
}
