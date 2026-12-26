use ir_core::{ast::{RegId, Width}, text::parse};
use ir_sat::{
    compare::{Contract, MAX_ROM_BYTES, Observe, Proof, SEGMENT_WORK, Side, Table, Verdict, compare, compare_with_stats},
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
        let (result, stats) = compare_with_stats(&parse(direct)?, &parse(lookup)?, &c, RamLimits::default());
        assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (1, 1, u64::from(!changed)), "{stats:?}");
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
fn affine_words_preserve_byte_order_stride_and_nonzero_origin() -> Result<(), String> {
    for (count, stride) in [(1usize, 1), (2, 2), (4, 4), (8, 8), (2, 3)] {
        let bits = count * 8;
        let origin = 0xa581_4682_f044_b137u64 >> (64 - bits);
        let direct = parse(&format!("fn @direct(%i:bv8) -> bv64 {{ entry:
            %x:bv64 = zext[bv64] %i
            %out:bv64 = xor %x, {origin}:bv64
            ret %out
        }}"))?;
        for order in ["le", "be"] {
            let mut bytes = vec![0x5a; 255 * stride + count];
            for i in 0..256 {
                let mut word = (origin ^ i as u64).to_le_bytes();
                if order == "be" { word[..count].reverse(); }
                bytes[i * stride..i * stride + count].copy_from_slice(&word[..count]);
            }
            let c = Contract { sides: [Side::default(), Side {
                table: Some(Table { base: 27, bytes }), ..Side::default()
            }], ..Contract::default() };
            let result = if count == 8 { "ret %word" } else { "%out:bv64 = zext[bv64] %word\nret %out" };
            let lookup = parse(&format!("fn @lookup(%i:bv8) -> bv64 {{ entry:
                %x:bv64 = zext[bv64] %i
                %offset:bv64 = mul %x, {stride}:bv64
                %p:bv64 = add %offset, 27:bv64
                %word:bv{bits} = read_mem[bv{bits}, {order}, align=1] %p
                {result}
            }}"))?;
            let (verdict, stats) = compare_with_stats(&direct, &lookup, &c, RamLimits::default());
            assert!(matches!(verdict, Verdict::Equivalent(_)), "{count}/{stride}/{order} {verdict:?} {stats:?}");
            assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (1, 1, 1), "{count}/{stride}/{order}");
        }
    }
    Ok(())
}

#[test]
fn affine_cache_distinguishes_endian_and_reuses_only_verified_layouts() -> Result<(), String> {
    let bytes: Vec<_> = (0..256u16).flat_map(u16::to_le_bytes).collect();
    let spans = [(0, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract {
        sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }),
        ..Contract::default()
    };
    let lookup = |order| parse(&format!("fn @lookup(%i:bv8) -> bv16 {{ entry:
        %x:bv64 = zext[bv64] %i
        %offset:bv64 = shl %x, 1:bv64
        %word:bv16 = read_mem[bv16, {order}, align=2] %offset
        ret %word
    }}"));
    let le = lookup("le")?;
    let (verdict, stats) = compare_with_stats(&le, &le, &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
    assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (2, 1, 2));
    let (verdict, stats) = compare_with_stats(&le, &lookup("be")?, &c, RamLimits::default());
    let Verdict::Divergent(d) = verdict else { panic!("{verdict:?}") };
    let left = returned(&d.replay.left.exit);
    assert_eq!(u64::from((left as u16).swap_bytes()), returned(&d.replay.right.exit));
    assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (2, 2, 2));
    Ok(())
}

#[test]
fn affine_congruence_subtracts_the_base_byte_across_zero() -> Result<(), String> {
    // At 512 the extracted address byte is zero. Subtracting bias one
    // produces index 255; even the zero low column must propagate a borrow.
    let bytes = (0..256u16).flat_map(|i| (0x52a5 ^ (i & !1)).to_le_bytes()).collect();
    let c = Contract { sides: [Side::default(), Side {
        table: Some(Table { base: 2, bytes }), ..Side::default()
    }], ..Contract::default() };
    let lookup = parse("fn @lookup(%first:bv1) -> bv16 { entry:
        %p:bv64 = select %first, 2:bv64, 512:bv64
        %word:bv16 = read_mem[bv16, le, align=2] %p
        ret %word
    }")?;
    let direct = parse("fn @direct(%first:bv1) -> bv16 { entry:
        %word:bv16 = select %first, 0x52a5:bv16, 0x525b:bv16
        ret %word
    }")?;
    let (verdict, stats) = compare_with_stats(&direct, &lookup, &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?} {stats:?}");
    assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (1, 1, 1));
    Ok(())
}

#[test]
fn affine_requires_byte_index_and_proved_stride_not_just_envelope() -> Result<(), String> {
    let bytes: Vec<_> = (0..=256u16).flat_map(u16::to_le_bytes).collect();
    let c = Contract { sides: [Side::default(), Side {
        table: Some(Table { base: 0, bytes }), ..Side::default()
    }], ..Contract::default() };
    let direct = parse("fn @zero(%x:bv1, %y:bv1) -> bv16 { entry: ret 0:bv16 }")?;
    // The first envelope fits a 256-entry table, but offset one can straddle
    // entries. The second includes a 257th entry and must not alias index zero.
    for (address, expected) in [(1, 0x100), (512, 0x100)] {
        let lookup = parse(&format!("fn @bad(%x:bv1, %y:bv1) -> bv16 {{ entry:
            %other:bv64 = select %y, 510:bv64, 0:bv64
            %p:bv64 = select %x, {address}:bv64, %other
            %word:bv16 = read_mem[bv16, le, align=1] %p
            %out:bv16 = select %x, %word, 0:bv16
            ret %out
        }}"))?;
        let (verdict, stats) = compare_with_stats(&direct, &lookup, &c, RamLimits::default());
        let Verdict::Divergent(d) = verdict else { panic!("{address}: {verdict:?} {stats:?}") };
        assert_eq!(returned(&d.replay.right.exit), expected);
        assert_eq!((stats.whole_reads, stats.affine_checks, stats.affine_reads), (1, 0, 0));
    }
    Ok(())
}

#[test]
fn whole_rom_covers_one_effective_span_through_the_last_address() -> Result<(), String> {
    let bytes = [0x81u8, 0x47, 0x62, 0xf0, 0x57, 0x02, 0x53, 0x94];
    let spans = [(u64::MAX - 7, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let load = |n, order: &str, at| parse(&format!("fn @load() -> bv{n} {{ entry:
        %v:bv{n} = read_mem[bv{n}, {order}, align=1] {at}:bv64
        ret %v
    }}"));
    for count in 1..=8 {
        let bits = count * 8;
        let at = u64::MAX - (count as u64 - 1);
        for order in ["le", "be"] {
            let mut data = bytes[8 - count..].to_vec();
            if order == "le" { data.reverse(); }
            let word = data.into_iter().fold(0u64, |x, b| x << 8 | u64::from(b));
            let literal = parse(&format!("fn @direct() -> bv{bits} {{ entry: ret {word}:bv{bits} }}"))?;
            let c = Contract { sides: [Side::default(), Side {
                image: (&image).into(), ..Side::default()
            }], ..Contract::default() };
            let (v, stats) = compare_with_stats(&literal, &load(bits, order, at)?, &c, RamLimits::default());
            assert!(matches!(v, Verdict::Equivalent(_)), "{count}/{order}: {v:?}");
            assert_eq!((stats.whole_reads, stats.affine_reads), (1, 0));
        }
    }
    // A wrapping load remains a fault even under a canonical contract.
    let c = Contract { canonical_48: true, sides: [Side::default(), Side {
        image: (&image).into(), ..Side::default()
    }], ..Contract::default() };
    let literal = parse("fn @direct() -> bv16 { entry: ret 0:bv16 }")?;
    let (v, stats) = compare_with_stats(&literal, &load(16, "le", u64::MAX)?, &c, RamLimits::default());
    let Verdict::Divergent(d) = v else { panic!("{v:?}") };
    assert_eq!(d.replay.right.exit, RamExit::Fault);
    assert_eq!(stats.whole_reads, 0);
    // A mixed domain still has a nonfaulting arm. Do not saturate the end
    // and mistake it for proof that every full read is in the image.
    let mixed = parse("fn @mixed(%p:bv64) -> bv16 { entry:
        %at:bv64 = or %p, 0xfffffffffffffffe:bv64
        %v:bv16 = read_mem[bv16, le, align=1] %at
        ret %v
    }")?;
    let mut both = c;
    both.sides[0].table = Some(Table { base: u64::MAX - 1, bytes: vec![0, 0] });
    let (v, stats) = compare_with_stats(&mixed, &mixed, &both, RamLimits::default());
    let Verdict::Divergent(d) = v else { panic!("{v:?}") };
    assert_eq!(d.replay.inputs[0].low_u64() & 1, 0);
    assert_eq!(returned(&d.replay.right.exit), 0x9453);
    assert_eq!(stats.whole_reads, 0);
    Ok(())
}

#[test]
fn immutable_boundaries_do_not_hide_ram_or_join_adjacent_spans() -> Result<(), String> {
    let ranges = [(32, &[1u8][..]), (33, &[2u8][..])];
    let image = ir_passes::ReadOnlyImage::new(&ranges)?;
    let direct = parse("fn @direct() -> bv16 { entry: ret 0x0102:bv16 }")?;
    let lookup = parse("fn @load() -> bv16 { entry:
        %v:bv16 = read_mem[bv16, be, align=1] 32:bv64
        ret %v
    }")?;
    let mut c = Contract { sides: [Side::default(), Side {
        image: (&image).into(), ..Side::default()
    }], ..Contract::default() };
    let (v, stats) = compare_with_stats(&direct, &lookup, &c, RamLimits::default());
    assert!(matches!(v, Verdict::Equivalent(_)), "{v:?}");
    assert_eq!(stats.whole_reads, 0);
    c.sides[1] = Side { table: Some(Table { base: 32, bytes: vec![1] }), ..Side::default() };
    let (v, stats) = compare_with_stats(&direct, &lookup, &c, RamLimits::default());
    let Verdict::Divergent(d) = v else { panic!("{v:?}") };
    let actual = returned(&d.replay.right.exit);
    assert_eq!(actual >> 8, 1);
    assert_ne!(actual & 255, 2);
    assert_eq!(stats.whole_reads, 0);
    let mut bytes = vec![0; 9];
    bytes[0] = 1;
    c.sides[1].table = Some(Table { base: 32, bytes });
    let wide = parse("fn @wide() -> bv72 { entry:
        %w:bv72 = read_mem[bv72, le, align=1] 32:bv64
        ret %w
    }")?;
    let literal = parse("fn @direct() -> bv72 { entry: ret 1:bv72 }")?;
    let (v, stats) = compare_with_stats(&literal, &wide, &c, RamLimits::default());
    assert!(matches!(v, Verdict::Equivalent(_)), "{v:?}");
    assert_eq!(stats.whole_reads, 0);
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
fn constant_word_needs_no_slice_after_a_full_size_symbolic_read() -> Result<(), String> {
    let mut bytes = vec![0; MAX_ROM_BYTES];
    bytes[37] = 0xa5;
    let spans = [(0, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract {
        sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }),
        ..Contract::default()
    };
    let body = |constant| parse(&format!("fn @probe(%p:bv26) -> bv8 {{ entry:
        %x:bv8 = read_mem[bv8, le, align=1] %p
        %k:bv8 = {constant}
        %out:bv8 = xor %x, %k
        ret %out
    }}"));
    let left = body("read_mem[bv8, le, align=1] 37:bv64")?;
    let right = body("xor 0xa5:bv8, 0:bv8")?;
    let (verdict, stats) = compare_with_stats(&left, &right, &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
    assert_eq!(stats.whole_reads, 3);
    Ok(())
}

#[test]
fn constant_words_pay_the_byte_and_span_cost_once() -> Result<(), String> {
    use std::fmt::Write;
    let spans = [(32, &[1, 2, 3, 4, 5, 6, 7, 8][..])];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let c = Contract {
        sides: [Side { image: (&image).into(), ..Side::default() }, Side::default()],
        ..Contract::default()
    };
    let mut body = String::from("fn @many() -> bv64 { entry:\n");
    for i in 0..14_000 {
        writeln!(body, "%x{i}:bv64 = read_mem[bv64, be, align=8] 32:bv64").expect("write to string");
    }
    body.push_str("ret %x13999\n}");
    let direct = parse("fn @direct() -> bv64 { entry: ret 0x0102030405060708:bv64 }")?;
    let (verdict, stats) = compare_with_stats(&parse(&body)?, &direct, &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
    assert_eq!(stats.whole_reads, 14_000);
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

#[derive(Clone, Default)]
struct TestHost {
    bytes: std::collections::BTreeMap<u64, u8>,
    registers: std::collections::BTreeMap<RegId, ir_core::ast::Bits>,
}

impl ir_eval::MachineEnv for TestHost {
    fn event(&mut self, event: ir_eval::Event<'_>) -> Result<Option<ir_core::ast::Bits>, String> {
        Ok(match event {
            ir_eval::Event::ReadReg(id, _) => self.registers.get(&id).cloned(),
            ir_eval::Event::WriteReg(id, v) => { self.registers.insert(id, v.clone()); None }
            ir_eval::Event::ReadMem(at, a) if a.width == Width::B8 => {
                Some(ir_core::ast::Bits::from_u64(Width::B8, u64::from(self.bytes.get(&at).copied().unwrap_or(0))))
            }
            ir_eval::Event::WriteMem(at, a, v) if a.width == Width::B8 => {
                self.bytes.insert(at, v.low_u64() as u8);
                None
            }
            other @ (ir_eval::Event::ReadMem(..)
            | ir_eval::Event::WriteMem(..)
            | ir_eval::Event::ReadInput(..)
            | ir_eval::Event::Trap(_)
            | ir_eval::Event::Barrier(_)
            | ir_eval::Event::DeviceRead(..)
            | ir_eval::Event::DeviceWrite(..)) => return Err(format!("unexpected event {other:?}")),
        })
    }
}

const POINTER_SUM: &str = "fn @sum(%p:bv64, %n:bv64) -> bv64 {
    entry:
      %end:bv64 = add %p, %n
      %empty:bv1 = eq %n, 0:bv64
      br_if %empty, exit(0:bv64), loop(%p, 0:bv64)
    loop(%cur:bv64, %acc:bv64):
      %b:bv8 = read_mem[bv8, le, align=1] %cur
      %v:bv64 = zext[bv64] %b
      %sum:bv64 = add %acc, %v
      %next:bv64 = add %cur, 1:bv64
      %more:bv1 = ne %next, %end
      br_if %more, loop(%next, %sum), exit(%sum)
    exit(%result:bv64): ret %result
}";

const POINTER_PAIR: &str = "fn @pair(%p:bv64, %n:bv64) -> bv64 {
    entry:
      %prefix:bv64 = and %n, 0xfffffffffffffffe:bv64
      %end:bv64 = add %p, %prefix
      %small:bv1 = ule %n, 1:bv64
      br_if %small, check(0:bv64), loop(0:bv64, %p)
    loop(%acc:bv64, %cur:bv64):
      %b0:bv8 = read_mem[bv8, le, align=1] %cur
      %plus:bv64 = add %cur, 1:bv64
      %b1:bv8 = read_mem[bv8, le, align=1] %plus
      %v0:bv64 = zext[bv64] %b0
      %v1:bv64 = zext[bv64] %b1
      %both:bv64 = add %v0, %v1
      %sum:bv64 = add %acc, %both
      %next:bv64 = add %cur, 2:bv64
      %more:bv1 = ne %next, %end
      br_if %more, loop(%sum, %next), check(%sum)
    check(%partial:bv64):
      %done:bv1 = ule %n, %prefix
      br_if %done, exit, tail
    tail:
      %b:bv8 = read_mem[bv8, le, align=1] %end
      %v:bv64 = zext[bv64] %b
      %out:bv64 = add %partial, %v
      ret %out
    exit: ret %partial
}";

#[test]
fn pointer_end_induction_uses_distance_not_base_parity() -> Result<(), String> {
    use ir_core::ast::Bits;
    let scalar = parse(POINTER_SUM)?;
    let pair = parse(POINTER_PAIR)?;
    let limits = RamLimits { max_blocks: 8, ..RamLimits::default() };
    let v = compare(&scalar, &pair, &Contract::default(), limits);
    assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");

    // Byte accesses remain valid across the address-space boundary. Check
    // both base parities, the short exits, odd tails and more than one cut.
    for base in [0x1000, 0x1001, u64::MAX - 1, u64::MAX] {
        for n in [0, 1, 2, 3, 16, 17] {
            let mut host = TestHost::default();
            for i in 0..n {
                host.bytes.insert(base.wrapping_add(i), (i + 1) as u8);
            }
            let args = [base, n].map(|x| Bits::from_u64(Width::B64, x));
            let expected = Bits::from_u64(Width::B64, n * (n + 1) / 2);
            for f in [&scalar, &pair] {
                let exit = ir_eval::Executable::new(f)?.start(&args)?.run(&mut host, 1024)?;
                assert_eq!(exit, ir_eval::Exit::Return(vec![expected.clone()]), "{} p={base:#x} n={n}", f.name);
            }
        }
    }
    Ok(())
}

fn pointer_increment_scalar() -> Result<ir_core::ast::Function, String> {
    parse("fn @scalar(%p:bv64, %n:bv64, %k:bv64) -> bv64 {
        entry:
          %end:bv64 = add %p, %n
          %empty:bv1 = eq %n, 0:bv64
          br_if %empty, exit(0:bv64), head(%p, 0:bv64)
        head(%cur:bv64, %acc:bv64):
          %sum:bv64 = add %acc, %k
          %next:bv64 = add %cur, 1:bv64
          %more:bv1 = ne %next, %end
          br_if %more, head(%next, %sum), exit(%sum)
        exit(%result:bv64): ret %result
    }")
}

#[test]
fn pointer_distances_and_sampled_accumulators_are_inductive_together() -> Result<(), String> {
    let scalar = pointer_increment_scalar()?;
    let paired = |base: &str, selected| parse(&format!("fn @pair(%p:bv64, %n:bv64, %k:bv64) -> bv64 {{
        entry:
          %five:bv1 = eq %p, 5:bv64
          %q:bv64 = select %five, {selected}:bv64, %p
          %init:bv64 = sub %q, %p
          %prefix:bv64 = and %n, 0xfffffffffffffffe:bv64
          %end:bv64 = add {base}, %prefix
          %small:bv1 = ule %n, 1:bv64
          br_if %small, check(0:bv64), head(%init, {base})
        head(%acc:bv64, %cur:bv64):
          %both:bv64 = add %k, %k
          %sum:bv64 = add %acc, %both
          %next:bv64 = add %cur, 2:bv64
          %more:bv1 = ne %next, %end
          br_if %more, head(%sum, %next), check(%sum)
        check(%partial:bv64):
          %done:bv1 = ule %n, %prefix
          br_if %done, exit, tail
        tail:
          %out:bv64 = add %partial, %k
          ret %out
        exit: ret %partial
    }}"));
    let c = Contract::default();
    let limits = RamLimits { max_blocks: 8, ..RamLimits::default() };
    // q = p and q - p = 0 semantically. The accumulator equality is
    // necessary whether or not the two cursor terms are identical.
    for base in ["%q", "%p"] {
        let pair = paired(base, 5)?;
        for (left, right, expected) in [(&scalar, &pair, [2, 1]), (&pair, &scalar, [1, 2])] {
            let v = compare(left, right, &c, limits);
            assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides, .. }) if strides == expected),
                "base={base} strides={expected:?}: {v:?}");
        }
    }
    // A match on sampled inputs alone must not justify coupling.
    let v = compare(&scalar, &paired("%q", 6)?, &c, limits);
    let Verdict::Divergent(d) = v else { panic!("expected wrong accumulator witness: {v:?}") };
    assert_eq!(d.first, "return[0]");
    assert_eq!(d.replay.inputs[0].low_u64(), 5);
    assert!(d.replay.inputs[1].low_u64() >= 2);
    Ok(())
}

#[test]
fn sampled_coupling_excludes_a_spurious_backedge_bailout() -> Result<(), String> {
    let scalar = pointer_increment_scalar()?;
    // The accumulator and its duplicate start equal only semantically. Once
    // mutable constants drop, independent cut values would reach the trap
    // during step construction, before an exit miter could request sampling.
    let pair = parse("fn @pair(%p:bv64, %n:bv64, %k:bv64) -> bv64 {
        entry:
          %five:bv1 = eq %p, 5:bv64
          %q:bv64 = select %five, 5:bv64, %p
          %init:bv64 = sub %q, %p
          %prefix:bv64 = and %n, 0xfffffffffffffffe:bv64
          %end:bv64 = add %p, %prefix
          %small:bv1 = ule %n, 1:bv64
          br_if %small, check(0:bv64), head(%init, 0:bv64, %p)
        head(%acc:bv64, %dup:bv64, %cur:bv64):
          %both:bv64 = add %k, %k
          %sum:bv64 = add %acc, %both
          %copy:bv64 = add %dup, %both
          %next:bv64 = add %cur, 2:bv64
          %more:bv1 = ne %next, %end
          br_if %more, flush, check(%sum)
        flush:
          %different:bv1 = ne %sum, %copy
          br_if %different, bailout, head(%sum, %copy, %next)
        bailout: trap_exit[unimplemented]
        check(%partial:bv64):
          %done:bv1 = ule %n, %prefix
          br_if %done, exit, tail
        tail:
          %out:bv64 = add %partial, %k
          ret %out
        exit: ret %partial
    }")?;
    let limits = RamLimits { max_blocks: 8, ..RamLimits::default() };
    for (left, right, expected) in [(&scalar, &pair, [2, 1]), (&pair, &scalar, [1, 2])] {
        let v = compare(left, right, &Contract::default(), limits);
        assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides, .. }) if strides == expected),
            "strides={expected:?}: {v:?}");
    }
    Ok(())
}

#[test]
fn short_pointer_witness_survives_a_later_snapshot_cap() -> Result<(), String> {
    use std::fmt::Write;
    let scalar = pointer_increment_scalar()?;
    // The full path and the abstract step both visit `loud`, but a
    // single completed pair already returns the wrong sum at n=2.
    let mut paired = String::from("fn @pair(%p:bv64, %n:bv64, %k:bv64) -> bv64 {
        entry:
          %prefix:bv64 = and %n, 0xfffffffffffffffe:bv64
          %end:bv64 = add %p, %prefix
          %small:bv1 = ule %n, 1:bv64
          br_if %small, check(0:bv64), head(0:bv64, %p, 0:bv3)
        head(%acc:bv64, %cur:bv64, %age:bv3):
          %both:bv64 = add %k, %k
          %sum:bv64 = add %acc, %both
          %next:bv64 = add %cur, 2:bv64
          %more:bv1 = ne %next, %end
          br_if %more, guard, wrong
        guard:
          %second:bv1 = eq %age, 1:bv3
          br_if %second, loud, flush
        loud:\n");
    for i in 0..257 {
        writeln!(paired, "  %input{i}:bv8 = read_input[{}, bv8]", i + 1).expect("write IR");
    }
    paired.push_str("  jump flush
        flush:
          %older:bv3 = add %age, 1:bv3
          jump head(%sum, %next, %older)
        wrong:
          %bug:bv64 = add %sum, 1:bv64
          jump check(%bug)
        check(%partial:bv64):
          %done:bv1 = ule %n, %prefix
          br_if %done, exit, tail
        tail:
          %out:bv64 = add %partial, %k
          ret %out
        exit: ret %partial
    }");
    let pair = parse(&paired)?;
    let limits = RamLimits { max_blocks: 8, ..RamLimits::default() };
    for (left, right) in [(&scalar, &pair), (&pair, &scalar)] {
        let v = compare(left, right, &Contract::default(), limits);
        let Verdict::Divergent(d) = v else { panic!("expected replayed short mismatch: {v:?}") };
        assert_eq!(d.first, "return[0]");
        assert_eq!(d.replay.inputs[1].low_u64(), 2);
    }
    Ok(())
}

#[test]
fn pointer_end_sparse_image_does_not_exclude_ram_gaps() -> Result<(), String> {
    let ranges = [(0, &[1_u8][..]), (u64::MAX, &[2_u8][..])];
    let image = ir_passes::ReadOnlyImage::new(&ranges)?;
    // Unrestricted execution can touch the first mapped byte. A canonical
    // witness can instead use the gap, despite the hull covering all u64s.
    for (canonical_48, address) in [(false, 0), (true, 4096)] {
        let c = Contract {
            canonical_48,
            sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }),
            ..Contract::default()
        };
        let with_read = |body: &str| body.replace("entry:", &format!("entry:
      %probe:bv8 = read_mem[bv8, le, align=1] {address}:bv64"));
        let v = run(&with_read(POINTER_SUM), &with_read(POINTER_PAIR), &c)?;
        assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })),
            "canonical={canonical_48}: {v:?}");
    }
    Ok(())
}

#[test]
fn sampled_one_bit_register_cannot_starve_pointer_distances() -> Result<(), String> {
    // At x=y=0 the unobserved register agrees in the entry sample.
    // Proving that false equality would blast a 512-bit comparison;
    // neither the sum nor the pointer proof depends on it.
    let scalar = parse("fn @scalar(%p:bv3, %n:bv3, %k:bv3, %x:bv512, %y:bv512) -> bv3 {
        entry:
          write_reg[7, bv1] 0:bv1
          %end:bv3 = add %p, %n
          %empty:bv1 = eq %n, 0:bv3
          br_if %empty, exit(0:bv3), head(%p, 0:bv3)
        head(%cur:bv3, %acc:bv3):
          %sum:bv3 = add %acc, %k
          %next:bv3 = add %cur, 1:bv3
          %more:bv1 = ne %next, %end
          br_if %more, head(%next, %sum), exit(%sum)
        exit(%result:bv3): ret %result
    }")?;
    let pair = parse("fn @pair(%p:bv3, %n:bv3, %k:bv3, %x:bv512, %y:bv512) -> bv3 {
        entry:
          %lt:bv1 = ult %x, %y
          write_reg[7, bv1] %lt
          %prefix:bv3 = and %n, 6:bv3
          %end:bv3 = add %p, %prefix
          %small:bv1 = ule %n, 1:bv3
          br_if %small, check(0:bv3), head(0:bv3, %p)
        head(%acc:bv3, %cur:bv3):
          %both:bv3 = add %k, %k
          %sum:bv3 = add %acc, %both
          %next:bv3 = add %cur, 2:bv3
          %more:bv1 = ne %next, %end
          br_if %more, head(%sum, %next), check(%sum)
        check(%partial:bv3):
          %done:bv1 = ule %n, %prefix
          br_if %done, exit, tail
        tail:
          %out:bv3 = add %partial, %k
          ret %out
        exit: ret %partial
    }")?;
    let limits = RamLimits { max_blocks: 4, max_gates: 128, ..RamLimits::default() };
    for (left, right, expected) in [(&scalar, &pair, [2, 1]), (&pair, &scalar, [1, 2])] {
        let v = compare(left, right, &Contract::default(), limits);
        assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides, .. }) if strides == expected),
            "strides={expected:?}: {v:?}");
    }
    Ok(())
}

#[test]
fn speculative_pointer_limit_preserves_lockstep_budget() -> Result<(), String> {
    // The cursors advance at different rates but never reach !next. Both
    // accumulators apply the same f once per iteration. A 2:1 hint compares
    // f(f(a)) with f(a) after dropping a=0, whereas 1:1 shares f(a) directly.
    let body = |step| parse(&format!("fn @spin(%k:bv512) -> bv512 {{
        entry: jump head(0:bv3, 0:bv512)
        head(%cur:bv3, %a:bv512):
          %small:bv1 = ule %a, 1:bv512
          %product:bv512 = mul %a, %k
          %updated:bv512 = select %small, 1:bv512, %product
          %next:bv3 = add %cur, {step}:bv3
          %end:bv3 = not %next
          %more:bv1 = ne %next, %end
          br_if %more, head(%next, %updated), exit
        exit: ret %updated
    }}"));
    let limits = RamLimits { max_blocks: 8, max_gates: 128, ..RamLimits::default() };
    let v = compare(&body(1)?, &body(2)?, &Contract::default(), limits);
    assert!(matches!(v, Verdict::Equivalent(Proof::Lockstep { .. })), "{v:?}");
    Ok(())
}

#[test]
fn pointer_entry_tail_probe_respects_canonical_domain() -> Result<(), String> {
    // A noncanonical read rules out the sole early exit on the other
    // side. The excluded 512-bit ordering cannot fit in the gate budget.
    let body = |step, entry| parse(&format!("fn @spin(%flag:bv1, %x:bv512, %y:bv512) -> () {{
        entry:
          {entry}
        head(%cur:bv3):
          %next:bv3 = add %cur, {step}:bv3
          %end:bv3 = not %next
          %more:bv1 = ne %next, %end
          br_if %more, head(%next), exit
        exit: ret
    }}"));
    let scalar = body(1, "%address:bv64 = select %flag, 0x800000000000:bv64, 0:bv64
          %probe:bv8 = read_mem[bv8, le, align=1] %address
          jump head(0:bv3)")?;
    let pair = body(2, "%lt:bv1 = ult %x, %y
          %early:bv1 = and %flag, %lt
          br_if %early, exit, head(0:bv3)")?;
    let limits = RamLimits { max_blocks: 8, max_gates: 128, ..RamLimits::default() };
    let c = Contract { canonical_48: true, ..Contract::default() };
    let v = compare(&scalar, &pair, &c, limits);
    assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");

    // Without the contract the wide guard is live. Neither schedule can
    // dispose of it within the global limit, and unrolling is incomplete.
    let v = compare(&scalar, &pair, &Contract::default(), limits);
    assert!(matches!(v, Verdict::Unknown { ref reason, .. } if reason.contains("gate limit")), "{v:?}");
    Ok(())
}

#[test]
fn pointer_end_shared_image_requires_a_real_canonical_execution() -> Result<(), String> {
    // Abstract RAM alone could supply a canonical address. The actual
    // immutable word makes the very next read noncanonical on every path.
    let bytes = (1_u64 << 47).to_le_bytes();
    let ranges = [(0x4000, &bytes[..])];
    let image = ir_passes::ReadOnlyImage::new(&ranges)?;
    let c = Contract {
        canonical_48: true,
        sides: std::array::from_fn(|_| Side { image: (&image).into(), ..Side::default() }),
        ..Contract::default()
    };
    let with_load = |body: &str| body.replace("entry:", "entry:
      %address:bv64 = read_mem[bv64, le, align=1] 16384:bv64
      %probe:bv8 = read_mem[bv8, le, align=1] %address");
    let v = run(&with_load(POINTER_SUM), &with_load(POINTER_PAIR), &c)?;
    assert!(matches!(v, Verdict::Unknown { ref reason, .. } if reason.contains("canonical")), "{v:?}");
    Ok(())
}

#[test]
fn pointer_end_unsigned_order_is_not_modular_equality() -> Result<(), String> {
    // JAE is valid on the even prefix versus n, not as a substitute for
    // exiting on pointer equality: p+n can wrap before the first backedge.
    let ordered = POINTER_PAIR.replace("ne %next, %end", "ult %next, %end");
    let v = run(POINTER_SUM, &ordered, &Contract::default())?;
    let Verdict::Divergent(d) = v else { panic!("expected pointer-order witness: {v:?}") };
    assert_eq!(d.first, "return[0]");
    let p = d.replay.inputs[0].low_u64();
    let n = d.replay.inputs[1].low_u64();
    assert!(p.checked_add(n).is_none(), "p={p:#x} n={n}");
    Ok(())
}

#[test]
fn pointer_end_wide_load_faults_where_two_bytes_wrap() -> Result<(), String> {
    let wide = POINTER_PAIR.replace(
        "%b0:bv8 = read_mem[bv8, le, align=1] %cur
      %plus:bv64 = add %cur, 1:bv64
      %b1:bv8 = read_mem[bv8, le, align=1] %plus",
        "%word:bv16 = read_mem[bv16, le, align=1] %cur
      %b0:bv8 = trunc[bv8] %word
      %high:bv16 = lshr %word, 8:bv16
      %b1:bv8 = trunc[bv8] %high",
    );
    let c = Contract { canonical_48: true, ..Contract::default() };
    let v = run(POINTER_SUM, &wide, &c)?;
    let Verdict::Divergent(d) = v else { panic!("expected wrapped-load witness: {v:?}") };
    assert_eq!(d.first, "exit.fault");
    assert_eq!(d.faults[0], None);
    let fault = d.faults[1].expect("wide read must fault");
    assert_eq!(fault.address, u64::MAX);
    assert_eq!(fault.access.width, Width::B16);
    assert!(!fault.write);
    Ok(())
}

fn xor_1b_ir(bits: u32) -> String {
    format!("fn @xor1(%ptr:bv{bits}, %len:bv{bits}) -> () {{
        entry:
          jump header(%ptr, %len)
        header(%p:bv{bits}, %rem:bv{bits}):
          %done:bv1 = eq %rem, 0:bv{bits}
          br_if %done, exit, body
        body:
          %b:bv8 = read_mem[bv8, le, align=1] %p
          %v:bv8 = xor %b, 0x5a:bv8
          write_mem[bv8, le, align=1] %p, %v
          %p1:bv{bits} = add %p, 1:bv{bits}
          %r1:bv{bits} = sub %rem, 1:bv{bits}
          jump header(%p1, %r1)
        exit:
          ret
    }}")
}

fn xor_2b_ir(bits: u32, tail_cond: &str, rem_step: u32, ptr_step: u32, reverse_writes: bool) -> String {
    let writes = if reverse_writes {
        "write_mem[bv8, le, align=1] %p1, %v1\n          write_mem[bv8, le, align=1] %p, %v0"
    } else {
        "write_mem[bv8, le, align=1] %p, %v0\n          write_mem[bv8, le, align=1] %p1, %v1"
    };
    format!("fn @xor2(%ptr:bv{bits}, %len:bv{bits}) -> () {{
        entry:
          jump header(%ptr, %len)
        header(%p:bv{bits}, %rem:bv{bits}):
          %two:bv1 = {tail_cond} 2:bv{bits}, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_mem[bv8, le, align=1] %p
          %p1:bv{bits} = add %p, 1:bv{bits}
          %b1:bv8 = read_mem[bv8, le, align=1] %p1
          %v0:bv8 = xor %b0, 0x5a:bv8
          %v1:bv8 = xor %b1, 0x5a:bv8
          {writes}
          %p2:bv{bits} = add %p, {ptr_step}:bv{bits}
          %r2:bv{bits} = sub %rem, {rem_step}:bv{bits}
          jump header(%p2, %r2)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv{bits}
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_mem[bv8, le, align=1] %p
          %vt:bv8 = xor %bt, 0x5a:bv8
          write_mem[bv8, le, align=1] %p, %vt
          ret
        exit:
          ret
    }}")
}

#[test]
fn phased_ram_transforms_both_directions_and_concrete_oracle() -> Result<(), String> {
    let c = Contract { observe: Observe::Ram, ..Contract::default() };
    let limits = RamLimits { max_blocks: 16, ..RamLimits::default() };
    for bits in [32u32, 64u32] {
        let one = parse(&xor_1b_ir(bits))?;
        let two = parse(&xor_2b_ir(bits, "ule", 2, 2, false))?;
        let fwd = compare(&one, &two, &c, limits);
        assert!(matches!(fwd, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "bv{bits}: {fwd:?}");
        let rev = compare(&two, &one, &c, limits);
        assert!(matches!(rev, Verdict::Equivalent(Proof::PhasedLockstep { strides: [1, 2], .. })), "bv{bits}: {rev:?}");

        // Concrete oracle cross-check at 0, 1, 2, 3 and odd length 17 (beyond max_blocks=16).
        let w = Width::new(bits as u16).expect("width");
        for len in [0u64, 1, 2, 3, 17] {
            let base = 0x2000u64;
            let mut host_l = TestHost::default();
            for i in 0..len {
                host_l.bytes.insert(base + i, (i as u8).wrapping_mul(17).wrapping_add(3));
            }
            let mut host_r = host_l.clone();
            let args = [ir_core::ast::Bits::from_u64(w, base), ir_core::ast::Bits::from_u64(w, len)];
            let el = ir_eval::Executable::new(&one)?.start(&args)?.run(&mut host_l, 1024)?;
            let er = ir_eval::Executable::new(&two)?.start(&args)?.run(&mut host_r, 1024)?;
            assert_eq!(el, ir_eval::Exit::Return(vec![]));
            assert_eq!(er, ir_eval::Exit::Return(vec![]));
            assert_eq!(host_l.bytes, host_r.bytes, "bv{bits} len={len}");
            for i in 0..len {
                let want = (i as u8).wrapping_mul(17).wrapping_add(3) ^ 0x5a;
                assert_eq!(host_l.bytes[&(base + i)], want);
            }
        }
    }

    // Bottom-tested 2-byte loop (entry exits early on len < 2) exercises ExitAlign.
    let one64 = parse(&xor_1b_ir(64))?;
    let bottom2 = parse("fn @xor2_bottom(%ptr:bv64, %len:bv64) -> () {
        entry:
          %two:bv1 = ule 2:bv64, %len
          br_if %two, header(%ptr, %len), check_odd
        header(%p:bv64, %rem:bv64):
          %b0:bv8 = read_mem[bv8, le, align=1] %p
          %p1:bv64 = add %p, 1:bv64
          %b1:bv8 = read_mem[bv8, le, align=1] %p1
          %v0:bv8 = xor %b0, 0x5a:bv8
          %v1:bv8 = xor %b1, 0x5a:bv8
          write_mem[bv8, le, align=1] %p, %v0
          write_mem[bv8, le, align=1] %p1, %v1
          %p2:bv64 = add %p, 2:bv64
          %r2:bv64 = sub %rem, 2:bv64
          %more:bv1 = ule 2:bv64, %r2
          br_if %more, header(%p2, %r2), check_tail
        check_tail:
          %odd:bv1 = eq %r2, 1:bv64
          br_if %odd, tail(%p2), exit
        check_odd:
          %entry_odd:bv1 = eq %len, 1:bv64
          br_if %entry_odd, tail(%ptr), exit
        tail(%tp:bv64):
          %bt:bv8 = read_mem[bv8, le, align=1] %tp
          %vt:bv8 = xor %bt, 0x5a:bv8
          write_mem[bv8, le, align=1] %tp, %vt
          ret
        exit:
          ret
    }")?;
    let v_bottom = compare(&one64, &bottom2, &c, limits);
    assert!(matches!(v_bottom, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v_bottom:?}");

    // Prologue-peeled 2-byte RAM transform exercises ParityPeel with RAM writes in entry.
    let peeled2 = parse("fn @xor2_peeled(%ptr:bv64, %len:bv64) -> () {
        entry:
          %bit:bv64 = and %len, 1:bv64
          %odd:bv1 = ne %bit, 0:bv64
          br_if %odd, peel, header(%ptr, %len)
        peel:
          %bp:bv8 = read_mem[bv8, le, align=1] %ptr
          %vp:bv8 = xor %bp, 0x5a:bv8
          write_mem[bv8, le, align=1] %ptr, %vp
          %pp:bv64 = add %ptr, 1:bv64
          %rp:bv64 = sub %len, 1:bv64
          jump header(%pp, %rp)
        header(%p:bv64, %rem:bv64):
          %done:bv1 = eq %rem, 0:bv64
          br_if %done, exit, body
        body:
          %b0:bv8 = read_mem[bv8, le, align=1] %p
          %p1:bv64 = add %p, 1:bv64
          %b1:bv8 = read_mem[bv8, le, align=1] %p1
          %v0:bv8 = xor %b0, 0x5a:bv8
          %v1:bv8 = xor %b1, 0x5a:bv8
          write_mem[bv8, le, align=1] %p, %v0
          write_mem[bv8, le, align=1] %p1, %v1
          %p2:bv64 = add %p, 2:bv64
          %r2:bv64 = sub %rem, 2:bv64
          jump header(%p2, %r2)
        exit:
          ret
    }")?;
    let v_peeled = compare(&one64, &peeled2, &c, limits);
    assert!(matches!(v_peeled, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v_peeled:?}");
    Ok(())
}

#[test]
fn phased_host_event_order_matches_and_swapped_order_diverges() -> Result<(), String> {
    let one = parse("fn @ev1(%n:bv32) -> bv32 {
        entry: jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %b:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b
          %bw:bv32 = zext[bv32] %b
          %acc1:bv32 = add %acc, %bw
          %r1:bv32 = sub %rem, 1:bv32
          jump header(%r1, %acc1)
        exit: ret %acc
    }")?;
    let two_good = parse("fn @ev2(%n:bv32) -> bv32 {
        entry: jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b0
          %b1:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b1
          %w0:bv32 = zext[bv32] %b0
          %w1:bv32 = zext[bv32] %b1
          %t:bv32 = add %acc, %w0
          %acc2:bv32 = add %t, %w1
          %r2:bv32 = sub %rem, 2:bv32
          jump header(%r2, %acc2)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_input[1, bv8]
          device_write[2, bv8] %bt
          %wt:bv32 = zext[bv32] %bt
          %acct:bv32 = add %acc, %wt
          ret %acct
        exit: ret %acc
    }")?;
    let two_swapped = parse("fn @ev2_swap(%n:bv32) -> bv32 {
        entry: jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_input[1, bv8]
          %b1:bv8 = read_input[1, bv8]
          device_write[2, bv8] %b0
          device_write[2, bv8] %b1
          %w0:bv32 = zext[bv32] %b0
          %w1:bv32 = zext[bv32] %b1
          %t:bv32 = add %acc, %w0
          %acc2:bv32 = add %t, %w1
          %r2:bv32 = sub %rem, 2:bv32
          jump header(%r2, %acc2)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_input[1, bv8]
          device_write[2, bv8] %bt
          %wt:bv32 = zext[bv32] %bt
          %acct:bv32 = add %acc, %wt
          ret %acct
        exit: ret %acc
    }")?;
    let c = Contract { observe: Observe::Events, ..Contract::default() };
    let limits = RamLimits { max_blocks: 16, ..RamLimits::default() };
    let fwd = compare(&one, &two_good, &c, limits);
    assert!(matches!(fwd, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{fwd:?}");
    let rev = compare(&two_good, &one, &c, limits);
    assert!(matches!(rev, Verdict::Equivalent(Proof::PhasedLockstep { strides: [1, 2], .. })), "{rev:?}");
    let swap = compare(&one, &two_swapped, &c, limits);
    let Verdict::Divergent(d) = swap else { panic!("expected Divergent, got {swap:?}") };
    assert_eq!(d.first, "event[1]");
    Ok(())
}

#[test]
fn phased_negative_controls_and_hidden_frame_aliasing() -> Result<(), String> {
    let limits = RamLimits { max_blocks: 24, ..RamLimits::default() };
    let c_ram = Contract { observe: Observe::Ram, ..Contract::default() };
    let one64 = parse(&xor_1b_ir(64))?;

    // Off-by-one bound (`ult 2, %rem`, i.e. `rem > 2`) skips the 2-byte fast path at len == 2.
    let off_by_one = parse(&xor_2b_ir(64, "ult", 2, 2, false))?;
    assert!(matches!(compare(&one64, &off_by_one, &c_ram, limits), Verdict::Divergent(_)), "off-by-one must diverge");

    // Skipped iteration (rem decremented by 3 instead of 2).
    let skipped_iter = parse(&xor_2b_ir(64, "ule", 3, 2, false))?;
    assert!(matches!(compare(&one64, &skipped_iter, &c_ram, limits), Verdict::Divergent(_)), "skipped iter must diverge");

    // Altered stride (ptr incremented by 3 instead of 2).
    let altered_stride = parse(&xor_2b_ir(64, "ule", 2, 3, false))?;
    assert!(matches!(compare(&one64, &altered_stride, &c_ram, limits), Verdict::Divergent(_)), "altered stride must diverge");

    // Overlapping stores: 1-at-a-time writes dst[0] before reading src[1]; 2-at-a-time reads both first.
    let copy1 = parse("fn @copy1(%src:bv64, %dst:bv64, %len:bv64) -> () {
        entry: jump header(%src, %dst, %len)
        header(%s:bv64, %d:bv64, %rem:bv64):
          %done:bv1 = eq %rem, 0:bv64
          br_if %done, exit, body
        body:
          %b:bv8 = read_mem[bv8, le, align=1] %s
          write_mem[bv8, le, align=1] %d, %b
          %s1:bv64 = add %s, 1:bv64
          %d1:bv64 = add %d, 1:bv64
          %r1:bv64 = sub %rem, 1:bv64
          jump header(%s1, %d1, %r1)
        exit: ret
    }")?;
    let copy2 = parse("fn @copy2(%src:bv64, %dst:bv64, %len:bv64) -> () {
        entry: jump header(%src, %dst, %len)
        header(%s:bv64, %d:bv64, %rem:bv64):
          %two:bv1 = ule 2:bv64, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_mem[bv8, le, align=1] %s
          %s1:bv64 = add %s, 1:bv64
          %b1:bv8 = read_mem[bv8, le, align=1] %s1
          write_mem[bv8, le, align=1] %d, %b0
          %d1:bv64 = add %d, 1:bv64
          write_mem[bv8, le, align=1] %d1, %b1
          %s2:bv64 = add %s, 2:bv64
          %d2:bv64 = add %d, 2:bv64
          %r2:bv64 = sub %rem, 2:bv64
          jump header(%s2, %d2, %r2)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv64
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_mem[bv8, le, align=1] %s
          write_mem[bv8, le, align=1] %d, %bt
          ret
        exit: ret
    }")?;
    let Verdict::Divergent(d_ov) = compare(&copy1, &copy2, &c_ram, limits) else { panic!("overlapping copy must diverge") };
    assert!(d_ov.first.starts_with("exit.ram"), "{d_ov:?}");

    // Differing first fault: immutable table at 0x1000..=0x1001, reverse write order hits 0x1001 first
    // (under Observe::Return so equal-address partial-write divergence at 0x1001 doesn't mask it).
    let c_fault_ret = Contract {
        observe: Observe::Return,
        sides: [
            Side { table: Some(Table { base: 0x1000, bytes: vec![0, 0] }), ..Side::default() },
            Side { table: Some(Table { base: 0x1000, bytes: vec![0, 0] }), ..Side::default() },
        ],
        ..Contract::default()
    };
    let rev_writes = parse(&xor_2b_ir(64, "ule", 2, 2, true))?;
    let Verdict::Divergent(d_fault) = compare(&one64, &rev_writes, &c_fault_ret, limits) else {
        panic!("differing first fault must diverge");
    };
    assert_eq!(d_fault.first, "exit.fault", "{d_fault:?}");
    assert_ne!(d_fault.faults[0].expect("left fault").address, d_fault.faults[1].expect("right fault").address);

    // Same program under Observe::Ram constrained to ptr=0xfff, len=2 catches
    // the committed write at 0xfff before both sides fault at 0x1000.
    let one_fff = parse("fn @xor1_fff(%ptr:bv64, %len:bv64) -> () {
        entry:
          %p0:bv1 = eq %ptr, 0xfff:bv64
          %l0:bv1 = eq %len, 2:bv64
          %go:bv1 = and %p0, %l0
          br_if %go, header(%ptr, %len), exit
        header(%p:bv64, %rem:bv64):
          %done:bv1 = eq %rem, 0:bv64
          br_if %done, exit, body
        body:
          %b:bv8 = read_mem[bv8, le, align=1] %p
          %v:bv8 = xor %b, 0x5a:bv8
          write_mem[bv8, le, align=1] %p, %v
          %p1:bv64 = add %p, 1:bv64
          %r1:bv64 = sub %rem, 1:bv64
          jump header(%p1, %r1)
        exit:
          ret
    }")?;
    let rev_fff = parse("fn @xor2_rev_fff(%ptr:bv64, %len:bv64) -> () {
        entry:
          %p0:bv1 = eq %ptr, 0xfff:bv64
          %l0:bv1 = eq %len, 2:bv64
          %go:bv1 = and %p0, %l0
          br_if %go, header(%ptr, %len), exit
        header(%p:bv64, %rem:bv64):
          %two:bv1 = ule 2:bv64, %rem
          br_if %two, body, exit
        body:
          %b0:bv8 = read_mem[bv8, le, align=1] %p
          %p1:bv64 = add %p, 1:bv64
          %b1:bv8 = read_mem[bv8, le, align=1] %p1
          %v0:bv8 = xor %b0, 0x5a:bv8
          %v1:bv8 = xor %b1, 0x5a:bv8
          write_mem[bv8, le, align=1] %p1, %v1
          write_mem[bv8, le, align=1] %p, %v0
          %p2:bv64 = add %p, 2:bv64
          %r2:bv64 = sub %rem, 2:bv64
          jump header(%p2, %r2)
        exit:
          ret
    }")?;
    let c_fault_ram = Contract {
        observe: Observe::Ram,
        sides: [
            Side { table: Some(Table { base: 0x1000, bytes: vec![0, 0] }), ..Side::default() },
            Side { table: Some(Table { base: 0x1000, bytes: vec![0, 0] }), ..Side::default() },
        ],
        ..Contract::default()
    };
    let Verdict::Divergent(d_partial) = compare(&one_fff, &rev_fff, &c_fault_ram, limits) else {
        panic!("partial write before fault must diverge");
    };
    assert!(d_partial.faults[0].is_some_and(|f| f.address == 0x1000 && f.write), "{d_partial:?}");
    assert_eq!(d_partial.faults[0], d_partial.faults[1], "{d_partial:?}");
    assert_eq!(d_partial.first, "exit.ram[0xfff]", "{d_partial:?}");

    // Hidden-frame aliasing: callee loop header is block 1 (same index as root loop header).
    // Its backedges must NOT decrement cuts_remaining.
    {
        use ir_core::{ast::ContextId, provenance::Address};
        use ir_sat::receipt::{MachineKind, Program, RamPlan};
        let bind = |step_val: u32| -> Result<RamPlan, String> {
            let prog = |pc, text: &str| {
                Program::supplied(Address { context: ContextId(1), pc }, MachineKind::GbaAapcs, &arch_common::abi::AAPCS, parse(text)?)
                    .map_err(|e| e.to_string())
            };
            let root = prog(0, "fn @root(%n:bv32) -> () {
                entry:
                  write_reg[7, bv32] 0:bv32
                  jump header(%n)
                header(%rem:bv32):
                  %done:bv1 = eq %rem, 0:bv32
                  br_if %done, exit, body
                body:
                  call 1:bv32, 32:bv32, back
                back:
                  %next:bv32 = sub %rem, 1:bv32
                  jump header(%next)
                exit: ret
            }")?;
            let callee = prog(32, &format!("fn @callee() -> () {{
                entry: jump head(2:bv32)
                head(%k:bv32):
                  %done:bv1 = eq %k, 0:bv32
                  br_if %done, exit, step
                step:
                  %x:bv32 = read_reg[7, bv32]
                  %y:bv32 = add %x, {step_val}:bv32
                  write_reg[7, bv32] %y
                  %nk:bv32 = sub %k, 1:bv32
                  jump head(%nk)
                exit: ret
            }}"))?;
            RamPlan::originals(root, [callee]).map_err(|e| e.to_string())
        };
        let bind_two = |step_val: u32| -> Result<RamPlan, String> {
            let prog = |pc, text: &str| {
                Program::supplied(Address { context: ContextId(1), pc }, MachineKind::GbaAapcs, &arch_common::abi::AAPCS, parse(text)?)
                    .map_err(|e| e.to_string())
            };
            let root = prog(0, "fn @root2(%n:bv32) -> () {
                entry:
                  write_reg[7, bv32] 0:bv32
                  jump header(%n)
                header(%rem:bv32):
                  %two:bv1 = ule 2:bv32, %rem
                  br_if %two, body, check_odd
                body:
                  call 1:bv32, 32:bv32, mid
                mid:
                  call 1:bv32, 32:bv32, back
                back:
                  %next:bv32 = sub %rem, 2:bv32
                  jump header(%next)
                check_odd:
                  %odd:bv1 = eq %rem, 1:bv32
                  br_if %odd, tail, exit
                tail:
                  call 1:bv32, 32:bv32, exit
                exit: ret
            }")?;
            let callee = prog(32, &format!("fn @callee() -> () {{
                entry: jump head(2:bv32)
                head(%k:bv32):
                  %done:bv1 = eq %k, 0:bv32
                  br_if %done, exit, step
                step:
                  %x:bv32 = read_reg[7, bv32]
                  %y:bv32 = add %x, {step_val}:bv32
                  write_reg[7, bv32] %y
                  %nk:bv32 = sub %k, 1:bv32
                  jump head(%nk)
                exit: ret
            }}"))?;
            RamPlan::originals(root, [callee]).map_err(|e| e.to_string())
        };
        let a = bind(1)?;
        let b_ok = bind_two(1)?;
        let b_bad = bind_two(2)?;
        let c_ok = Contract { calls: [Some(&a), Some(&b_ok)], registers: std::collections::BTreeSet::from([RegId(7)]), ..Contract::default() };
        let v_ok = compare(a.original(), b_ok.original(), &c_ok, RamLimits { max_blocks: 48, ..RamLimits::default() });
        assert!(matches!(v_ok, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v_ok:?}");
        let c_bad = Contract { calls: [Some(&a), Some(&b_bad)], registers: std::collections::BTreeSet::from([RegId(7)]), ..Contract::default() };
        let v_bad = compare(a.original(), b_bad.original(), &c_bad, RamLimits { max_blocks: 48, ..RamLimits::default() });
        assert!(matches!(v_bad, Verdict::Divergent(_)), "{v_bad:?}");
    }
    Ok(())
}

#[test]
fn base_houdini_budget_exhaustion_fails_closed() -> Result<(), String> {
    use std::fmt::Write;
    // Build >64 predicates where each selector value `sel = 1..=96` falsifies
    // a single distinct `Parity` or `GeTwo` predicate on its own register.
    // On a divergent pair guarded by `r_j == 1` (unreachable if false `GeTwo`
    // survives iteration 64), base Houdini must fail closed rather than fall through.
    let build = |right_side: bool, bug_from: Option<u32>| -> Result<ir_core::ast::Function, String> {
        let mut src = String::from("fn @sel_loop(%sel:bv32, %n:bv32) -> bv32 {\nentry:\n");
        let base_off = if right_side { 200u32 } else { 0u32 };
        let sel_off = if right_side { 48u32 } else { 0u32 };
        let mut any_one = None;
        for j in 0..24u32 {
            let reg = 10 + j;
            let odd_val = 3 + 4 * j + base_off;
            let even_val = 2 + 4 * j + base_off;
            let p_sel = 1 + sel_off + j;
            let g_sel = 25 + sel_off + j;
            writeln!(src, "  %cp{j}:bv1 = eq %sel, {p_sel}:bv32").expect("fmt");
            writeln!(src, "  %vp{j}:bv32 = select %cp{j}, {even_val}:bv32, {odd_val}:bv32").expect("fmt");
            writeln!(src, "  %cg{j}:bv1 = eq %sel, {g_sel}:bv32").expect("fmt");
            writeln!(src, "  %vr{j}:bv32 = select %cg{j}, 1:bv32, %vp{j}").expect("fmt");
            writeln!(src, "  write_reg[{reg}, bv32] %vr{j}").expect("fmt");
            if bug_from.is_some() {
                writeln!(src, "  %is1_{j}:bv1 = eq %vr{j}, 1:bv32").expect("fmt");
                any_one = Some(match any_one {
                    None => format!("%is1_{j}"),
                    Some(prev) => {
                        writeln!(src, "  %any{j}:bv1 = or {prev}, %is1_{j}").expect("fmt");
                        format!("%any{j}")
                    }
                });
            }
        }
        src.push_str("  jump header(%n)\n");
        if right_side {
            src.push_str("header(%rem:bv32):\n");
            src.push_str("  %two:bv1 = ule 2:bv32, %rem\n");
            src.push_str("  br_if %two, body, check_odd\n");
            src.push_str("body:\n");
            src.push_str("  %r2:bv32 = sub %rem, 2:bv32\n");
            src.push_str("  jump header(%r2)\n");
            src.push_str("check_odd:\n");
            src.push_str("  %odd:bv1 = eq %rem, 1:bv32\n");
            if let Some(min_len) = bug_from {
                let flag = any_one.expect("selector predicate");
                src.push_str("  br_if %odd, exit, exit\nexit:\n");
                writeln!(src, "  %long:bv1 = ule {min_len}:bv32, %n").expect("fmt");
                writeln!(src, "  %bug:bv1 = and %long, {flag}").expect("fmt");
                src.push_str("  %out:bv32 = select %bug, 99:bv32, 0:bv32\n  ret %out\n}\n");
            } else {
                src.push_str("  br_if %odd, tail, exit\ntail: ret 0:bv32\nexit: ret 0:bv32\n}\n");
            }
        } else {
            src.push_str("header(%rem:bv32):\n");
            src.push_str("  %done:bv1 = eq %rem, 0:bv32\n");
            src.push_str("  br_if %done, exit, body\n");
            src.push_str("body:\n");
            src.push_str("  %r1:bv32 = sub %rem, 1:bv32\n");
            src.push_str("  jump header(%r1)\n");
            src.push_str("exit:\n");
            src.push_str("  ret 0:bv32\n}\n");
        }
        parse(&src)
    };
    let left = build(false, None)?;
    let limits = RamLimits { max_blocks: 8, ..RamLimits::default() };
    let check = |right: &ir_core::ast::Function| compare(&left, right, &Contract::default(), limits);
    let v = check(&build(true, Some(0))?);
    assert!(!matches!(v, Verdict::Equivalent(_)), "unsound base Houdini fallthrough: {v:?}");

    // Identical outputs need only the exact 2:1 counter relation. False
    // sampled facts about unrelated selectors must not exhaust this proof.
    let v = check(&build(true, None)?);
    assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");

    // A real difference beyond the unroll bound defeats the core relation.
    // The stronger pass must fail closed if base refinement cannot finish.
    let v = check(&build(true, Some(8))?);
    assert!(
        matches!(v, Verdict::Unknown { kind: "loop", ref reason } if reason.contains("entry candidate refinement budget exhausted")),
        "expected honest exhaustion Unknown, got {v:?}"
    );
    Ok(())
}

#[test]
fn transient_post_ssa_temp_cannot_mask_step_divergence() -> Result<(), String> {
    // With `%len` forced odd, `ParityPeel`'s `stay` path is empty so `seeds[0]`
    // holds body-local `%tmp` from `s1`. Note that `fresh()` installs every key
    // of `seeds[0]` in `pre[0]`, so when `pair_run = 2` exposes `s2`, `State::join`
    // retains `%tmp` as `ite(s1, 0, cut0_tmp)` rather than dropping it; the
    // unconditional `post` prune + `is_some_and` in `induct_aligned` acts as
    // defense-in-depth if any future path drops a key from `post`.
    let left = parse("fn @transient_left(%n:bv32) -> bv32 {
        entry:
          %len:bv32 = or %n, 1:bv32
          write_reg[0, bv32] 0:bv32
          write_reg[1, bv32] 0:bv32
          jump header(%len)
        header(%rem:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, dispatch
        dispatch:
          %k:bv32 = read_reg[1, bv32]
          %low:bv1 = ule %k, 2:bv32
          br_if %low, s1, s2
        s1:
          %tmp:bv32 = add 0:bv32, 0:bv32
          %nk:bv32 = add %k, 1:bv32
          write_reg[1, bv32] %nk
          write_reg[0, bv32] %tmp
          %n1:bv32 = sub %rem, 1:bv32
          jump header(%n1)
        s2:
          write_reg[0, bv32] 1:bv32
          %n2:bv32 = sub %rem, 1:bv32
          jump header(%n2)
        exit:
          %out:bv32 = read_reg[0, bv32]
          ret %out
    }")?;
    let right = parse("fn @transient_right(%n:bv32) -> bv32 {
        entry:
          %len:bv32 = or %n, 1:bv32
          write_reg[0, bv32] 0:bv32
          write_reg[1, bv32] 0:bv32
          %b:bv32 = and %len, 1:bv32
          %odd:bv1 = ne %b, 0:bv32
          br_if %odd, peel, header(%len)
        peel:
          write_reg[1, bv32] 1:bv32
          %p1:bv32 = sub %len, 1:bv32
          jump header(%p1)
        header(%rem:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          write_reg[0, bv32] 0:bv32
          %n2:bv32 = sub %rem, 2:bv32
          jump header(%n2)
        exit:
          %out:bv32 = read_reg[0, bv32]
          ret %out
    }")?;
    let v = compare(&left, &right, &Contract::default(), RamLimits { max_blocks: 24, ..RamLimits::default() });
    assert!(!matches!(v, Verdict::Equivalent(_)), "transient temp must not mask divergence: {v:?}");
    assert!(matches!(v, Verdict::Divergent(_)), "expected replayed Divergent, got {v:?}");
    Ok(())
}

#[test]
fn speculative_peel_error_preserves_direct_phased_alignment() -> Result<(), String> {
    // `right` computes an unused even term `n - (n & 1)` that triggers a
    // speculative `ParityPeel` guard on `n`; peeling `left` creates a
    // 1-event cut vs 0-event stay (`Err("non-lockstep paths to cut")`).
    // `align_entries` must ignore that speculative failure and keep `direct_ok`.
    let left = parse("fn @ev1_spec(%n:bv32) -> bv32 {
        entry: jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %b:bv8 = read_input[1, bv8]
          %w:bv32 = zext[bv32] %b
          %acc1:bv32 = add %acc, %w
          %r1:bv32 = sub %rem, 1:bv32
          jump header(%r1, %acc1)
        exit: ret %acc
    }")?;
    let right = parse("fn @ev2_spec(%n:bv32) -> bv32 {
        entry:
          %low:bv32 = and %n, 1:bv32
          %unused_even:bv32 = sub %n, %low
          jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %two:bv1 = ule 2:bv32, %rem
          br_if %two, body, check_odd
        body:
          %b0:bv8 = read_input[1, bv8]
          %b1:bv8 = read_input[1, bv8]
          %w0:bv32 = zext[bv32] %b0
          %w1:bv32 = zext[bv32] %b1
          %t:bv32 = add %acc, %w0
          %acc2:bv32 = add %t, %w1
          %r2:bv32 = sub %rem, 2:bv32
          jump header(%r2, %acc2)
        check_odd:
          %odd:bv1 = eq %rem, 1:bv32
          br_if %odd, tail, exit
        tail:
          %bt:bv8 = read_input[1, bv8]
          %wt:bv32 = zext[bv32] %bt
          %acct:bv32 = add %acc, %wt
          ret %acct
        exit: ret %acc
    }")?;
    let c = Contract { observe: Observe::Events, ..Contract::default() };
    let v = compare(&left, &right, &c, RamLimits { max_blocks: 16, ..RamLimits::default() });
    assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");
    Ok(())
}

#[test]
fn parity_peel_survives_decoy_constant_before_real_guard() -> Result<(), String> {
    // `right` places an even decoy constant `4:bv32` in `reg9` (scanned before
    // SSA values by `parity_terms`). Testing `two_term` (`%n`) against the decoy
    // must not mark `(%n, 0)` seen before `%rem` (`%n - (%n & 1)`) is reached.
    let left = parse("fn @acc1_decoy(%n:bv32) -> bv32 {
        entry: jump header(%n, 0:bv32)
        header(%rem:bv32, %acc:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %acc1:bv32 = add %acc, 3:bv32
          %r1:bv32 = sub %rem, 1:bv32
          jump header(%r1, %acc1)
        exit: ret %acc
    }")?;
    let right = parse("fn @acc2_decoy(%n:bv32) -> bv32 {
        entry:
          write_reg[9, bv32] 4:bv32
          %bit:bv32 = and %n, 1:bv32
          %odd:bv1 = ne %bit, 0:bv32
          br_if %odd, peel, header(%n, 0:bv32)
        peel:
          %p_rem:bv32 = sub %n, 1:bv32
          jump header(%p_rem, 3:bv32)
        header(%rem:bv32, %acc:bv32):
          %done:bv1 = eq %rem, 0:bv32
          br_if %done, exit, body
        body:
          %acc2:bv32 = add %acc, 6:bv32
          %r2:bv32 = sub %rem, 2:bv32
          jump header(%r2, %acc2)
        exit: ret %acc
    }")?;
    let v = compare(&left, &right, &Contract::default(), RamLimits { max_blocks: 16, ..RamLimits::default() });
    assert!(matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })), "{v:?}");
    Ok(())
}

#[test]
fn cascading_shift_1to1_loop_falls_back_to_uncoupled_houdini() -> Result<(), String> {
    use std::fmt::Write;
    const STAGES: u32 = 20;
    const TRIGGER: u32 = 99;
    let build = |tail_val: u32| -> Result<ir_core::ast::Function, String> {
        let mut src = String::from("fn @cascade(%n:bv32) -> bv32 {\nentry:\n");
        for k in 0..STAGES {
            let reg = 10 + k;
            writeln!(src, "  write_reg[{reg}, bv32] {k}:bv32").expect("fmt");
        }
        src.push_str(
            "  jump header(%n)\n\
             header(%rem:bv32):\n\
               %done:bv1 = eq %rem, 0:bv32\n\
               br_if %done, exit, body\n\
             body:\n",
        );
        // Read all stages before writing so each step shifts strictly one stage down.
        for k in 0..STAGES {
            let reg = 10 + k;
            writeln!(src, "  %cur{k}:bv32 = read_reg[{reg}, bv32]").expect("fmt");
        }
        for k in 0..STAGES - 1 {
            let reg = 10 + k;
            let next = k + 1;
            writeln!(src, "  %hit{k}:bv1 = eq %cur{next}, {TRIGGER}:bv32").expect("fmt");
            writeln!(src, "  %nxt{k}:bv32 = select %hit{k}, {TRIGGER}:bv32, %cur{k}").expect("fmt");
            writeln!(src, "  write_reg[{reg}, bv32] %nxt{k}").expect("fmt");
        }
        let last_reg = 10 + STAGES - 1;
        writeln!(src, "  write_reg[{last_reg}, bv32] {tail_val}:bv32").expect("fmt");
        src.push_str(
            "  %r1:bv32 = sub %rem, 1:bv32\n\
               jump header(%r1)\n\
             exit:\n\
               %out:bv32 = read_reg[10, bv32]\n\
               ret %out\n}\n",
        );
        parse(&src)
    };
    let left = build(TRIGGER)?;
    let right_bad = build(TRIGGER - 1)?;
    // With max_blocks=8, equivalence cannot be proved by unrolling all 20 stages;
    // it requires >16 Houdini pruning rounds (one constant predicate dropped per stage).
    let eq = compare(&left, &left, &Contract::default(), RamLimits { max_blocks: 8, ..RamLimits::default() });
    // 20 stage register equalities + `%n` (2 Const + 1 Eq) + `%rem` (1 Eq).
    assert!(
        matches!(eq, Verdict::Equivalent(Proof::Lockstep { equalities, .. }) if equalities == STAGES as usize + 4),
        "expected Lockstep with {} equalities, got {eq:?}",
        STAGES as usize + 4
    );
    // Mutating the last stage must propagate through all 20 stages and replay Divergent.
    let bad = compare(&left, &right_bad, &Contract::default(), RamLimits { max_blocks: 64, ..RamLimits::default() });
    let Verdict::Divergent(d) = bad else {
        panic!("expected Divergent on mutated tail stage, got {bad:?}");
    };
    assert_eq!(d.first, "return[0]");
    assert!(d.replay.inputs[0].low_u64() >= u64::from(STAGES), "unexpected witness n={}", d.replay.inputs[0].low_u64());
    Ok(())
}

#[test]
fn uncoupled_1to1_fallback_budget_error_still_tries_phased() -> Result<(), String> {
    use std::fmt::Write;
    // 18 stages > 16 coupling rebuilds, while 18 stage regs + guard + phase
    // + `%n`/`%even`/`%rem` = 23 scalars (within the 24-scalar parity cap).
    const STAGES: u32 = 18;
    const TRIGGER: u32 = 99;
    const REG_GUARD: u32 = 10 + STAGES;
    const REG_PHASE: u32 = REG_GUARD + 1;
    let mut left_src = String::from("fn @cascade_reset(%n:bv32) -> bv32 {\nentry:\n");
    writeln!(left_src, "  %even:bv32 = and %n, 0xfffffffe:bv32").expect("fmt");
    for k in 0..STAGES {
        writeln!(left_src, "  write_reg[{}, bv32] {k}:bv32", 10 + k).expect("fmt");
    }
    writeln!(left_src, "  write_reg[{REG_GUARD}, bv32] 0:bv32").expect("fmt");
    writeln!(left_src, "  write_reg[{REG_PHASE}, bv32] 0:bv32").expect("fmt");
    left_src.push_str(
        "  jump header(%even)\n\
         header(%rem:bv32):\n\
           %done:bv1 = eq %rem, 0:bv32\n\
           br_if %done, exit, check_guard\n\
         check_guard:\n",
    );
    // Invariant reg == 0 hides 257 host reads while coupled, but uncoupled
    // 1:1 fallback visits `dead` and exceeds the host snapshot budget.
    writeln!(left_src, "  %g:bv32 = read_reg[{REG_GUARD}, bv32]").expect("fmt");
    left_src.push_str(
        "  %bad_g:bv1 = ne %g, 0:bv32\n\
           br_if %bad_g, dead, dispatch\n\
         dead:\n",
    );
    for i in 0..257u32 {
        writeln!(left_src, "  %in{i}:bv8 = read_input[{}, bv8]", i + 1).expect("fmt");
    }
    left_src.push_str(
        "  jump dispatch\n\
         dispatch:\n",
    );
    writeln!(left_src, "  %ph:bv32 = read_reg[{REG_PHASE}, bv32]").expect("fmt");
    left_src.push_str(
        "  %is_p0:bv1 = eq %ph, 0:bv32\n\
           br_if %is_p0, phase0, phase1\n\
         phase0:\n",
    );
    for k in 0..STAGES {
        writeln!(left_src, "  %cur{k}:bv32 = read_reg[{}, bv32]", 10 + k).expect("fmt");
    }
    for k in 0..STAGES - 1 {
        let next = k + 1;
        writeln!(left_src, "  %hit{k}:bv1 = eq %cur{next}, {TRIGGER}:bv32").expect("fmt");
        writeln!(left_src, "  %nxt{k}:bv32 = select %hit{k}, {TRIGGER}:bv32, %cur{k}").expect("fmt");
        writeln!(left_src, "  write_reg[{}, bv32] %nxt{k}", 10 + k).expect("fmt");
    }
    writeln!(left_src, "  write_reg[{}, bv32] {TRIGGER}:bv32", 10 + STAGES - 1).expect("fmt");
    writeln!(left_src, "  write_reg[{REG_PHASE}, bv32] 1:bv32").expect("fmt");
    left_src.push_str(
        "  %r0:bv32 = sub %rem, 1:bv32\n\
           jump header(%r0)\n\
         phase1:\n",
    );
    for k in 0..STAGES {
        writeln!(left_src, "  write_reg[{}, bv32] {k}:bv32", 10 + k).expect("fmt");
    }
    writeln!(left_src, "  write_reg[{REG_PHASE}, bv32] 0:bv32").expect("fmt");
    left_src.push_str(
        "  %r1:bv32 = sub %rem, 1:bv32\n\
           jump header(%r1)\n\
         exit:\n\
           %out:bv32 = read_reg[10, bv32]\n\
           ret %out\n}\n",
    );

    let mut right_src = String::from("fn @idle_pair(%n:bv32) -> bv32 {\nentry:\n");
    writeln!(right_src, "  %even:bv32 = and %n, 0xfffffffe:bv32").expect("fmt");
    for k in 0..STAGES {
        writeln!(right_src, "  write_reg[{}, bv32] {k}:bv32", 10 + k).expect("fmt");
    }
    writeln!(right_src, "  write_reg[{REG_GUARD}, bv32] 0:bv32").expect("fmt");
    writeln!(right_src, "  write_reg[{REG_PHASE}, bv32] 0:bv32").expect("fmt");
    right_src.push_str(
        "  jump header(%even)\n\
         header(%rem:bv32):\n\
           %done:bv1 = eq %rem, 0:bv32\n\
           br_if %done, exit, body\n\
         body:\n\
           %r2:bv32 = sub %rem, 2:bv32\n\
           jump header(%r2)\n\
         exit:\n\
           %out:bv32 = read_reg[10, bv32]\n\
           ret %out\n}\n",
    );

    let left = parse(&left_src)?;
    let right = parse(&right_src)?;
    let v = compare(&left, &right, &Contract::default(), RamLimits { max_blocks: 16, ..RamLimits::default() });
    assert!(
        matches!(v, Verdict::Equivalent(Proof::PhasedLockstep { strides: [2, 1], .. })),
        "expected PhasedLockstep [2, 1], got {v:?}"
    );
    Ok(())
}
