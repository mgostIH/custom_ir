use std::collections::BTreeMap;

use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use ir_core::{ast::{BlockId, RegId}, provenance::{Address, Site}, text::parse};
use ir_passes::ReadOnlyImage;

use super::*;
use crate::{frame::SlotLifetime, value::analyze_verified_with_image};

const TRAMPOLINE: &str = "fn @call_via_r1() -> () {
  entry:
    %0: bv32 = read_reg[1, bv32]
    %1: bv1 = extract[0, bv1] %0
    %2: bv32 = select %1, 0xfffffffe:bv32, 0xfffffffc:bv32
    %3: bv32 = and %0, %2
    %4: bv32 = zext[bv32] %1
    write_reg[15, bv32] %3
    indirect_jump %4, %3
}";

const TABLE: u64 = 0x0800_1000;
const VENEER: u64 = 0x0800_0100;

fn thumb(pc: u64) -> Address {
    Address { context: THUMB, pc }
}

fn veneer() -> Address {
    Address { context: ARM, pc: VENEER }
}

/// Four Thumb entries, their ARM aliases four bytes on, and the trampoline.
fn known(a: Address) -> bool {
    let entry = |o: u64| [0x200, 0x300, 0x400, 0x500].contains(&o);
    a == veneer()
        || (a.context == THUMB && a.pc.checked_sub(0x0800_0000).is_some_and(entry))
        || (a.context == ARM && a.pc.checked_sub(0x0800_0004).is_some_and(entry))
}

fn table_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

struct Setup<'a> {
    trampoline: &'a str,
    words: &'a [u32],
    table: u64,
    indexed: Option<Indexed>,
    closed_writes: Option<&'a BTreeMap<Address, BTreeSet<RegId>>>,
}

impl Default for Setup<'_> {
    fn default() -> Self {
        Self { trampoline: TRAMPOLINE, words: &[], table: TABLE, indexed: None, closed_writes: None }
    }
}

fn facts_with(text: &str, setup: Setup<'_>) -> Result<Facts, String> {
    let f = parse(text)?;
    let bytes = table_bytes(setup.words);
    let ranges_storage = [(setup.table, bytes.as_slice())];
    let image = ReadOnlyImage::new(if bytes.is_empty() { &[] } else { &ranges_storage })?;
    let ranges = analyze_verified_with_image(&f, Some(&image))?;
    let trampoline = Trampoline::recognize(&parse(setup.trampoline)?, &AAPCS).ok_or("not a trampoline")?;
    let trampolines = BTreeMap::from([(veneer(), trampoline)]);
    let trampolines = Evaluations::new(&trampolines, 1 << 10);
    let indexed = setup.indexed;
    let frame = crate::frame::recover(&f, &AAPCS)?;
    let no_closed = BTreeMap::new();
    let cx = Context {
        abi: &AAPCS,
        image: Some(&image),
        entry: &known,
        entry_pc: &|pc| [THUMB, ARM].into_iter().any(|context| known(Address { context, pc })),
        trampolines: &trampolines,
        frame: Some(&frame),
        closed_writes: setup.closed_writes.unwrap_or(&no_closed),
        returns: &|_| None,
        indexed: &|site: Site| indexed.filter(|_| matches!(site, Site::Inst(..))),
        constant: &|_: Site| None,
        dispatch_loads: None,
    };
    Ok(collect(&f, &ranges, &cx))
}

#[test]
fn receiver_forwarding_requires_the_entire_return_push_below_entry_sp() -> Result<(), String> {
    use ir_core::provenance::{Bundle, SourceInst};

    let abi = &arch_common::abi::WIN64;
    let block = BlockId(0);
    let store = Site::Inst(block, 2);
    let target = Address { context: ContextId(0), pc: 0x2000 };
    let instruction: Bundle = vec![SourceInst {
        address: Address { pc: 0x1000, ..target }, bytes: Box::new([0xe8, 0xfb, 0x0f, 0, 0]),
    }].into();
    let source = ir_core::provenance::Provenance::from([(store, instruction.clone()), (Site::Term(block), instruction)]);
    let trampolines = BTreeMap::new();
    let evaluations = Evaluations::new(&trampolines, 0);

    for (adjust, contract, forwarded) in [
        (48, FrameContract::AbiPrivateLocals, true),
        (4, FrameContract::AbiPrivateLocals, false),
        (48, FrameContract::StrictFlatMemory, false),
    ] {
        let body = parse(&format!("fn @forward() -> () {{
            entry:
                %sp: bv64 = read_reg[4, bv64]
                %pushed: bv64 = sub %sp, {adjust}:bv64
                write_mem[bv64, le, align=1] %pushed, 4101:bv64
                write_reg[4, bv64] %pushed
                call 0:bv32, 8192:bv64, done
            done:
                write_reg[0, bv64] 0:bv64
                ret
        }}"))?;
        let frame = frame::recover_with_contract(&body, abi, contract)?;
        assert_eq!(frame.slots[&(-adjust, Width::B64)].lifetime, SlotLifetime::Escaping);
        let ranges = analyze_verified_with_image(&body, None)?;
        let cx = Context {
            abi, image: None, entry: &|a| a == target, entry_pc: &|pc| pc == target.pc,
            trampolines: &evaluations, frame: Some(&frame),
            closed_writes: &BTreeMap::new(), returns: &|_| None,
            indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let facts = collect_dispatch(&body, &ranges, &cx, DispatchContext { source: &source, preserves_entry_vptr: &|_| false });
        let expected = [(target, block, Conditions { stack_frame: true, ..Default::default() })];
        assert_eq!(facts.receiver_arguments, &expected[..usize::from(forwarded)]);
    }
    Ok(())
}

#[test]
fn entry_receiver_shape_does_not_assume_frame_disjointness() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    for (write, expected) in [
        ("write_mem[bv64, le, align=1] %save, %saved", Some(DispatchReceiver::EntryShape)),
        ("write_mem[bv64, le, align=1] %other, %saved", None),
        ("", Some(DispatchReceiver::Entry)),
    ] {
        let body = parse(&format!("fn @dispatch() -> () {{
          entry:
            %sp: bv64 = read_reg[4, bv64]
            %this: bv64 = read_reg[1, bv64]
            %saved: bv64 = read_reg[3, bv64]
            %other: bv64 = read_reg[2, bv64]
            %save: bv64 = add %sp, 16:bv64
            {write}
            %table: bv64 = read_mem[bv64, le, align=1] %this
            %slot: bv64 = add %table, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %target, done
          done:
            ret
        }}"))?;
        let frame = frame::recover_with_contract(&body, abi, FrameContract::StrictFlatMemory)?;
        let ranges = analyze_verified_with_image(&body, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context {
            abi, image: None, entry: &|_| false, entry_pc: &|_| false,
            trampolines: &trampolines, frame: Some(&frame), closed_writes: &BTreeMap::new(),
            returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let facts = collect_dispatch(&body, &ranges, &cx, DispatchContext { source: &Default::default(), preserves_entry_vptr: &|_| false });
        assert_eq!(facts.dispatch_receivers.first().map(|&(_, receiver, _)| receiver), expected);
        assert!(facts.dispatch_receivers.iter().all(|&(_, _, conditions)| conditions.is_empty()));
    }
    Ok(())
}

#[test]
fn win64_entry_receiver_dispatch_uses_owned_home_even_when_a_slot_escapes() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let rbx = RegId(3);
    for publish in ["", "write_reg[2, bv64] %save"] {
        let body = parse(&format!("fn @dispatch() -> () {{
          entry:
            %entry: bv64 = read_reg[4, bv64]
            %save: bv64 = add %entry, 16:bv64
            %old: bv64 = read_reg[3, bv64]
            write_mem[bv64, le, align=1] %save, %old
            %object: bv64 = read_reg[1, bv64]
            write_reg[3, bv64] %object
            %receiver: bv64 = read_reg[3, bv64]
            %table: bv64 = read_mem[bv64, le, align=1] %receiver
            %slot: bv64 = add %table, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=1] %slot
            %allocated: bv64 = sub %entry, 40:bv64
            %pushed: bv64 = sub %allocated, 8:bv64
            write_mem[bv64, le, align=1] %pushed, 4101:bv64
            write_reg[4, bv64] %pushed
            write_reg[1, bv64] %receiver
            {publish}
            call 0:bv32, %target, done
          done:
            %sp: bv64 = read_reg[4, bv64]
            %reload: bv64 = add %sp, 56:bv64
            %saved: bv64 = read_mem[bv64, le, align=1] %reload
            write_reg[3, bv64] %saved
            %entry_sp: bv64 = add %sp, 40:bv64
            %resume: bv64 = read_mem[bv64, le, align=1] %entry_sp
            %caller_sp: bv64 = add %entry_sp, 8:bv64
            write_reg[4, bv64] %caller_sp
            indirect_jump 0:bv32, %resume
        }}"))?;
        let frame = frame::recover(&body, abi)?;
        let home = &frame.slots[&(16, Width::B64)];
        assert_eq!(frame.machine_returns.len(), 1);
        assert_eq!(frame.preserved_registers.contains(&rbx), publish.is_empty());
        assert_eq!(frame.scoped.iter().any(|web| web.offset == 16 && !web.has_entry
            && web.writes == home.writes && web.reads == home.reads), publish.is_empty());

        let ranges = analyze_verified_with_image(&body, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context {
            abi, image: None, entry: &|_| false, entry_pc: &|_| false,
            trampolines: &trampolines, frame: Some(&frame), closed_writes: &BTreeMap::new(),
            returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let facts = collect_dispatch(&body, &ranges, &cx, DispatchContext { source: &Default::default(), preserves_entry_vptr: &|_| false });
        assert_eq!(facts.dispatch_receivers, [(BlockId(0), DispatchReceiver::Entry, Conditions {
            stack_frame: true, ..Default::default()
        })]);
    }
    Ok(())
}

#[test]
fn entry_shape_joins_and_captured_vptr_needs_only_register_preservation() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let bytes = [0; 8];
    let spans = [(0x2000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let alias = "%sp: bv64 = read_reg[4, bv64]\n%home: bv64 = add %sp, 40:bv64\nwrite_mem[bv64, le, align=1] %home, %this";
    for (before, alternate, after, expected, register_only) in [
        (alias, "", "jump invoke", DispatchReceiver::EntryShape, false),
        (alias, "write_mem[bv64, le, align=1] %this, 0x2000:bv64", "jump invoke", DispatchReceiver::EntryShape, false),
        (alias, "%unknown: bv64 = read_input[1, bv64]\nwrite_mem[bv64, le, align=1] %this, %unknown",
            "jump invoke", DispatchReceiver::EntryShape, false),
        (alias, "write_mem[bv32, le, align=1] %this, 0x2000:bv32", "jump invoke", DispatchReceiver::EntryShape, false),
        ("", "", "%unknown: bv64 = read_input[1, bv64]\ncall 0:bv32, %unknown, invoke", DispatchReceiver::Entry, true),
    ] {
        let body = parse(&format!("fn @reader() -> () {{
            entry:
                %this: bv64 = read_reg[1, bv64]
                write_reg[3, bv64] %this
                %flag: bv1 = read_input[0, bv1]
                br_if %flag, left, right
            left:
                {before}
                jump capture
            right:
                {alternate}
                jump capture
            capture:
                %table: bv64 = read_mem[bv64, le, align=1] %this
                %slot: bv64 = add %table, 8:bv64
                %method: bv64 = read_mem[bv64, le, align=1] %slot
                {after}
            invoke:
                %saved: bv64 = read_reg[3, bv64]
                write_reg[1, bv64] %saved
                call 0:bv32, %method, done
            done: ret
        }}"))?;
        let frame = frame::recover(&body, abi)?;
        let ranges = analyze_verified_with_image(&body, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context {
            abi, image: Some(&image), entry: &|_| false, entry_pc: &|_| false, trampolines: &trampolines,
            frame: Some(&frame), closed_writes: &BTreeMap::new(), returns: &|_| None,
            indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let found = collect_dispatch(&body, &ranges, &cx, DispatchContext {
            source: &Default::default(), preserves_entry_vptr: &|_| false,
        });
        assert_eq!(found.dispatch_receivers.iter().map(|&(b, r, c)| (b, r, c.open_call_preservation)).collect::<Vec<_>>(),
            [(BlockId(4), expected, register_only)]);
        assert_eq!(found.register_only_receivers.as_slice(), &[BlockId(4)][..usize::from(register_only)]);
    }
    Ok(())
}

#[test]
fn captured_vptr_across_call_bypass_requires_preservation_on_both_paths() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    for (reg, after, expected) in [(3, "", true), (3, "write_reg[3, bv64] 0:bv64", false), (0, "", false)] {
        let body = parse(&format!("fn @dispatch() -> () {{
            entry:
                %object: bv64 = read_reg[1, bv64]
                %field: bv64 = add %object, 8:bv64
                %table: bv64 = read_mem[bv64, le, align=1] %field
                write_reg[{reg}, bv64] %table
                %flag: bv1 = read_input[0, bv1]
                br_if %flag, invoke, grow
            grow:
                call 0:bv32, 0x3000:bv64, after
            after:
                {after}
                jump invoke
            invoke:
                %saved: bv64 = read_reg[{reg}, bv64]
                %slot: bv64 = add %saved, 40:bv64
                %method: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %method, done
            done: ret
        }}"))?;
        let ranges = analyze_verified_with_image(&body, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context {
            abi, image: None, entry: &|_| false, entry_pc: &|_| false,
            trampolines: &trampolines, frame: None, closed_writes: &BTreeMap::new(),
            returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let facts = collect(&body, &ranges, &cx);
        let [site] = facts.sites.as_slice() else { return Err("expected one indirect site".into()); };
        if expected {
            assert!(matches!(site.origin, Some(Origin::Slot { offset: 40, vptr: Some(8), .. })));
            assert_eq!(site.conditions, Conditions { open_call_preservation: true, stack_frame: false });
        } else {
            assert!(site.origin.is_none(), "{site:?}");
        }
    }
    Ok(())
}

fn win64_dispatch(f: &Function, closed_writes: &BTreeMap<Address, BTreeSet<RegId>>) -> Result<Facts, String> {
    let ranges = analyze_verified_with_image(f, None)?;
    let empty = BTreeMap::new();
    let trampolines = Evaluations::new(&empty, 0);
    let cx = Context {
        abi: &arch_common::abi::WIN64, image: None, entry: &|_| true, entry_pc: &|_| true,
        trampolines: &trampolines, frame: None, closed_writes, returns: &|_| None,
        indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
    };
    Ok(collect_dispatch(f, &ranges, &cx, DispatchContext {
        source: &Default::default(), preserves_entry_vptr: &|_| false,
    }))
}

#[test]
fn joined_parameter_writers_do_not_choose_one_arms_constant() -> Result<(), String> {
    let f = parse("fn @dispatch(%p: bv64) -> () {
        entry: %is_first: bv1 = eq %p, 0x3000:bv64
            br_if %is_first, first, second_check
        first: write_reg[3, bv64] %p
            jump invoke
        second_check: %is_second: bv1 = eq %p, 0x4000:bv64
            br_if %is_second, second, done
        second: write_reg[3, bv64] %p
            jump invoke
        invoke: %method: bv64 = read_reg[3, bv64]
            call 0:bv32, %method, done
        done: ret
    }")?;
    let found = win64_dispatch(&f, &BTreeMap::new())?;
    let [site] = found.sites.as_slice() else { return Err("expected one indirect site".into()); };
    assert!(!matches!(site.origin, Some(Origin::Constant(_))), "{site:?}");
    Ok(())
}

#[test]
fn return_adjusted_stack_pointer_does_not_prune_a_vptr_clobber() -> Result<(), String> {
    let f = parse("fn @dispatch() -> () {
        entry: %object: bv64 = read_reg[1, bv64]
            %table: bv64 = read_mem[bv64, le, align=1] %object
            write_reg[3, bv64] %table
            call 0:bv32, 0x2000:bv64, choose
        choose: %flag: bv1 = read_input[0, bv1]
            br_if %flag, invoke, adjust
        adjust: write_reg[4, bv64] 0x6000:bv64
            call 0:bv32, 0x3000:bv64, check
        check: %sp: bv64 = read_reg[4, bv64]
            %same: bv1 = eq %sp, 0x6000:bv64
            br_if %same, invoke, clobber
        clobber: write_reg[3, bv64] 0:bv64
            jump invoke
        invoke: %saved: bv64 = read_reg[3, bv64]
            %slot: bv64 = add %saved, 40:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %method, done
        done: ret
    }")?;
    for closed in [BTreeMap::new(), BTreeMap::from([(Address { context: arch_common::registers::x86::LONG, pc: 0x3000 }, BTreeSet::new())])] {
        let found = win64_dispatch(&f, &closed)?;
        let [site] = found.sites.as_slice() else { return Err("expected one indirect site".into()); };
        assert!(site.origin.is_none(), "{site:?}");
    }
    Ok(())
}

#[test]
fn captured_vptr_passes_its_open_call_premise_to_the_entry_receiver() -> Result<(), String> {
    let f = parse("fn @dispatch() -> () {
        entry: %this: bv64 = read_reg[1, bv64]
            %table: bv64 = read_mem[bv64, le, align=1] %this
            write_reg[3, bv64] %table
            %flag: bv1 = read_input[0, bv1]
            br_if %flag, invoke, open
        open: call 0:bv32, 0x3000:bv64, invoke
        invoke: %saved: bv64 = read_reg[3, bv64]
            %slot: bv64 = add %saved, 40:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %slot
            write_reg[1, bv64] %this
            call 0:bv32, %method, done
        done: ret
    }")?;
    let found = win64_dispatch(&f, &BTreeMap::new())?;
    let [site] = found.sites.as_slice() else { return Err("expected one indirect site".into()); };
    assert!(matches!(site.origin, Some(Origin::Slot { offset: 40, vptr: Some(0), .. })));
    let conditions = Conditions { open_call_preservation: true, stack_frame: false };
    assert_eq!(site.conditions, conditions);
    assert_eq!(found.dispatch_receivers, [(site.block, DispatchReceiver::Entry, conditions)]);
    assert_eq!(found.register_only_receivers, [site.block]);
    Ok(())
}

#[test]
fn register_join_meters_infeasible_predecessor_edges() -> Result<(), String> {
    use std::fmt::Write as _;
    for (count, expect_slot) in [(2, true), (MAX_TRACE_STEPS + 1, false)] {
        let mut f = String::from("fn @dispatch() -> () {
            entry: %object: bv64 = read_reg[1, bv64]
                %table: bv64 = read_mem[bv64, le, align=1] %object
                write_reg[3, bv64] %table
                %flag: bv1 = read_input[0, bv1]
                br_if %flag, invoke, arm0
        ");
        for i in 0..count {
            writeln!(f, "arm{i}: br_if 0:bv1, invoke, arm{}", i + 1).expect("write to string");
        }
        writeln!(f, "arm{count}: jump done").expect("write to string");
        f.push_str("invoke: %saved: bv64 = read_reg[3, bv64]
                %slot: bv64 = add %saved, 40:bv64
                %method: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %method, done
            done: ret
        }");
        let found = win64_dispatch(&parse(&f)?, &BTreeMap::new())?;
        let [site] = found.sites.as_slice() else { return Err("expected one indirect site".into()); };
        assert_eq!(site.origin.is_some(), expect_slot, "{site:?}");
    }
    Ok(())
}

#[test]
fn callback_initializer_charges_conditional_arguments_once() -> Result<(), String> {
    let run = |tail: &str, params: &str| facts(&format!("fn @reader() -> () {{
        entry:
            %flag: bv1 = read_input[0, bv1]
            %head: bv32 = read_mem[bv32, le, align=4] 0x02001000:bv32
            br_if %flag, invoke(%head{tail}), done
        invoke(%base: bv32{params}):
            %slot: bv32 = add %base, 4:bv32
            %target: bv32 = read_mem[bv32, le, align=4] %slot
            call 1:bv32, %target, done
        done: ret
    }}"), &[0]);
    // Two visited nodes and two inspected edges leave 28 steps for arguments.
    for (padding, expected) in [(0, true), (15, true), (27, true), (28, false)] {
        let tail = ", 0:bv64".repeat(padding);
        let params = (0..padding).map(|i| format!(", %p{i}: bv64")).collect::<String>();
        let found = run(&tail, &params)?;
        if expected {
            let [(_, dispatch)] = found.initial_dispatches.as_slice() else {
                return Err(format!("expected initializer path with {padding} padding arguments"));
            };
            assert_eq!(dispatch.target.offset, 4);
        } else {
            assert!(found.initial_dispatches.is_empty());
        }
    }
    Ok(())
}

#[test]
fn callback_initializer_meters_non_dominating_use_lists() -> Result<(), String> {
    let users = (0..64).map(|i| format!("%user{i}: bv1 = not %flag\n")).collect::<String>();
    let run = |users: &str| facts(&format!("fn @reader() -> () {{
        entry:
            %flag: bv1 = read_input[0, bv1]
            %head: bv32 = read_mem[bv32, le, align=4] 0x02001000:bv32
            br_if %flag, invoke(%head), done
        invoke(%base: bv32):
            {users}
            %slot: bv32 = add %base, 4:bv32
            %target: bv32 = read_mem[bv32, le, align=4] %slot
            call 1:bv32, %target, done
        done: ret
    }}"), &[0]);
    assert_eq!(run("")?.initial_dispatches.len(), 1);
    assert!(run(&users)?.initial_dispatches.is_empty());
    Ok(())
}

#[test]
fn callback_initializer_marks_only_the_spilled_head() -> Result<(), String> {
    let body = parse("fn @reader() -> () {
        entry:
            %branch: bv1 = read_input[0, bv1]
            br_if %branch, direct, spilled
        direct:
            %plain: bv64 = read_mem[bv64, le, align=8] 0x2000:bv64
            jump joined(%plain)
        spilled:
            %head: bv64 = read_mem[bv64, le, align=8] 0x2008:bv64
            %sp: bv64 = read_reg[4, bv64]
            %home: bv64 = add %sp, 16:bv64
            write_mem[bv64, le, align=8] %home, %head
            %restored: bv64 = read_mem[bv64, le, align=8] %home
            jump joined(%restored)
        joined(%table: bv64):
            %slot: bv64 = add %table, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=8] %slot
            call 0:bv32, %target, done
        done: ret
    }")?;
    let abi = &arch_common::abi::WIN64;
    let ranges = analyze_verified_with_image(&body, None)?;
    let frame = frame::recover(&body, abi)?;
    let empty = BTreeMap::new();
    let trampolines = Evaluations::new(&empty, 0);
    let cx = Context {
        abi, image: None, entry: &|_| false, entry_pc: &|_| false,
        trampolines: &trampolines, frame: Some(&frame), closed_writes: &BTreeMap::new(), returns: &|_| None,
        indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
    };
    let found = collect_initialized(&body, &ranges, &cx, None, &ReadOnlyImage::new(&[])?, Default::default());
    let [(_, path)] = found.initial_dispatches.as_slice() else { return Err("missing initializer paths".into()) };
    assert_eq!(path.heads.iter().map(|head| head.cell.base).collect::<Vec<_>>(), [0x2000, 0x2008]);
    assert_eq!(path.stack_frame_paths, Some([2, 0]));
    Ok(())
}

#[test]
fn callback_initializer_keeps_baseline_indirection_with_an_abi_exact_head() -> Result<(), String> {
    let body = parse("fn @reader() -> () {
        entry:
            write_reg[3, bv64] 0x2000:bv64
            %unknown: bv64 = read_input[1, bv64]
            call 0:bv32, %unknown, resume
        resume:
            %cell: bv64 = read_reg[3, bv64]
            %pointer: bv64 = read_mem[bv64, le, align=8] %cell
            %base: bv64 = read_mem[bv64, le, align=8] %pointer
            %slot: bv64 = add %base, 8:bv64
            %target: bv64 = read_mem[bv64, le, align=8] %slot
            call 0:bv32, %target, done
        done: ret
    }")?;
    let bytes = 0x3000u64.to_le_bytes();
    let spans = [(0x2000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let ranges = analyze_verified_with_image(&body, Some(&image))?;
    let empty = BTreeMap::new();
    let trampolines = Evaluations::new(&empty, 0);
    let cx = Context {
        abi: &arch_common::abi::WIN64, image: Some(&image), entry: &|_| false, entry_pc: &|_| false,
        trampolines: &trampolines, frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None,
        indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
    };
    let found = collect(&body, &ranges, &cx);
    let [(_, path)] = found.initial_dispatches.as_slice() else { return Err("missing initializer paths".into()) };
    assert_eq!(path.heads.iter().map(|head| head.cell.base).collect::<Vec<_>>(), [0x3000, 0x2000]);
    assert_eq!(path.links.iter().filter(|link| link.read.is_some()).count(), 1);
    Ok(())
}

fn facts(text: &str, words: &[u32]) -> Result<Facts, String> {
    facts_with(text, Setup { words, ..Setup::default() })
}

#[test]
fn callback_stores_collect_phi_alternatives_and_wide_copy_lanes() -> Result<(), String> {
    let text = "fn @install() -> () {
      entry:
        %flag: bv1 = read_reg[0, bv1]
        br_if %flag, left, right
      left:
        jump shared(0x08000201:bv32, 0x08001000:bv32)
      right:
        jump shared(0x08000301:bv32, 0x08001004:bv32)
      shared(%cb: bv32, %src: bv32):
        %one: bv32 = read_mem[bv32, le, align=4] %src
        %pair: bv64 = read_mem[bv64, le, align=8] 0x08001000:bv32
        write_mem[bv32, le, align=4] 0x02000000:bv32, %cb
        write_mem[bv32, le, align=4] 0x02000004:bv32, %one
        write_mem[bv64, le, align=8] 0x02000008:bv32, %pair
        ret
    }";
    let output = facts(text, &[0x08000401, 0x08000501])?;
    let actual: Vec<_> = output.stores.iter().map(|(_, dest, raw)| (dest.base, *raw)).collect();
    assert_eq!(actual, [
        (0x02000000, 0x08000201), (0x02000000, 0x08000301),
        (0x02000004, 0x08000401), (0x02000004, 0x08000501),
        (0x02000008, 0x08000401), (0x0200000c, 0x08000501),
    ]);
    let readonly_missing = facts(text, &[])?;
    assert!(readonly_missing.stores.iter().all(|(_, dest, _)| dest.base == 0x02000000));
    Ok(())
}

#[test]
fn callback_join_ignores_infeasible_edge_from_reachable_predecessor() -> Result<(), String> {
    let output = facts("fn @install() -> () {
      entry:
        %flag: bv1 = read_reg[0, bv1]
        br_if %flag, left, right
      left:
        br_if 0:bv1, shared(0x08000201:bv32), exit
      right:
        %pick: bv1 = read_reg[1, bv1]
        br_if %pick, shared(0x08000301:bv32), shared(0x08000401:bv32)
      shared(%cb: bv32):
        write_mem[bv32, le, align=4] 0x02000000:bv32, %cb
        jump exit
      exit:
        ret
    }", &[])?;
    let actual: Vec<_> = output.stores.iter().map(|(_, dest, raw)| (dest.base, *raw)).collect();
    assert_eq!(actual, [(0x02000000, 0x08000301), (0x02000000, 0x08000401)]);
    Ok(())
}

#[test]
fn callback_initializer_follows_distinct_register_definitions_at_a_join() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let padding = "write_reg[0, bv64] 0:bv64\n".repeat(128);
    for (reg, suffix, expected, conditional) in [
        (3, "", Some(&[0x2000, 0x2008][..]), true),
        (2, "", Some(&[0x2000][..]), false),
        (3, "barrier[fence]", Some(&[0x2000][..]), false),
        (3, padding.as_str(), None, false),
    ] {
        let body = parse(&format!("fn @reader() -> () {{
            entry:
                %condition: bv1 = read_input[0, bv1]
                br_if %condition, direct, through_call
            direct:
                %head1: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
                write_reg[{reg}, bv64] %head1
                jump joined
            through_call:
                %head2: bv64 = read_mem[bv64, le, align=1] 0x2008:bv64
                write_reg[{reg}, bv64] %head2
                {suffix}
                %unknown: bv64 = read_input[1, bv64]
                call 0:bv32, %unknown, joined
            joined:
                %head: bv64 = read_reg[{reg}, bv64]
                %slot: bv64 = add %head, 0x70:bv64
                %callback: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %callback, done
            done:
                ret
        }}"))?;
        let ranges = analyze_verified_with_image(&body, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context {
            abi, image: None, entry: &|_| false, entry_pc: &|_| false, trampolines: &trampolines,
            frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None,
            indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
        };
        let found = collect_initialized(&body, &ranges, &cx, None, &ReadOnlyImage::new(&[])?, Default::default());
        let Some(expected) = expected else {
            assert!(found.initial_dispatches.is_empty(), "instruction cap must bound all scans");
            continue;
        };
        let [(BlockId(3), path)] = found.initial_dispatches.as_slice() else {
            return Err(format!("expected the joined callback path, got {:?}", found.initial_dispatches));
        };
        assert_eq!(path.target.offset, 0x70);
        assert_eq!(path.heads.iter().map(|head| head.cell.base).collect::<Vec<_>>(), expected);
        assert_eq!(path.conditions.open_call_preservation, conditional);
    }
    Ok(())
}

#[test]
fn callback_initializer_fallback_augments_a_partial_phi() -> Result<(), String> {
    let body = parse("fn @reader() -> () {
        entry:
            %branch: bv1 = read_input[0, bv1]
            br_if %branch, direct, through_call
        direct:
            %head0: bv64 = read_mem[bv64, le, align=1] 0x2000:bv64
            jump joined(%head0)
        through_call:
            write_reg[3, bv64] 0x2008:bv64
            %unknown: bv64 = read_input[1, bv64]
            call 0:bv32, %unknown, resume
        resume:
            %addr: bv64 = read_reg[3, bv64]
            %head1: bv64 = read_mem[bv64, le, align=1] %addr
            jump joined(%head1)
        joined(%head: bv64):
            %slot: bv64 = add %head, 0x70:bv64
            %callback: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %callback, done
        done: ret
    }")?;
    let ranges = analyze_verified_with_image(&body, None)?;
    let empty = BTreeMap::new();
    let trampolines = Evaluations::new(&empty, 0);
    let cx = Context {
        abi: &arch_common::abi::WIN64, image: None, entry: &|_| false, entry_pc: &|_| false, trampolines: &trampolines,
        frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None,
        indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
    };
    let found = collect_initialized(&body, &ranges, &cx, None, &ReadOnlyImage::new(&[])?, Default::default());
    let [(BlockId(4), path)] = found.initial_dispatches.as_slice() else { return Err("missing phi path".into()) };
    assert_eq!(path.heads.iter().map(|head| head.cell.base).collect::<Vec<_>>(), [0x2000, 0x2008]);
    assert!(path.conditions.open_call_preservation);
    assert!(path.links.iter().all(|link| link.read.is_none()));
    assert_eq!(path.open_call_paths, Some([2, 0]));
    let exact = Context { constant: &|site| (site == Site::Inst(BlockId(3), 1)).then_some(0x2008), ..cx };
    let found = collect_initialized(&body, &ranges, &exact, None, &ReadOnlyImage::new(&[])?, Default::default());
    assert_eq!(found.initial_dispatches[0].1.heads, path.heads);
    assert!(!found.initial_dispatches[0].1.conditions.open_call_preservation);
    Ok(())
}

#[test]
fn callback_phi_budget_counts_infeasible_edges() -> Result<(), String> {
    use std::fmt::Write as _;

    let fan_in = |feasible_first| -> Result<Facts, String> {
        let mut text = "fn @install() -> () {\nentry:\n  jump branch0\n".to_owned();
        let feasible = "  live:\n    %pick: bv1 = read_reg[1, bv1]
            br_if %pick, shared(0x08000301:bv32), shared(0x08000401:bv32)\n";
        if feasible_first { text.push_str(feasible); }
        for i in 0..40 {
            let next = if i == 39 { "live".into() } else { format!("branch{}", i + 1) };
            writeln!(text, "  branch{i}:
                %pick{i}: bv1 = read_reg[0, bv1]
                br_if %pick{i}, dead{i}, {next}
              dead{i}:
                br_if 0:bv1, shared(0x08000201:bv32), {next}").map_err(|e| e.to_string())?;
        }
        if !feasible_first { text.push_str(feasible); }
        text.push_str("  shared(%cb: bv32):
            write_mem[bv32, le, align=4] 0x02000000:bv32, %cb
            ret
        }");
        facts(&text, &[])
    };
    assert!(fan_in(false)?.stores.is_empty());
    let first = fan_in(true)?;
    assert_eq!(first.stores.iter().map(|&(_, _, raw)| raw).collect::<Vec<_>>(),
        [0x08000301, 0x08000401]);
    Ok(())
}

#[test]
fn wide_callback_copy_rejects_misaligned_source() -> Result<(), String> {
    for align in [4, 8] {
        let output = facts(&format!("fn @install() -> () {{
          entry:
            %pair: bv64 = read_mem[bv64, le, align={align}] 0x08001004:bv32
            write_mem[bv64, le, align=8] 0x02000000:bv32, %pair
            ret
        }}"), &[0, 0x08000401, 0x08000501])?;
        assert!(output.callback_stores.is_empty(), "align={align}");
        assert!(output.stores.is_empty(), "align={align}");
    }
    Ok(())
}

#[test]
fn wide_callback_copy_reads_only_the_immutable_lane() -> Result<(), String> {
    for (endian, word) in [("le", 0x08000401u32), ("be", 0x08000401u32.swap_bytes())] {
        let output = facts_with(&format!("fn @install() -> () {{
          entry:
            %span: bv128 = read_mem[bv128, {endian}, align=16] 0x08001000:bv32
            write_mem[bv128, {endian}, align=16] 0x02000000:bv32, %span
            ret
        }}"), Setup { words: &[word], table: TABLE + 8, ..Setup::default() })?;
        let actual: Vec<_> = output.stores.iter().map(|(_, dest, raw)| (dest.base, *raw)).collect();
        assert_eq!(actual, [(0x02000008, 0x08000401)], "{endian}");
    }
    Ok(())
}

fn origin(text: &str, setup: Setup<'_>) -> Result<Option<Origin>, String> {
    let found = facts_with(text, setup)?;
    let [site] = found.sites.as_slice() else { return Err(format!("expected one site: {found:?}")) };
    Ok(site.origin.clone())
}

#[test]
fn a_pure_register_veneer_is_a_trampoline_and_a_return_is_not() -> Result<(), String> {
    let found = Trampoline::recognize(&parse(TRAMPOLINE)?, &AAPCS).ok_or("not a trampoline")?;
    assert_eq!(found.register, RegId(1));
    assert_eq!(found.target(0x0800_0201), Some(thumb(0x0800_0200)));
    assert_eq!(found.target(0x0800_0204), Some(Address { context: ARM, pc: 0x0800_0204 }));
    // `bx lr` returns: the link register is not a trampoline target.
    assert!(Trampoline::recognize(&parse(&TRAMPOLINE.replace("read_reg[1,", "read_reg[14,"))?, &AAPCS).is_none());
    // A veneer that also stores is not pure.
    let storing = TRAMPOLINE.replace("write_reg[15, bv32] %3", "write_reg[15, bv32] %3\n    write_mem[bv32, le, align=4] 0x03000000:bv32, %0");
    assert!(Trampoline::recognize(&parse(&storing)?, &AAPCS).is_none());
    Ok(())
}

/// Review regression: a veneer such as `add pc, r1, #4` transfers four bytes past the
/// register's value; its target is that of its exit, not of the ABI decoding.
#[test]
fn a_trampoline_target_is_its_evaluated_exit_not_the_decoded_register() -> Result<(), String> {
    let offset = "fn @add_pc() -> () {
  entry:
    %0: bv32 = read_reg[1, bv32]
    %1: bv32 = add %0, 4:bv32
    indirect_jump 0:bv32, %1
}";
    let caller = format!("fn @caller() -> () {{
  entry:
    write_reg[1, bv32] 0x08000200:bv32
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    let setup = Setup { trampoline: offset, ..Setup::default() };
    assert_eq!(origin(&caller, setup)?, Some(Origin::Constant(Address { context: ARM, pc: 0x0800_0204 })));
    Ok(())
}

/// Review regression: a computed call names its execution context; a target PC is
/// paired with it, never decoded as a stored code pointer.
#[test]
fn a_computed_call_needs_a_proved_context() -> Result<(), String> {
    let caller = "fn @caller(%mode: bv32) -> () {
  entry:
    call %mode, 0x08000204:bv32, after
  after:
    ret
}";
    let found = facts(caller, &[])?;
    assert_eq!(found.sites, [IndirectSite { block: BlockId(0), forwarded: false, transfer: None, origin: None, extension: None, conditions: Conditions::default() }]);
    let fixed = caller.replace("call %mode,", "call 1:bv32,").replace("0x08000204", "0x08000300");
    let found = facts(&fixed, &[])?;
    assert_eq!(found.sites.len(), 0, "a constant context and target is a direct call");
    Ok(())
}

/// Review regression: a host operation between the register write and the trampoline
/// call may replace the register.
#[test]
fn a_host_operation_hides_an_earlier_register_write() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    write_reg[1, bv32] 0x08000201:bv32
    device_write[3, bv32] 1:bv32
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    assert_eq!(origin(&caller, Setup::default())?, None);
    assert_eq!(origin(&caller.replace("    device_write[3, bv32] 1:bv32\n", ""), Setup::default())?,
        Some(Origin::Constant(thumb(0x0800_0200))));
    Ok(())
}

/// Review regression: a register's value reaches the call along single-predecessor
/// chains only; a call in between ends the entry value, a predecessor's load is found.
#[test]
fn register_origins_follow_reaching_writes() -> Result<(), String> {
    let through_call = format!("fn @caller() -> () {{
  entry:
    call 0:bv32, 0x08000600:bv32, next
  next:
    call 0:bv32, {VENEER}:bv32, after
  after:
    write_reg[1, bv32] 0:bv32
    ret
}}");
    let found = facts(&through_call, &[])?;
    assert_eq!(found.sites.iter().map(|s| s.origin.clone()).collect::<Vec<_>>(), [None]);
    let entry = format!("fn @caller() -> () {{
  entry:
    call 0:bv32, {VENEER}:bv32, after
  after:
    write_reg[1, bv32] 0:bv32
    ret
}}");
    assert_eq!(origin(&entry, Setup::default())?, Some(Origin::Parameter(RegId(1))));
    let loaded = format!("fn @caller() -> () {{
  entry:
    %f: bv32 = read_mem[bv32, le, align=4] 0x03000010:bv32
    write_reg[1, bv32] %f
    jump next
  next:
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    assert_eq!(origin(&loaded, Setup::default())?, Some(Origin::Field(Location::cell(0x0300_0010, 4, false))));
    Ok(())
}

/// The register passed to a trampoline is loaded from a read-only table under a
/// proved index bound: every selected word is a known Thumb entry, so the four
/// targets are exhaustive. One unknown word makes the bounded table not exhaustive.
#[test]
fn a_bounded_read_only_table_is_exhaustive_only_if_every_word_is_an_entry() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %i: bv32 = read_reg[0, bv32]
    %idx: bv32 = and %i, 3:bv32
    %off: bv32 = shl %idx, 2:bv32
    %addr: bv32 = add %off, {TABLE}:bv32
    %t: bv32 = read_mem[bv32, le, align=4] %addr
    write_reg[1, bv32] %t
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    let words = [0x0800_0201, 0x0800_0301, 0x0800_0401, 0x0800_0501];
    let found = facts(&caller, &words)?;
    let targets: Vec<Address> = [0x200, 0x300, 0x400, 0x500].map(|o| thumb(0x0800_0000 + o)).to_vec();
    assert_eq!(found.sites, [IndirectSite {
        block: BlockId(0),
        forwarded: false,
        transfer: Some(Transfer::Trampoline(veneer())),
        origin: Some(Origin::Table { location: Location { base: TABLE, stride: 4, count: Some(4), bytes: 4, big_endian: false }, targets, exhaustive: true }),
        extension: None,
        conditions: Conditions::default(),
    }]);
    let found = facts(&caller, &[0x0800_0201, 0x0800_0301, 0x1234, 0x0800_0501])?;
    assert_eq!(found.sites[0].origin, None);
    Ok(())
}

/// Review regression: a possibly unaligned load is read at every address it may use,
/// not only at the word-aligned ones.
#[test]
fn a_table_proof_reads_every_possible_unaligned_address() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %i: bv32 = read_reg[0, bv32]
    %bit: bv32 = and %i, 1:bv32
    %addr: bv32 = add %bit, {TABLE}:bv32
    %t: bv32 = read_mem[bv32, le, align=1] %addr
    write_reg[1, bv32] %t
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    // The word at TABLE + 1 is 0x01080002: no known entry.
    assert_eq!(origin(&caller, Setup { words: &[0x0800_0201, 0x0000_0008], ..Setup::default() })?, None);
    Ok(())
}

/// ARMv4 word loads rotate the loaded word by the address's low bits; an aligned
/// table address makes the rotation the identity, so the table is still found.
#[test]
fn an_aligned_rotating_word_load_is_still_a_table_load() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %i: bv32 = read_reg[0, bv32]
    %idx: bv32 = and %i, 3:bv32
    %off: bv32 = shl %idx, 2:bv32
    %addr: bv32 = add %off, {TABLE}:bv32
    %aligned: bv32 = and %addr, 0xfffffffc:bv32
    %w: bv32 = read_mem[bv32, le, align=4] %aligned
    %low: bv32 = and %addr, 3:bv32
    %amount: bv32 = shl %low, 3:bv32
    %t: bv32 = ror %w, %amount
    write_reg[1, bv32] %t
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    let words = [0x0800_0201, 0x0800_0301, 0x0800_0401, 0x0800_0501];
    let targets: Vec<Address> = [0x200, 0x300, 0x400, 0x500].map(|o| thumb(0x0800_0000 + o)).to_vec();
    let location = Location { base: TABLE, stride: 4, count: Some(4), bytes: 4, big_endian: false };
    assert_eq!(facts(&caller, &words)?.sites[0].origin, Some(Origin::Table { location, targets, exhaustive: true }));
    // A rotation by an unknown amount is not the loaded word.
    let unknown = caller.replace("%low: bv32 = and %addr, 3:bv32", "%low: bv32 = and %i, 3:bv32");
    assert_eq!(facts(&unknown, &words)?.sites[0].origin, None);
    Ok(())
}

const INDEXED_CALLER: &str = "fn @caller() -> () {
  entry:
    %i: bv32 = read_reg[0, bv32]
    %t: bv32 = read_mem[bv32, le, align=4] %i
    write_reg[1, bv32] %t
    call 0:bv32, 0x08000100:bv32, after
  after:
    ret
}";

/// Review regressions: indexed table proofs use only the proved slots (also when there
/// are too many to prove), and refuse selected addresses that wrap the address width.
#[test]
fn indexed_tables_stay_inside_the_proved_slots_and_the_address_width() -> Result<(), String> {
    let words = [0x0800_0201, 0x0800_0301, 0x1234];
    // Slots 1..=2: slot 2 is no entry, so only slot 1 corroborates; slot 0 is never read.
    let indexed = Some(Indexed { base: TABLE, stride: 4, bounds: Some((1, 2)) });
    let location = Location { base: TABLE + 4, stride: 4, count: Some(2), bytes: 4, big_endian: false };
    assert_eq!(origin(INDEXED_CALLER, Setup { words: &words, indexed, ..Setup::default() })?,
        Some(Origin::Table { location, targets: vec![thumb(0x0800_0300)], exhaustive: false }));
    // Only slots 1 and 2 are immutable: both selected words are entries.
    let tail = [0x0800_0301, 0x0800_0401];
    assert_eq!(origin(INDEXED_CALLER, Setup { words: &tail, table: TABLE + 4, indexed, ..Setup::default() })?,
        Some(Origin::Table { location, targets: vec![thumb(0x0800_0300), thumb(0x0800_0400)], exhaustive: true }));
    // 0xfffffffc + 4 wraps a 32-bit address to 0.
    let wrapping = Some(Indexed { base: 0xffff_fffc, stride: 4, bounds: Some((0, 1)) });
    assert_eq!(origin(INDEXED_CALLER, Setup { words: &[0x0800_0201], table: 0xffff_fffc, indexed: wrapping, ..Setup::default() })?, None);
    // Slots 2..=1999 are too many to prove: slots 0 and 1 are not selectable.
    let wide = Some(Indexed { base: TABLE, stride: 4, bounds: Some((2, 1999)) });
    let words = [0x0800_0201, 0x0800_0301, 0x0800_0401, 0];
    let location = Location { base: TABLE + 8, stride: 4, count: Some(1998), bytes: 4, big_endian: false };
    assert_eq!(origin(INDEXED_CALLER, Setup { words: &words, indexed: wide, ..Setup::default() })?,
        Some(Origin::Table { location, targets: vec![thumb(0x0800_0400)], exhaustive: false }));
    Ok(())
}

/// Review regression: an unconstrained 64-bit address over an image mapped at zero
/// spans too many cells to enumerate (the count must not overflow).
#[test]
fn an_unconstrained_wide_address_is_no_table() -> Result<(), String> {
    let caller = format!("fn @caller(%a: bv64) -> () {{
  entry:
    %t: bv32 = read_mem[bv32, le, align=1] %a
    write_reg[1, bv32] %t
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    assert_eq!(origin(&caller, Setup { words: &[0x0800_0201], table: 0, ..Setup::default() })?, None);
    // Review regression: a sole proved index at the top of the 64-bit space is enumerated
    // without overflowing its scan.
    let top = Some(Indexed { base: 0, stride: 1, bounds: Some((u64::MAX, u64::MAX)) });
    assert_eq!(origin(&caller, Setup { indexed: top, ..Setup::default() })?,
        Some(Origin::Field(Location { base: u64::MAX, stride: 1, count: Some(1), bytes: 4, big_endian: false })));
    // Cross-review regression: the full 64-bit index interval counts as unbounded.
    let full = Some(Indexed { base: 0, stride: 1, bounds: Some((0, u64::MAX)) });
    assert_eq!(origin(&caller, Setup { indexed: full, ..Setup::default() })?,
        Some(Origin::Field(Location { base: 0, stride: 1, count: None, bytes: 4, big_endian: false })));
    Ok(())
}

/// Review regressions: control flow back into the entry block ends entry values, both
/// in a caller (its entry block's register state on a later run) and in a veneer.
#[test]
fn re_entered_entry_blocks_hold_no_entry_values() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %x: bv32 = read_reg[0, bv32]
    %c: bv1 = trunc[bv1] %x
    br_if %c, again, go
  again:
    write_reg[1, bv32] 0x08000201:bv32
    jump entry
  go:
    call 0:bv32, {VENEER}:bv32, after
  after:
    ret
}}");
    assert_eq!(origin(&caller, Setup::default())?, None);
    let looping = "fn @veneer() -> () {
  entry:
    %0: bv32 = read_reg[1, bv32]
    %1: bv1 = trunc[bv1] %0
    br_if %1, out, again
  again:
    write_reg[1, bv32] 0x08000201:bv32
    jump entry
  out:
    indirect_jump 0:bv32, %0
}";
    assert!(Trampoline::recognize(&parse(looping)?, &AAPCS).is_none());
    Ok(())
}

/// Review regression: a host operation before an entry-block read replaces the entry
/// value, so the read is no parameter.
#[test]
fn a_host_operation_ends_entry_register_values() -> Result<(), String> {
    let caller = "fn @caller() -> () {
  entry:
    device_write[3, bv32] 1:bv32
    %v: bv32 = read_reg[1, bv32]
    write_mem[bv32, le, align=4] 0x03000024:bv32, %v
    ret
}";
    assert!(facts(caller, &[])?.parameter_stores.is_empty());
    let plain = caller.replace("    device_write[3, bv32] 1:bv32\n", "");
    assert_eq!(facts(&plain, &[])?.parameter_stores, [ParameterStore {
        site: Site::Inst(BlockId(0), 1), location: Location::cell(0x0300_0024, 4, false), register: RegId(1),
        extension: None, conditions: Conditions::default(),
    }]);
    Ok(())
}

/// Review regression: trampoline evaluations are memoized and stop at their budget.
#[test]
fn trampoline_evaluations_are_memoized_and_metered() -> Result<(), String> {
    let trampolines = BTreeMap::from([(veneer(), Trampoline::recognize(&parse(TRAMPOLINE)?, &AAPCS).ok_or("no trampoline")?)]);
    let evaluations = Evaluations::new(&trampolines, 2);
    for _ in 0..1000 {
        assert_eq!(evaluations.target(veneer(), 0x0800_0201), Some(thumb(0x0800_0200)));
    }
    assert_eq!(evaluations.target(veneer(), 0x0800_0301), Some(thumb(0x0800_0300)));
    assert_eq!(evaluations.target(veneer(), 0x0800_0401), None, "past the budget nothing decodes");
    assert_eq!(evaluations.counts(), (2, 1));
    Ok(())
}

/// A constant target, a writable field, and a forwarded parameter; code pointers
/// stored to memory and passed to a direct callee.
#[test]
fn constants_fields_parameters_stores_and_arguments() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %cb: bv32 = read_reg[2, bv32]
    write_reg[1, bv32] 0x08000301:bv32
    call 0:bv32, {VENEER}:bv32, field
  field:
    %f: bv32 = read_mem[bv32, le, align=4] 0x03000010:bv32
    write_reg[1, bv32] %f
    call 0:bv32, {VENEER}:bv32, store
  store:
    write_mem[bv32, le, align=4] 0x03000020:bv32, 0x08000401:bv32
    write_mem[bv32, le, align=4] 0x03000024:bv32, %cb
    write_reg[0, bv32] 0x08000501:bv32
    call 0:bv32, 0x08000600:bv32, done
  done:
    ret
}}");
    let found = facts(&caller, &[])?;
    let origins: Vec<_> = found.sites.iter().map(|s| s.origin.clone()).collect();
    assert_eq!(origins, [
        Some(Origin::Constant(thumb(0x0800_0300))),
        Some(Origin::Field(Location::cell(0x0300_0010, 4, false))),
    ]);
    assert_eq!(found.stores, [(Site::Inst(BlockId(2), 0), Location::cell(0x0300_0020, 4, false), 0x0800_0401)]);
    assert_eq!(found.parameter_stores, [ParameterStore {
        site: Site::Inst(BlockId(2), 1), location: Location::cell(0x0300_0024, 4, false), register: RegId(2),
        extension: None, conditions: Conditions::default(),
    }]);
    assert_eq!(found.arguments, [(Address { context: ARM, pc: 0x0800_0600 }, RegId(0), 0x0800_0501)]);
    // Values that decode to no known entry are not code pointers.
    let unknown = caller.replace("0x08000401:bv32", "0x08000403:bv32");
    assert!(facts(&unknown, &[])?.stores.is_empty());
    // Review regression: a value whose ABI decoding (Thumb 0x08000204) is no entry is
    // still kept when an entry starts at that PC in another mode (the ARM alias):
    // a consumer decodes it with its own transfer.
    let other_mode = caller.replace("0x08000401:bv32", "0x08000205:bv32");
    assert_eq!(facts(&other_mode, &[])?.stores, [(Site::Inst(BlockId(2), 0), Location::cell(0x0300_0020, 4, false), 0x0800_0205)]);
    Ok(())
}

/// Field matching respects the access size and the cells both sides may select.
#[test]
fn a_load_matches_stores_of_its_size_among_its_cells() {
    let load = Location { base: 0x100, stride: 8, count: None, bytes: 8, big_endian: false };
    assert!(load.may_load(&Location::cell(0x110, 8, false)));
    assert!(!load.may_load(&Location::cell(0x110, 4, false)), "a narrower store leaves bytes unseen");
    assert!(!load.may_load(&Location::cell(0x114, 8, false)));
    assert!(load.may_load(&Location { base: 0x108, stride: 8, count: Some(1), bytes: 8, big_endian: false }));
    // Review regressions: `slots[i]` with i in {0, 1} never reads `slots[2]`, and a
    // load of `slots[0]` reads what an indexed store may write there.
    let two = Location { base: 0x100, stride: 8, count: Some(2), bytes: 8, big_endian: false };
    assert!(!two.may_load(&Location::cell(0x110, 8, false)) && two.may_load(&Location::cell(0x108, 8, false)));
    let cell = Location::cell(0x100, 8, false);
    assert!(cell.may_load(&cell) && cell.may_load(&two));
    assert!(!cell.may_load(&Location { base: 0x108, stride: 8, count: None, bytes: 8, big_endian: false }));
    assert!(!two.may_load(&Location { base: 0x110, stride: 8, count: Some(3), bytes: 8, big_endian: false }));
    assert!(two.may_load(&Location { base: 0xf8, stride: 8, count: Some(2), bytes: 8, big_endian: false }));
    // Review regression: a big-endian load does not read a little-endian store's value.
    assert!(!cell.may_load(&Location::cell(0x100, 8, true)));
}

/// ADD4: a big-endian MIPS dispatch through a loaded O32 pointer. `jalr ra, t9` is a
/// computed call whose target is `t9` before its delay slot (which zeroes `t9`); the
/// loaded word reaches the target sign-extended by `lw` (an entry at `0xffffffff8...`)
/// or zero-extended by `lwu` (no entry), and the table words decode the same way.
#[test]
fn a_mips_jalr_dispatch_decodes_its_pre_delay_slot_loaded_target() -> Result<(), String> {
    use arch_common::{Lifter, Window};
    use arch_common::registers::mips::MIPS;
    use arch_common::abi::O32;
    use arch_mips::Vr4300;

    const ENTRY: u64 = 0xffff_ffff_8000_0400;
    const WORDS: u64 = 0xffff_ffff_8000_1028;
    let entries = [0xffff_ffff_8000_1000u64, 0xffff_ffff_8000_1100];
    let lifted = |load: u32| -> Result<Facts, String> {
        let code = [
            0x3084_0001, // andi a0, a0, 1
            0x0004_2080, // sll a0, a0, 2
            0x3c09_8000, // lui t1, 0x8000
            0x0124_4821, // addu t1, t1, a0
            load,        // lw / lwu t9, 0x1028(t1)
            0x0320_f809, // jalr ra, t9
            0x2419_0000, // addiu t9, zero, 0 (delay slot)
            0x03e0_0008, // jr ra
            0,
        ];
        let bytes: Vec<u8> = code.iter().flat_map(|w| w.to_be_bytes()).collect();
        let mut units = BTreeMap::new();
        let mut offset = 0;
        while offset < bytes.len() {
            let address = Address { context: MIPS, pc: ENTRY + offset as u64 };
            let unit = Vr4300.lift(Window { address, bytes: &bytes[offset..] })?;
            offset += unit.len;
            units.insert(address, unit);
        }
        let f = crate::view::link_calls(Address { context: MIPS, pc: ENTRY }, units, &O32)?;
        let calls = f.blocks.iter().filter(|b| matches!(b.term, Term::Call { .. })).count();
        assert_eq!(calls, 1, "jalr ra is a computed call: {f}");
        let table: Vec<u8> = [0x8000_1000u32, 0x8000_1100].iter().flat_map(|w| w.to_be_bytes()).collect();
        let ranges_storage = [(WORDS, table.as_slice())];
        let image = ReadOnlyImage::new(&ranges_storage)?;
        let ranges = analyze_verified_with_image(&f, Some(&image))?;
        let trampolines = BTreeMap::new();
        let trampolines = Evaluations::new(&trampolines, 1 << 10);
        let known = |a: Address| a.context == MIPS && entries.contains(&a.pc);
        let cx = Context { abi: &O32, image: Some(&image), entry: &known, entry_pc: &|pc| entries.contains(&pc), trampolines: &trampolines,
            frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None };
        Ok(collect(&f, &ranges, &cx))
    };
    let word = |signed: bool| Some(Extension { signed, from: Width::B32, to: Width::B64 });
    let signed = lifted(0x8d39_1028)?;
    let [site] = signed.sites.as_slice() else { return Err(format!("one site: {signed:?}")) };
    let Some(Origin::Table { location, targets, exhaustive: true }) = &site.origin else { return Err(format!("{site:?}")) };
    assert_eq!((location.base, location.count, location.bytes, location.big_endian), (WORDS, Some(2), 4, true));
    assert_eq!(targets.iter().map(|a| a.pc).collect::<Vec<_>>(), entries);
    assert_eq!((site.transfer, site.extension), (Some(Transfer::Context(MIPS)), word(true)));
    let unsigned = lifted(0x9d39_1028)?;
    let [site] = unsigned.sites.as_slice() else { return Err(format!("one site: {unsigned:?}")) };
    assert_eq!((site.origin.as_ref(), site.extension), (None, word(false)), "zero-extended words name no entry");
    Ok(())
}

#[test]
fn extensions_sign_or_zero_extend_their_low_bits() {
    let word = |signed| Extension { signed, from: Width::B32, to: Width::B64 };
    assert_eq!(word(true).apply(0x8000_1000), Some(0xffff_ffff_8000_1000));
    assert_eq!(word(true).apply(0x1234_7fff_ffff), Some(0x7fff_ffff));
    assert_eq!(word(false).apply(0xffff_ffff_8000_1000), Some(0x8000_1000));
    let byte = Extension { signed: true, from: Width::new(8).expect("byte"), to: Width::B32 };
    assert_eq!(byte.apply(0x80), Some(0xffff_ff80));
    assert_eq!(Extension { signed: false, from: Width::B64, to: Width::B32 }.apply(1), None);
}

/// Review regression: O32 normalizes a stored `0x80001000` to `0xffffffff80001000`, but
/// an `lwu` consumer zero-extends it; the raw store is kept when only the zero-extended
/// PC is an entry, for the consumer to validate with its own decoding.
#[test]
fn a_raw_store_is_kept_when_its_zero_extended_value_is_an_entry() -> Result<(), String> {
    use arch_common::abi::O32;
    let f = parse("fn @producer() -> () {
  entry:
    write_mem[bv32, be, align=4] 0x80200000:bv32, 0x80001000:bv32
    ret
}")?;
    let ranges = analyze_verified_with_image(&f, None)?;
    let trampolines = BTreeMap::new();
    let trampolines = Evaluations::new(&trampolines, 1 << 10);
    let stores = |entry: u64| {
        let known = |a: Address| a.pc == entry;
        let cx = Context {
            abi: &O32, image: None, entry: &known, entry_pc: &|pc| pc == entry,
            trampolines: &trampolines, frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None, indexed: &|_| None, constant: &|_| None,
            dispatch_loads: None,
        };
        collect(&f, &ranges, &cx).stores.len()
    };
    assert_eq!(stores(0x8000_1000), 1);
    assert_eq!(stores(0xffff_ffff_8000_1000), 1);
    assert_eq!(stores(0x8000_2000), 0);
    Ok(())
}

#[test]
fn narrow_store_survives_until_the_consumers_extension() -> Result<(), String> {
    let f = parse("fn @producer() -> () {
entry:
    write_mem[bv16, be, align=2] 4096:bv64, 0x8000:bv16
    ret
}")?;
    let ranges = analyze_verified_with_image(&f, None)?;
    let known_pc = |pc| pc == 0xffff_ffff_ffff_8000;
    let trampolines = BTreeMap::new();
    let eval = Evaluations::new(&trampolines, 8);
    let cx = Context { abi: &arch_common::abi::O32, image: None, entry: &|a| known_pc(a.pc), entry_pc: &known_pc,
        trampolines: &eval, frame: None, closed_writes: &BTreeMap::new(), returns: &|_| None, indexed: &|_| None, constant: &|_| None, dispatch_loads: None };
    assert_eq!(collect(&f, &ranges, &cx).stores, [(Site::Inst(BlockId(0), 0), Location::cell(4096, 2, true), 0x8000)]);
    Ok(())
}

#[test]
fn hoisted_got_candidate_needs_the_exact_external_binding_and_register_premise() -> Result<(),String> {
    let mut body = parse("fn @caller() -> () {
      entry:
        %word: bv64 = read_mem[bv64, le, align=8] 0x3000:bv64
        write_reg[3, bv64] %word
        jump invoke
      invoke:
        call 0:bv32, 0x1000:bv64, dispatch
      dispatch:
        %saved: bv64 = read_reg[3, bv64]
        call 0:bv32, %saved, done
      done: ret
    }")?;
    let target = Address { context:ContextId(0), pc:0x8000 };
    let bytes = target.pc.to_le_bytes();
    let spans = [(0x3000,bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?.track_folded_writes();
    let view = ir_passes::canonicalize(ir_passes::VerifiedBody::canonical(body, Default::default())?, &image)?;
    body = view.transformed.body.into_parts().0;
    let abi = &arch_common::abi::SYSV;
    let ranges = analyze_verified_with_image(&body,Some(&image))?;
    let frame = frame::recover(&body,abi)?;
    let empty = BTreeMap::new();
    let cx = Context {
        abi, image:Some(&image), entry:&|_| false, entry_pc:&|_| false, trampolines:&Evaluations::new(&empty,0),
        frame:Some(&frame), closed_writes:&BTreeMap::new(), returns:&|_| None, indexed:&|_| None,
        constant:&|_| None, dispatch_loads:None,
    };
    for imported in [None,Some(target),Some(Address {pc:target.pc+8,..target}),Some(Address {context:ContextId(1),..target})] {
        let imports = imported.map(|a| BTreeMap::from([(0x3000,a)]));
        let bindings = ImageBindings {elf_imports:imports.as_ref(),folded_writes:Some(&view.folded_writes),..Default::default()};
        let found = collect_initialized(&body,&ranges,&cx,None,&ReadOnlyImage::new(&[])?,bindings);
        let [site] = found.sites.as_slice() else { return Err("missing computed call".into()) };
        if imported == Some(target) {
            assert_eq!(site.origin,Some(Origin::Constant(target)));
            assert!(site.conditions.open_call_preservation);
        } else {
            assert!(!matches!(site.origin,Some(Origin::Constant(_))),"{site:?}");
        }
    }
    Ok(())
}

#[test]
fn elf_import_requires_an_unadjusted_bound_word_even_after_a_spill() -> Result<(), String> {
    let target = Address { context: ContextId(0), pc: 0x8000 };
    let adjacent = Address { pc: target.pc + 16, ..target };
    let imports = BTreeMap::from([(0x3000,target),(0x3008,adjacent)]);
    let bytes = [target.pc,adjacent.pc,target.pc].map(u64::to_le_bytes).concat();
    let spans = [(0x3000,bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?.track_folded_writes();
    let abi = &arch_common::abi::SYSV;
    for (payload,expected) in [("%word",Some(Origin::Constant(target))),("0x8000:bv64",None),("%adjusted",None),("%copy",None)] {
        let mut body = parse(&format!("fn @caller() -> () {{
          entry:
            %word: bv64 = read_mem[bv64, le, align=8] 0x3000:bv64
            %copy: bv64 = read_mem[bv64, le, align=8] 0x3010:bv64
            %adjusted: bv64 = add %word, 16:bv64
            %sp: bv64 = read_reg[4, bv64]
            %spill: bv64 = add %sp, 16:bv64
            write_mem[bv64, le, align=8] %spill, {payload}
            %saved: bv64 = read_mem[bv64, le, align=8] %spill
            call 0:bv32, %saved, done
          done: ret
        }}"))?;
        let view = ir_passes::canonicalize(ir_passes::VerifiedBody::canonical(body, Default::default())?, &image)?;
        body = view.transformed.body.into_parts().0;
        let ranges = analyze_verified_with_image(&body,Some(&image))?;
        let frame = frame::recover(&body,abi)?;
        let empty = BTreeMap::new();
        let cx = Context {
            abi, image:Some(&image), entry:&|_| false, entry_pc:&|_| false, trampolines:&Evaluations::new(&empty,0),
            frame:Some(&frame), closed_writes:&BTreeMap::new(), returns:&|_| None, indexed:&|_| None,
            constant:&|_| None, dispatch_loads:None,
        };
        let bindings = ImageBindings {elf_imports:Some(&imports),folded_writes:Some(&view.folded_writes),..Default::default()};
        let found = collect_initialized(&body,&ranges,&cx,None,&ReadOnlyImage::new(&[])?,bindings);
        let [site] = found.sites.as_slice() else { return Err("missing computed call".into()) };
        assert_eq!(site.origin,expected,"{payload}");
        if expected.is_some() { assert_eq!(site.conditions,Conditions {stack_frame:true,open_call_preservation:false}); }
    }
    Ok(())
}

#[test]
fn open_calls_corroborate_saved_base_at_a_join_and_on_a_backedge() -> Result<(), String> {
    let caller = format!("fn @caller(%skip: bv1, %again: bv1, %i: bv8) -> () {{
  entry:
    write_reg[5, bv32] 0x03000010:bv32
    br_if %skip, site, invokes
  invokes:
    call 0:bv32, 0x08000600:bv32, site
  site:
    %base: bv32 = read_reg[5, bv32]
    %idx: bv32 = zext[bv32] %i
    %off: bv32 = shl %idx, 2:bv32
    %addr: bv32 = add %base, %off
    %cb: bv32 = read_mem[bv32, le, align=4] %addr
    %low: bv32 = and %addr, 3:bv32
    %rot: bv32 = shl %low, 3:bv32
    %target: bv32 = ror %cb, %rot
    write_reg[1, bv32] %target
    call 0:bv32, {VENEER}:bv32, after
  after:
    br_if %again, site, done
  done:
    ret
}}");
    let found = facts(&caller, &[])?;
    let site = &found.sites[0];
    assert_eq!(site.origin, Some(Origin::Field(Location { base: 0x0300_0010, stride: 4, count: Some(256), bytes: 4, big_endian: false })));
    assert_eq!(site.conditions, Conditions { open_call_preservation: true, stack_frame: false });

    let killed = facts(&caller.replace("reg[5,", "reg[2,"), &[])?;
    assert_eq!(killed.sites[0].origin, None, "caller scratch registers do not survive open calls");
    let writes = BTreeMap::from([(Address { context: ARM, pc: 0x0800_0600 }, BTreeSet::from([RegId(5)]))]);
    let killed = facts_with(&caller, Setup { closed_writes: Some(&writes), ..Setup::default() })?;
    assert_eq!(killed.sites[0].origin, None, "an analyzed clobber defeats ABI fallback");
    Ok(())
}

#[test]
fn fallback_unclassified_phi_load_keeps_its_conversion_and_premise() -> Result<(), String> {
    let text = "fn @caller(%pick: bv1, %left: bv32, %right: bv32) -> () {
      entry:
        br_if %pick, merge(%left), merge(%right)
      merge(%address: bv32):
        %word: bv16 = read_mem[bv16, le, align=1] %address
        %target: bv32 = sext[bv32] %word
        write_reg[5, bv32] %target
        call 0:bv32, 0x08000600:bv32, dispatch
      dispatch:
        %saved: bv32 = read_reg[5, bv32]
        call 0:bv32, %saved, done
      done: ret
    }";
    let found = facts(text, &[])?;
    let [site] = found.sites.as_slice() else { return Err("expected one indirect site".into()); };
    assert!(site.origin.is_none());
    assert!(site.conditions.open_call_preservation);
    assert_eq!(site.extension.and_then(|conversion| conversion.apply(0x8000)), Some(0xffff8000));
    assert_eq!(found.callback_loads, [(site.block, Site::Inst(BlockId(1), 0), None)]);
    Ok(())
}

#[test]
fn a_stack_reloaded_parameter_table_is_not_a_direct_parameter() -> Result<(), String> {
    let text = "fn @dispatcher(%i: bv32) -> () {
  entry:
    %sp: bv64 = read_reg[29, bv64]
    %local: bv64 = add %sp, 0xffffffffffffffe0:bv64
    write_reg[29, bv64] %local
    %p: bv64 = read_reg[4, bv64]
    %p32: bv32 = trunc[bv32] %p
    write_mem[bv32, be, align=4] %sp, %p32
    jump body
  body:
    %base: bv32 = read_mem[bv32, be, align=4] %sp
    %scaled: bv32 = shl %i, 2:bv32
    %addr32: bv32 = add %base, %scaled
    %addr: bv64 = sext[bv64] %addr32
    %word: bv32 = read_mem[bv32, be, align=4] %addr
    %spill: bv64 = add %sp, 0xfffffffffffffffc:bv64
    write_mem[bv32, be, align=4] %spill, %word
    %again: bv32 = read_mem[bv32, be, align=4] %spill
    %target: bv64 = sext[bv64] %again
    call 0:bv32, %target, done
  done:
    ret
}";
    let analyze = |text| -> Result<Facts, String> {
        let f = parse(text)?;
        let frame = crate::frame::recover(&f, &arch_common::abi::O32)?;
        let ranges = analyze_verified_with_image(&f, None)?;
        let empty = BTreeMap::new();
        let trampolines = Evaluations::new(&empty, 0);
        let cx = Context { abi: &arch_common::abi::O32, frame: Some(&frame), closed_writes: &BTreeMap::new(), returns: &|_| None,
            image: None, entry: &|_| false, entry_pc: &|_| false, trampolines: &trampolines, indexed: &|_| None, constant: &|_| None, dispatch_loads: None };
        Ok(collect(&f, &ranges, &cx))
    };
    let found = analyze(text)?;
    let [site] = found.sites.as_slice() else { return Err(format!("one site: {found:?}")) };
    assert_eq!(site.origin, Some(Origin::ParameterTable(ParameterTable {
        register: RegId(4), offset: 0, stride: 4, arithmetic: AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 0 },
        access: Access { width: Width::B32, endian: Endian::Big, align: 4 }, address_width: Width::B64, bounds: None,
        base_extension: Some(Extension { from: Width::B32, to: Width::B32, signed: false }),
    })));
    assert_eq!(site.conditions, Conditions { open_call_preservation: false, stack_frame: true });

    let Some(Origin::ParameterTable(table)) = site.origin else { unreachable!() };
    let base = 0xffff_ffff_8000_3000;
    let bytes = [0x8010_0100u32, 0x8010_0200].map(u32::to_be_bytes).concat();
    let spans = [(base, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    assert_eq!(table.words(0x8000_3000, &image).collect::<Vec<_>>(),
        [(base, 0x8010_0100), (base + 4, 0x8010_0200)]);
    let bounded = ParameterTable { bounds: Some((1, 1)), ..table };
    assert_eq!(bounded.words(0x8000_3000, &image).collect::<Vec<_>>(), [(base + 4, 0x8010_0200)]);

    let wrong_order = text.replace("%again: bv32 = read_mem[bv32, be", "%again: bv32 = read_mem[bv32, le");
    assert_eq!(analyze(&wrong_order)?.sites[0].origin, None);
    let overlap = text.replace("    %again:", "    write_mem[bv8, be, align=1] %spill, 0:bv8\n    %again:");
    assert_eq!(analyze(&overlap)?.sites[0].origin, None);
    Ok(())
}

/// Round 17: a call through the word at a fixed offset of a pointer loaded
/// from an object is a dispatch slot; a read-only address stored through any
/// pointer is a table store, a writable one or a code pointer is not.
#[test]
fn a_slot_of_a_loaded_pointer_and_stored_readonly_tables() -> Result<(), String> {
    let caller = format!("fn @caller() -> () {{
  entry:
    %object: bv32 = read_reg[0, bv32]
    write_mem[bv32, le, align=4] %object, {TABLE}:bv32
    write_mem[bv32, le, align=4] %object, 0x03000100:bv32
    write_mem[bv32, le, align=4] %object, 0x08000201:bv32
    %table: bv32 = read_mem[bv32, le, align=4] %object
    %slot: bv32 = add %table, 4:bv32
    %target: bv32 = read_mem[bv32, le, align=4] %slot
    call 1:bv32, %target, after
  after:
    ret
}}");
    let found = facts(&caller, &[0x0800_0201, 0x0800_0301])?;
    assert_eq!(found.table_stores.iter().map(|&(_, table)| table).collect::<Vec<_>>(), [TABLE]);
    // The table went to `[object + 0]`, and the slot's pointer came from there.
    assert_eq!(found.table_store_offsets.iter().map(|&(_, k)| k).collect::<Vec<_>>(), [0]);
    let access = Access { width: Width::B32, endian: Endian::Little, align: 4 };
    assert_eq!(found.sites.iter().map(|s| s.origin.clone()).collect::<Vec<_>>(), [Some(Origin::Slot { offset: 4, access, vptr: Some(0), linked_table: None })]);
    // A secondary vptr: the table stored at `[object + 8]` and loaded from there.
    let secondary = caller.replace(&format!("write_mem[bv32, le, align=4] %object, {TABLE}:bv32"),
        &format!("%field: bv32 = add %object, 8:bv32\n    write_mem[bv32, le, align=4] %field, {TABLE}:bv32"))
        .replace("%table: bv32 = read_mem[bv32, le, align=4] %object", "%vfield: bv32 = add %object, 8:bv32\n    %table: bv32 = read_mem[bv32, le, align=4] %vfield");
    let found = facts(&secondary, &[0x0800_0201, 0x0800_0301])?;
    assert_eq!(found.table_store_offsets.iter().map(|&(_, k)| k).collect::<Vec<_>>(), [8]);
    assert_eq!(found.sites[0].origin, Some(Origin::Slot { offset: 4, access, vptr: Some(8), linked_table: None }));
    // A halfword at the slot, or a slot of an entry register rather than of a loaded pointer, is not one.
    let narrow = caller.replace("%target: bv32 = read_mem[bv32, le, align=4] %slot", "%half: bv16 = read_mem[bv16, le, align=2] %slot\n    %target: bv32 = zext[bv32] %half");
    assert_eq!(facts(&narrow, &[])?.sites[0].origin, None);
    let register = caller.replace("%slot: bv32 = add %table, 4:bv32", "%slot: bv32 = add %object, 4:bv32");
    assert_eq!(facts(&register, &[])?.sites[0].origin, None);
    Ok(())
}

/// Review regression: `base - k` and `base + (-k)` name one displacement at the
/// immediate's width, including its signed minimum. A stack-frame address names
/// no object `vptr` displacement; a dynamic `base + index` is the object itself.
#[test]
fn displacements_negate_and_sign_extend_and_reject_stack_bases() -> Result<(), String> {
    let f = parse("fn @shifted(%base: bv32, %idx: bv32) -> () {
  entry:
    %a: bv32 = sub %base, 0x80000000:bv32
    %b: bv32 = add %base, 0x80000000:bv32
    %c: bv32 = sub %base, 8:bv32
    %d: bv32 = add 0xfffffff8:bv32, %base
    %dyn_add: bv32 = add %base, %idx
    %sp: bv32 = read_reg[13, bv32]
    %sp_slot: bv32 = sub %sp, 16:bv32
    ret
}")?;
    let defs = definitions(&f);
    let at = |n: usize| displacement(&f, &defs, Some(AAPCS.stack_pointer), &Operand::Value(f.blocks[0].insts[n].results[0].id));
    assert_eq!((at(0), at(1)), (Some(-0x8000_0000), Some(-0x8000_0000)));
    assert_eq!((at(2), at(3)), (Some(-8), Some(-8)));
    assert_eq!(at(4), Some(0), "a dynamic sum is the object pointer itself");
    assert_eq!((at(5), at(6)), (None, None), "stack-derived addresses are not object displacements");
    Ok(())
}

#[test]
fn stack_frame_fat_pointers_and_virtual_tail_jumps_classify_cleanly() -> Result<(), String> {
    // Frame-pointer-relative vtable loads and stores (`[fp - 0x10]`) must not
    // masquerade as negative object `vptr` displacements, while a tail
    // `indirect_jump` that leaves SP and LR intact records a `tail_sites` slot.
    let text = format!("fn @caller() -> () {{
  entry:
    %sp: bv32 = read_reg[13, bv32]
    %lr: bv32 = read_reg[14, bv32]
    %lr_save: bv32 = sub %sp, 4:bv32
    write_mem[bv32, le, align=4] %lr_save, %lr
    %fp: bv32 = sub %sp, 8:bv32
    %slot_addr: bv32 = sub %fp, 16:bv32
    %frame: bv32 = sub %sp, 32:bv32
    write_reg[13, bv32] %frame
    write_mem[bv32, le, align=4] %slot_addr, {TABLE}:bv32
    %reloaded: bv32 = read_mem[bv32, le, align=4] %slot_addr
    %m: bv32 = add %reloaded, 12:bv32
    %target: bv32 = read_mem[bv32, le, align=4] %m
    call 1:bv32, %target, tail
  tail:
    %lr_restored: bv32 = read_mem[bv32, le, align=4] %lr_save
    write_reg[14, bv32] %lr_restored
    write_reg[13, bv32] %sp
    %obj: bv32 = read_reg[0, bv32]
    %vt: bv32 = read_mem[bv32, le, align=4] %obj
    %tslot: bv32 = add %vt, 4:bv32
    %ttarget: bv32 = read_mem[bv32, le, align=4] %tslot
    indirect_jump 1:bv32, %ttarget
}}");
    // Also test an address-taken local where `Trace::root` stops at `ReadMem(%slot_addr)`
    // rather than forwarding the single private store: `vptr` must be `None`, not `-24`.
    let escaped = text.replace(
        &format!("write_mem[bv32, le, align=4] %slot_addr, {TABLE}:bv32"),
        &format!("write_mem[bv32, le, align=4] %slot_addr, {TABLE}:bv32\n    write_reg[0, bv32] %slot_addr\n    call 1:bv32, 0x08000200:bv32, after_escape\n  after_escape:"),
    );
    let found = facts(&escaped, &[0x0800_0201, 0x0800_0301, 0x0800_0401, 0x0800_0501])?;
    assert_eq!(found.table_stores.len(), 1);
    assert!(found.table_store_offsets.is_empty(), "stack table store must not record a frame offset: {:?}", found.table_store_offsets);
    let access = Access { width: Width::B32, endian: Endian::Little, align: 4 };
    assert_eq!(found.sites[0].origin, Some(Origin::Slot { offset: 12, access, vptr: None, linked_table: None }));

    let tail_found = facts(&text, &[0x0800_0201, 0x0800_0301])?;
    assert_eq!(tail_found.tail_sites.len(), 1);
    assert_eq!(tail_found.tail_sites[0].origin, Some(Origin::Slot { offset: 4, access, vptr: Some(0), linked_table: None }));
    // Negative control: without restoring LR after the call, the indirect jump is not a tail call.
    let clobbered_lr = text.replace("    write_reg[14, bv32] %lr_restored\n", "");
    assert!(facts(&clobbered_lr, &[0x0800_0201, 0x0800_0301])?.tail_sites.is_empty());
    Ok(())
}
