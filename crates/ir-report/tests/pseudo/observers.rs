#[test]
fn seeded_undefined_flag_lanes_require_acyclic_discharged_sinks() {
    let mut next = seeded_choices(0xc1f1_a65e);
    for sink in [
        "write_reg[19, bv1] %bit\nret",
        "write_reg[17, bv1] %bit\n%carry: bv1 = read_reg[17, bv1]\nwrite_reg[0, bv1] %carry\nret",
        "write_reg[0, bv1] %bit\nret",
        "%byte: bv8 = zext[bv8] %bit\nwrite_mem[bv8, le, align=1] %ptr, %byte\nret",
        "ret",
        "write_reg[19, bv1] %bit\nbr_if %cond, sink(%bit), exit\nexit: ret",
    ] {
        for _ in 0..5 {
            let hops = next() % 5 + 1;
            let mut source = format!("fn @lanes(%cond: bv1, %ptr: bv64) -> () {{
                entry:
                  %input: bv16 = read_input[0, bv16]
                  %lo: bv8 = trunc[bv8] %input
                  %other: bv1 = extract[{}, bv1] %input
                  br_if %cond, relay0(%lo), direct(%other)
                direct(%flag: bv1):
                  write_reg[22, bv1] %flag
                  ret\n", next() % 16);
            for n in 0..hops {
                writeln!(source, "relay{n}(%v{n}: bv8): jump relay{}(%v{n})", n + 1).unwrap();
            }
            writeln!(source, "relay{hops}(%v{hops}: bv8):
                %lane: bv1 = extract[{}, bv1] %v{hops}
                jump sink(%lane)
                sink(%bit: bv1): {sink}
            }}", next() % 8).unwrap();
            let fixture = Fixture::new(&source).source(inst(0, 0), ENTRY.pc, &[0x85, 0xc0]);
            let text = fixture.show(false);
            let discharged = sink == "write_reg[19, bv1] %bit\nret";
            assert_eq!(!text.contains("read_input[0, bv16]()"), discharged, "{source}\n{text}");
            assert!(fixture.show(true).contains("read_input[0, bv16];"));
        }
    }
    // Both arms have distinct incoming flag and data producers. Only
    // the data lane must survive, whichever position it occupies.
    for swap in [false, true] {
        let lanes = if swap { "%data: bv1, %flag: bv1" } else { "%flag: bv1, %data: bv1" };
        let mut source = String::from("fn @join(%cond: bv1) -> bv1 {\nentry: br_if %cond, left, right\n");
        for side in ["left", "right"] {
            let args = if swap { format!("%{side}d, %{side}f") } else { format!("%{side}f, %{side}d") };
            writeln!(source, "{side}:
                %{side}a: bv16 = read_input[0, bv16]
                %{side}f: bv1 = extract[{}, bv1] %{side}a
                %{side}b: bv16 = read_input[0, bv16]
                %{side}d: bv1 = trunc[bv1] %{side}b
                jump join({args})", next() % 16).unwrap();
        }
        writeln!(source, "join({lanes}): write_reg[19, bv1] %flag\nret %data\n}}").unwrap();
        let text = Fixture::new(&source)
            .source(inst(1, 0), 0x1010, &[0x85, 0xc0]).source(inst(1, 2), 0x1012, &[0x85, 0xd2])
            .source(inst(2, 0), 0x1020, &[0x85, 0xc9]).source(inst(2, 2), 0x1022, &[0x85, 0xdb])
            .show(false);
        assert_eq!(text.matches("read_input[0, bv16]()").count(), 2, "{text}");
        assert!(text.contains("@0x1012") && text.contains("@0x1022"), "{text}");
        assert!(!text.contains("@0x1010") && !text.contains("@0x1020"), "{text}");
    }
}

#[test]
fn seeded_fault_snapshots_keep_private_spills_and_only_observed_commits() {
    let x86 = Abi { program_counter: Some(RegId(16)), ..ABI };
    let mut next = seeded_choices(0xc2fa_0175);
    for (abi, saved, sp_name, pc_name, endian, return_setup, context) in [
        (&x86, 3, "rsp", "rip", "le",
            "%target: bv64 = read_mem[bv64, le, align=1] %sp\n%pop: bv64 = add %sp, 8:bv64", "0:bv32"),
        (&arch_common::abi::AAPCS, 4, "sp", "pc", "le",
            "%lr: bv32 = read_reg[14, bv32]
             %bit: bv1 = extract[0, bv1] %lr
             %ctx: bv32 = zext[bv32] %bit
             %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
             %target: bv32 = and %lr, %mask
             write_reg[20, bv1] %bit", "%ctx"),
        (&arch_common::abi::O32, 16, "$sp", "$pc", "be", "%target: bv64 = read_reg[31, bv64]", "0:bv32"),
    ] {
        let w = abi.pointer_width.bits();
        let sp = abi.stack_pointer.0;
        let pc = abi.program_counter.unwrap().0;
        let normal_sp = if pc_name == "rip" { "%pop" } else { "%sp" };
        for reason in ["4", "5", "fp_control_state"] {
            for callback in [true, false] {
                let fault_pc = 0x3000 + (next() % 256) * 4;
                let offset = 8 * (next() % 4 + 1);
                let trap = if callback { format!("trap[{reason}]") } else { String::new() };
                let source = format!("fn @guarded(%bad: bv1) -> () {{
                    entry:
                      %sp: bv{w} = read_reg[{sp}, bv{w}]
                      %saved: bv{w} = read_reg[{saved}, bv{w}]
                      %slot: bv{w} = sub %sp, {offset}:bv{w}
                      write_mem[bv{w}, {endian}, align=1] %slot, %saved
                      write_reg[{saved}, bv{w}] 7:bv{w}
                      write_reg[{sp}, bv{w}] %slot
                      br_if %bad, fault, done
                    fault:
                      write_reg[{sp}, bv{w}] 0x7ff0:bv{w}
                      write_reg[{pc}, bv{w}] {fault_pc}:bv{w}
                      {trap}
                      trap_exit[{reason}]
                    done:
                      %restored: bv{w} = read_mem[bv{w}, {endian}, align=1] %slot
                      write_reg[{saved}, bv{w}] %restored
                      {return_setup}
                      write_reg[{sp}, bv{w}] {normal_sp}
                      write_reg[{pc}, bv{w}] %target
                      indirect_jump {context}, %target
                }}");
                let fixture = Fixture::new(&source).pc(inst(0, 3), 0x1004);
                let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
                    (FrameContract::AbiPrivateLocals, abi));
                let spill = text.lines().find(|line| line.contains("@0x1004")).unwrap_or_default();
                assert!(spill.contains(" = ") && (spill.contains("local_") || spill.contains("*(")), "{text}");
                assert!(text.contains("return;") && text.contains(&format!("trap_exit[{reason}];")), "{text}");
                assert!(text.contains(&format!("{pc_name} = {fault_pc:#x};")), "{text}");
                assert_eq!(text.matches(&format!("{pc_name} = ")).count(), 1, "{text}");
                assert!(text.contains(&format!("{sp_name} = 0x7ff0;")), "{text}");
                assert_eq!(text.matches(&format!("{sp_name} = ")).count(), 2, "{text}");
                let displacement = if offset < 10 { offset.to_string() } else { format!("0x{offset:x}") };
                assert!(text.contains(&format!(" - {displacement})")) && !text.contains("t:bv1 = "), "{text}");
            }
        }
    }
    for observer in ["trap_exit[5]", "barrier[fence]\nret", "ret"] {
        let initial = 0x1000 + (next() % 256) * 4;
        let repeated = 0x2000 + (next() % 256) * 4;
        let text = Fixture::new(&format!("fn @join() -> () {{
            entry: write_reg[16, bv64] {initial}:bv64
              jump head
            head: %done: bv1 = read_input[1, bv1]
              br_if %done, exit, again
            again: write_reg[16, bv64] {repeated}:bv64
              jump head
            exit: {observer}
        }}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &x86));
        for pc in [initial, repeated] {
            assert_eq!(text.contains(&format!("rip = {pc:#x};")), observer != "ret", "{text}");
        }
    }
}

#[test]
fn only_reachable_inline_guards_observe_inherited_registers() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for (ptr, proved) in [("%sp", true), ("%ptr", false)] {
        let reason = if proved { 2 } else { 5 };
        let text = Fixture::new(&format!("fn @guarded(%ptr: bv64) -> () {{
            entry:
              write_reg[16, bv64] 0x1234:bv64
              write_reg[1, bv64] 0x5678:bv64
              write_reg[19, bv1] 1:bv1
              %sp: bv64 = read_reg[4, bv64]
              %slot: bv64 = sub {ptr}, 24:bv64
              %low: bv4 = extract[0, bv4] %slot
              %aligned: bv1 = eq %low, 0:bv4
              br_if %aligned, store, bad
            bad: trap_exit[{reason}]
            store: write_mem[bv32, le, align=1] %slot, 0:bv32
              ret
        }}")).render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert!(text.contains(if proved { "proved: 16B stack alignment" } else { "trap[5] (exits)" }), "{text}");
        for write in ["rip = 0x1234;", "rcx = 0x5678;", "af = 0x1;"] {
            assert_eq!(text.contains(write), !proved, "{text}");
        }
    }
}

#[test]
fn normal_return_mechanics_respect_caller_pc_and_mode_reads() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let snapshot = graph_index(&abi, vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = address(0x3000).into();
        fixture.edit_joined().calls = vec![ir_index::CallEdge {
            target: CALLEE.into(), source: address(0x3000).into(), kind: ir_index::EdgeKind::Direct,
            reads: Some(vec![16]), location: None, args: vec![],
        }];
        fixture
    }], true);
    for read in [true, false] {
        let mut f = Fixture::new(&format!("fn @caller() -> () {{
            entry: call 0:bv32, 0x2000:bv64, next
            next: {}
              ret
        }}", if read { "%pc: bv64 = read_reg[16, bv64]\nwrite_reg[0, bv64] %pc" } else { "" }));
        f.functions.insert(CALLEE, parse("fn @callee() -> () {
            entry: barrier[fence]
              write_reg[16, bv64] 0x1234:bv64
              ret
        }").unwrap());
        for index in [None, Some(&snapshot)] {
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, index,
                (FrameContract::AbiPrivateLocals, &abi));
            assert_eq!(text.contains("rip = 0x1234;"), read || index.is_some(), "{text}");
        }

        for equivalent in [true, false] {
            let mut f = Fixture::new(&format!("fn @caller() -> () {{
                entry: call 0:bv32, 0x2000:bv32, next
                next: {}
                  ret
            }}", if read { "%mode: bv1 = read_reg[20, bv1]\n%pc: bv32 = read_reg[15, bv32]
                %v: bv32 = select %mode, %pc, 0:bv32\nwrite_reg[0, bv32] %v" } else { "" }));
            f.functions.insert(CALLEE, parse(&format!("fn @callee(%bad: bv1) -> () {{
                entry: br_if %bad, fault, done
                fault: trap_exit[4]
                done: %lr: bv32 = read_reg[14, bv32]
                  %bit: bv1 = extract[0, bv1] %lr
                  %ctx: bv32 = zext[bv32] %bit
                  %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                  %target: bv32 = and %lr, %mask
                  write_reg[20, bv1] {}
                  write_reg[15, bv32] {}
                  indirect_jump %ctx, %target
            }}", if equivalent { "%bit" } else { "0:bv1" }, if equivalent { "%target" } else { "7:bv32" })).unwrap());
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
                (FrameContract::AbiPrivateLocals, &arch_common::abi::AAPCS));
            for write in ["t = ", "pc = "] {
                assert_eq!(text.contains(write), read || !equivalent, "{text}");
            }
        }
    }
}

#[test]
fn rip_return_demand_reaches_producers_before_tail_and_opaque_jumps() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    let index = observer_index(vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().indirect_sites = Some(vec![
        observer_site(ENTRY.pc, SiteKind::IndirectJump, &[address(0x3000)]),
    ]);
        fixture
    }]);
    for (exit, reader, event) in [
        ("indirect_jump 0:bv32, 0x3000:bv64", Some(true), "barrier[fence]"),
        ("indirect_jump 0:bv32, %opaque", None, "barrier[fence]"),
        ("indirect_jump 0:bv32, %opaque", None, ""),
        (TAIL_DISPATCH, Some(true), ""), (TAIL_DISPATCH, Some(false), ""),
    ] {
        for overwrite in [false, true] {
            let mut f = Fixture::new(&format!("fn @caller(%opaque: bv64) -> () {{
                entry:
                  %sp: bv64 = read_reg[4, bv64]
                  %saved: bv64 = read_reg[3, bv64]
                  %call_sp: bv64 = sub %sp, 40:bv64
                  write_reg[4, bv64] %call_sp
                  call 0:bv32, 0x2000:bv64, next
                next:
                  write_reg[4, bv64] %sp
                  write_reg[3, bv64] %saved
                  {}
                  {exit}
            }}", if overwrite { "write_reg[16, bv64] 0x5678:bv64" } else { "" })).pc(term(1), ENTRY.pc);
            f.functions.insert(CALLEE, parse(&format!("fn @producer() -> () {{
                entry: {event}
                  write_reg[16, bv64] 0x1234:bv64
                  ret
            }}")).unwrap());
            if let Some(reads) = reader {
                f.functions.insert(address(0x3000), parse(if reads {
                    "fn @reader() -> bv64 { entry: %pc: bv64 = read_reg[16, bv64]\nret %pc }"
                } else { "fn @quiet() -> () { entry: ret }" }).unwrap());
            }
            let snapshot = (exit == TAIL_DISPATCH).then_some(&index);
            let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                (FrameContract::AbiPrivateLocals, &abi));
            if snapshot.is_some() { assert!(text.contains("return tail_call "), "{text}"); }
            if reader.is_none() { assert!(text.contains("jump_indirect("), "{text}"); }
            let observed = reader.unwrap_or(true);
            assert_eq!(text.contains("rip = 0x1234;"), observed && !overwrite, "{text}");
            // A tail can print the replacement as an argument assignment.
            let replacement = text.contains("rip = 0x5678;") || text.contains("rip = 0x5678:bv64");
            assert_eq!(replacement, observed && overwrite, "{text}");
        }
    }
}

#[test]
fn resident_jump_wrappers_forward_rip_reads_until_overwritten() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for overwrite in [false, true] {
        let mut f = Fixture::new("fn @caller() -> () {
            entry: write_reg[16, bv64] 0x1234:bv64
              call 0:bv32, 0x2000:bv64, done
            done: ret
        }");
        f.functions.insert(CALLEE, parse(&format!("fn @wrapper() -> () {{
            entry: {}
              indirect_jump 0:bv32, 0x3000:bv64
        }}", if overwrite { "write_reg[16, bv64] 0x5678:bv64" } else { "" })).unwrap());
        f.functions.insert(address(0x3000), parse("fn @reader() -> bv64 {
            entry: %pc: bv64 = read_reg[16, bv64]
              ret %pc
        }").unwrap());
        let text = f.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        assert_eq!(text.contains("rip = 0x1234;"), !overwrite, "{text}");
        assert_eq!(text.contains("rip = 0x5678;"), overwrite, "{text}");
    }
}

#[test]
fn rip_demand_flows_back_across_edges_and_stops_at_overwrites() {
    let abi = Abi { program_counter: Some(RegId(16)), ..ABI };
    for observer in ["trap_exit[5]", "trap[unimplemented]\ntrap_exit[unimplemented]",
        "%p: bv64 = read_reg[16, bv64]\nwrite_reg[0, bv64] %p\nret", "barrier[fence]\nret"] {
        let fixture = Fixture::new(&format!("fn @reaching(%bad: bv1) -> () {{
            entry:
              write_reg[16, bv64] 0x1200:bv64
              write_reg[16, bv64] 0x1204:bv64
              jump check
            check:
              br_if %bad, observe, normal
            observe:
              {observer}
            normal:
              write_reg[16, bv64] 0x1208:bv64
              ret
        }}"));
        let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, None,
            (FrameContract::AbiPrivateLocals, &abi));
        if observer.starts_with("trap[unimplemented]") {
            // Local unmodeled instructions force verbatim L1 even in compact mode.
            assert_eq!(text.matches("write_reg[rip, bv64]").count(), 3, "{text}");
        } else {
            assert!(text.contains("rip = 0x1204;"), "{text}");
            assert!(!text.contains("0x1200:bv64") && !text.contains("0x1208:bv64"), "{text}");
        }
    }
}

#[test]
fn seeded_call_graph_observations_across_views_and_abis() {
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum EdgeKind { Direct, Computed, Trampoline, Tail }
    #[derive(Clone, Copy, PartialEq, Debug)]
    enum Event { Quiet, Barrier, Read, Continuation, Produced, Failed, Unknown }
    use EdgeKind::*;
    use Event::*;
    let mut next = seeded_choices(0x41c0_ffee);
    for abi in [&ABI, &arch_common::abi::AAPCS, &arch_common::abi::O32] {
        let w = abi.pointer_width.bits();
        for edge in [Direct, Computed, Trampoline, Tail] {
            for event in [Quiet, Barrier, Read, Continuation, Produced, Failed, Unknown] {
                if edge == Tail && matches!(event, Continuation | Produced) { continue; }
                if event == Produced && !abi.open_call_flags.is_empty() { continue; }
                // Vary the length and resident prefix of a chain. A known
                // callee may itself jump back into a resident observer.
                for resident in [false, true] {
                    if resident && event == Failed { continue; } // A failed lift has no resident body.
                    // Force a snapshot-only wrapper between an O32 caller
                    // and a resident producer; the caller never writes a1.
                    if event == Produced && !resident { continue; }
                    let wraps = if event == Produced { 1 } else { usize::from(next() as u8 % 3) };
                    let leaf = address(CALLEE.pc + wraps as u64 * 0x100);
                    let flag = match fixture_isa(abi) {
                        "x86" => Some([17, 18, 19, 20, 21, 22][next() as usize % 6]),
                        "gba" => Some(16 + (next() % 4) as u16),
                        _ => None,
                    };
                    // O32 has no arithmetic flag bank. Exercise the live a1 lane.
                    let lane = flag.unwrap_or(5);
                    let width = if flag.is_some() { 1 } else { w };
                    let constant = if flag.is_some() { 1 } else { 0x5a };
                    let write = format!("write_reg[{lane}, bv{width}] {constant}:bv{width}");
                    let read = format!("%f: bv{width} = read_reg[{lane}, bv{width}]\nret %f");
                    let transfer = match edge {
                        Direct => format!("call 0:bv32, 0x2000:bv{w}, done"),
                        Computed => "call 0:bv32, %target, done".into(),
                        Trampoline => format!("call 0:bv32, 0x4000:bv{w}, done"),
                        Tail => {
                            let endian = if abi.name == "o32" { "be" } else { "le" };
                            format!("%this: bv{w} = read_reg[{}, bv{w}]
                                %table: bv{w} = read_mem[bv{w}, {endian}, align=1] %this
                                %slot: bv{w} = add %table, 16:bv{w}
                                %method: bv{w} = read_mem[bv{w}, {endian}, align=1] %slot
                                indirect_jump 0:bv32, %method", abi.args[0].0)
                        }
                    };
                    let live = matches!(event, Continuation | Produced);
                    let result = if live { format!("bv{width}") } else { "()".into() };
                    let after = if edge == Tail { String::new() } else {
                        format!("done: {}", if live { &read } else { "ret" })
                    };
                    let setup = if event == Produced { "" } else { &write };
                    let mut fixture = Fixture::new(&format!("fn @root(%target: bv{w}) -> {result} {{
                        entry: {setup}\n{transfer}\n{after}
                    }}")).pc(term(0), ENTRY.pc);
                    let mut rows = vec![{
                        let mut fixture = PublishedSummary::fixture();
                        fixture.edit_identity().entry = ENTRY.into();
                        fixture.edit_joined().indirect_sites = (edge != Direct).then(|| {
                            let kind = match edge {
                                Trampoline => SiteKind::TrampolineCall,
                                Tail => SiteKind::IndirectJump,
                                Computed => SiteKind::ComputedCall,
                                Direct => unreachable!(),
                            };
                            vec![observer_site(ENTRY.pc, kind, &[CALLEE])]
                        });
                        fixture
                    }];
                    let mut all_resident = resident;
                    for i in 0..wraps {
                        let at = address(CALLEE.pc + i as u64 * 0x100);
                        let child = address(at.pc + 0x100);
                        if event != Produced && next() & 1 == 0 {
                            fixture.functions.insert(at, parse(&format!("fn @wrapper{i}() -> () {{
                                entry: call 0:bv32, {:#x}:bv{w}, next\nnext: ret
                            }}", child.pc)).unwrap());
                        } else {
                            all_resident = false;
                            rows.push({
                                let mut fixture = PublishedSummary::fixture();
                                fixture.edit_identity().entry = at.into();
                                fixture.edit_identity().name = format!("wrapper{i}");
                                fixture.edit_joined().calls = vec![ir_index::CallEdge { kind: ir_index::EdgeKind::Direct, ..joined_edge(at.pc, child.into()) }];
                                fixture
                            });
                        }
                    }
                    let reads_flag = event == Read;
                    if resident {
                        let ty = format!("bv{width}");
                        let produced = format!("{write}\nret");
                        let (body, result) = match event {
                            Produced => (produced.as_str(), "()"),
                            Barrier => ("barrier[fence]\nret", "()"),
                            Read => (read.as_str(), ty.as_str()),
                            Unknown => ("trap_exit[unimplemented]", "()"),
                            Quiet | Continuation => ("ret", "()"),
                            Failed => unreachable!(),
                        };
                        fixture.functions.insert(leaf, parse(&format!("fn @leaf() -> {result} {{ entry: {body} }}")).unwrap());
                    } else {
                        let inputs: Vec<_> = reads_flag.then_some(lane).into_iter().collect();
                        rows.push({
                            let mut fixture = PublishedSummary::fixture();
                            fixture.edit_identity().entry = leaf.into();
                            fixture.edit_identity().name = "leaf".into();
                            fixture.edit_local().inputs = inputs.clone();
                            fixture.edit_local().direct_inputs = inputs;
                            fixture.edit_local().unmodeled = event == Unknown;
                            fixture.edit_local().unmodeled_here = event == Unknown;
                            fixture.edit_machine().effects = ir_index::EffectFlags {
                                barrier: event == Barrier, host_observer: event == Unknown, unknown_call: event == Unknown,
                                ..Default::default()
                            };
                            if let Some(error) = (event == Failed).then(|| "lift failed".into()) { fixture.fixture_failure(error); }
                            fixture
                        });
                    }
                    let matched = graph_index(abi, rows.clone(), true);
                    let mismatched = graph_index(abi, rows, false);
                    for view in fixture_views(abi) {
                        fixture.prepare_view(abi, view);
                        for (snapshot, compatible) in [(None, false), (Some(&matched), true), (Some(&mismatched), false)] {
                            let text = fixture.render_abi(&PseudoOptions::default(), MemoryContract::Normal, None, snapshot,
                                (FrameContract::AbiPrivateLocals, abi));
                            let root = text.split_once("fn root(").unwrap().1.split("\n}").next().unwrap();
                            let reaches = snapshot.is_some() || all_resident && edge == Direct;
                            let host = event == Barrier && reaches;
                            let case = format_args!("{edge:?}/{event:?} resident={resident} wraps={wraps} compatible={compatible}\n{text}");
                            assert_eq!(root.contains("tail_call "), edge == Tail, "{case}");
                            assert_eq!(root.contains("host observes state"), host, "{case}");
                            if flag.is_some() {
                                let failed = event == Failed && !resident && snapshot.is_some() && compatible && view == IrView::Canonical;
                                assert_eq!(root.contains(" = 0x1;") || root.contains(" = 0x1:bv1"), host || live || reads_flag && reaches || failed, "{case}");
                            } else {
                                assert!(!text.contains("arithmetic flags"), "{case}");
                                if event == Produced {
                                    let leaf = text.split_once("fn leaf(").unwrap().1.split("\n}").next().unwrap();
                                    assert_eq!(leaf.contains("$a1 = 0x5a;"), reaches, "{case}");
                                    assert!(root.contains("return ($a1);"), "{case}");
                                } else if live || reads_flag && reaches {
                                    assert!(root.contains("0x5a"), "{case}");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
