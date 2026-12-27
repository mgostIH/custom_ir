use ir_core::{ast::ContextId, provenance::SourceInst, text::parse};

use super::*;

fn report<'a>(
    f: &'a Function,
    source: &'a Provenance,
    discovery: &'a Discovery,
    query: &'a Query,
    frame: FrameContract,
    memory: MemoryContract,
) -> Result<Report<'a>, String> {
    run(
        Body {
            entry: Address {
                context: ContextId(0),
                pc: 0x4000,
            },
            name: &f.name,
            function: f,
            source,
            discovery,
            lifter: &arch_x86::X86,
            abi: &arch_common::abi::SYSV,
            view: IrView::Canonical,
            frame,
            memory,
            image_contract: "synthetic",
            aligned_loads: false,
            non_ram: None,
        },
        query,
    )
}

fn locations(sites: &[Location]) -> Vec<&str> {
    sites.iter().map(|point| point.site.as_str()).collect()
}

#[test]
fn strictly_parse_selectors() -> Result<(), String> {
    for spec in [
        "return",
        "indirect",
        "indirect@0x12",
        "site:bb0:1",
        "site:bb0:term",
        "pc:0x12",
        "reg:rax",
        "store",
        "store@0x12",
        "val:%12",
    ] {
        Query::new(Direction::Backward, spec.into())?;
    }
    for spec in [
        "",
        "return ",
        "return@0x12",
        "pc:12",
        "pc:0x+1",
        "pc:0x",
        "indirect@0x12@0x13",
        "store@xyz",
        "site:b0:1",
        "site:bb+1:2",
        "site:bb2:TERM",
        "site:bb0:0:1",
        "site:bb4294967296:1",
        "val:%-1",
        "reg:",
        "reg:rax=0",
    ] {
        assert!(
            Query::new(Direction::Forward, spec.into()).is_err(),
            "{spec}"
        );
    }
    Ok(())
}

#[test]
fn backward_return_observes_reaching_writes_and_explicit_values() -> Result<(), String> {
    let result_reg = arch_common::abi::SYSV.results[0].0;
    let f = parse(&format!(
        "fn @result(%explicit:bv64) -> bv64 {{
        bb0:
          write_reg[{result_reg}, bv64] 0:bv64
          %cond:bv1 = ne %explicit, 0:bv64
          br_if %cond, bb1, bb2
        bb1:
          write_reg[{result_reg}, bv64] 1:bv64
          jump bb3
        bb2:
          write_reg[{result_reg}, bv64] 2:bv64
          jump bb3
        bb3:
          ret %explicit
    }}"
    ))?;
    let source = Provenance::new();
    let d = Discovery::default();
    for spec in ["return", "reg:rax"] {
        let query = Query::new(Direction::Backward, spec.into())?;
        let r = report(
            &f,
            &source,
            &d,
            &query,
            FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
        )?;
        let kept = locations(&r.retained_sites);
        assert!(
            kept.contains(&"bb0:term")
                && kept.contains(&"bb1:0")
                && kept.contains(&"bb2:0")
                && kept.contains(&"bb3:term"),
            "{kept:?}"
        );
        assert!(
            !kept.contains(&"bb0:0"),
            "overwritten write must not seed the slice: {kept:?}"
        );
        assert_eq!(r.params, BTreeSet::from([f.params[0].id]));
        assert_eq!(locations(&r.seed_sites), ["bb3:term"]);
    }
    Ok(())
}

#[test]
fn entry_register_flows_only_to_reads_that_can_observe_it() -> Result<(), String> {
    let reg = arch_common::abi::SYSV.args[0].0;
    let f = parse(&format!(
        "fn @entry() -> (bv64, bv64) {{
        bb0:
          %old:bv64 = read_reg[{reg}, bv64]
          write_reg[{reg}, bv64] 19:bv64
          %new:bv64 = read_reg[{reg}, bv64]
          ret %old, %new
    }}"
    ))?;
    let query = Query::new(Direction::Forward, "reg:rdi".into())?;
    let source = Provenance::new();
    let d = Discovery::default();
    let r = report(
        &f,
        &source,
        &d,
        &query,
        FrameContract::AbiPrivateLocals,
        MemoryContract::Normal,
    )?;
    assert_eq!(locations(&r.seed_sites), ["bb0:0"]);
    assert_eq!(locations(&r.retained_sites), ["bb0:0", "bb0:term"]);
    assert_eq!(r.input_regs[0].name, Some("rdi"));
    Ok(())
}

#[test]
fn opaque_and_weak_alias_dependencies_are_disclosed() -> Result<(), String> {
    let reg = arch_common::abi::SYSV.results[0].0;
    let f = parse(&format!(
        "fn @alias(%addr:bv64, %other:bv64) -> bv8 {{
        bb0:
          write_mem[bv8, le, align=1] %addr, 42:bv8
          write_reg[{reg}, bv64] 19:bv64
          call 0:bv32, 0x4000:bv64, bb1
        bb1:
          write_mem[bv8, le, align=1] %other, 20:bv8
          %v:bv8 = read_mem[bv8, le, align=1] %addr
          ret %v
    }}"
    ))?;
    let mut source = Provenance::new();
    let addr = Address {
        context: ContextId(0),
        pc: 0x4008,
    };
    source.insert(
        Site::Term(BlockId(0)),
        [SourceInst {
            address: addr,
            bytes: Box::new([0xab]),
        }]
        .into(),
    );
    let d = Discovery::default();
    let q = Query::new(Direction::Backward, "return".into())?;
    for (frame, memory, policy) in [
        (
            FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
            "plain_ram",
        ),
        (
            FrameContract::StrictFlatMemory,
            MemoryContract::Normal,
            "generic",
        ),
        (
            FrameContract::AbiPrivateLocals,
            MemoryContract::PreciseFaults,
            "generic",
        ),
    ] {
        let r = report(&f, &source, &d, &q, frame, memory)?;
        let kept = locations(&r.retained_sites);
        assert_eq!(r.memory_policy, policy);
        assert!(
            kept.contains(&"bb0:0") && kept.contains(&"bb0:1") && kept.contains(&"bb1:0"),
            "{kept:?}"
        );
        assert_eq!(locations(&r.opaque_sites), ["bb0:term"]);
        assert_eq!(r.opaque_sites[0].machine_pcs[0].pc, "0x4008");
        assert!(r.entry_memory && r.other_input_regs && r.entry_host_state);
    }
    let query = Query::new(Direction::Forward, "site:bb0:0".into())?;
    let r = report(
        &f,
        &source,
        &d,
        &query,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert_eq!(locations(&r.opaque_sites), ["bb0:term"]);
    assert!(r.entry_memory && r.other_input_regs && r.entry_host_state);
    Ok(())
}

#[test]
fn indirect_call_target_does_not_observe_unrelated_opaque_arguments() -> Result<(), String> {
    let reg = arch_common::abi::SYSV.args[0].0;
    let f = parse(&format!(
        "fn @dispatch(%idx:bv64, %unrelated:bv64) -> () {{
        bb0:
          %ok:bv1 = ult %idx, 4:bv64
          br_if %ok, bb1, bb2
        bb1:
          write_reg[{reg}, bv64] %unrelated
          %target:bv64 = add %idx, 0x4000:bv64
          call 0:bv32, %target, bb2
        bb2:
          ret
    }}"
    ))?;
    let mut source = Provenance::new();
    let at = Address {
        context: ContextId(0),
        pc: 0x4008,
    };
    source.insert(
        Site::Term(BlockId(1)),
        [SourceInst {
            address: at,
            bytes: Box::new([0xab]),
        }]
        .into(),
    );
    let q = Query::new(Direction::Backward, "indirect@0x4008".into())?;
    let d = Discovery::default();
    let r = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert_eq!(locations(&r.seed_sites), ["bb1:term"]);
    assert_eq!(
        locations(&r.retained_sites),
        ["bb0:0", "bb0:term", "bb1:1", "bb1:term"]
    );
    assert!(r.opaque_sites.is_empty());
    assert_eq!(r.params, BTreeSet::from([f.params[0].id]));
    Ok(())
}

#[test]
fn traps_and_ordered_input_expose_entry_host_state() -> Result<(), String> {
    let f = parse(
        "fn @trap() -> () {
        bb0:
          %v:bv64 = read_input[1, bv64]
          write_reg[0, bv64] %v
          trap_exit[unimplemented]
    }",
    )?;
    let d = Discovery::default();
    let source = Provenance::new();
    let q = Query::new(Direction::Backward, "site:bb0:term".into())?;
    let r = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert_eq!(locations(&r.opaque_sites), ["bb0:term"]);
    assert_eq!(locations(&r.input_reads), ["bb0:0"]);
    assert_eq!(locations(&r.retained_sites), ["bb0:0", "bb0:1", "bb0:term"]);
    assert!(r.entry_memory && r.other_input_regs && r.entry_host_state);
    Ok(())
}

#[test]
fn full_terminator_seeds_observe_edge_arguments_and_explain_missing_pcs() -> Result<(), String> {
    let f = parse(
        "fn @edge(%a:bv64) -> bv64 {
        bb0:
          %v:bv64 = add %a, 1:bv64
          jump bb1(%v)
        bb1(%arg:bv64):
          ret %arg
    }",
    )?;
    let at = Address {
        context: ContextId(0),
        pc: 0x4008,
    };
    let source = Provenance::from([(
        Site::Term(BlockId(0)),
        [SourceInst {
            address: at,
            bytes: Box::new([0xab]),
        }]
        .into(),
    )]);
    let d = Discovery::default();
    for spec in ["site:bb0:term", "pc:0x4008"] {
        let q = Query::new(Direction::Backward, spec.into())?;
        let r = report(
            &f,
            &source,
            &d,
            &q,
            FrameContract::AbiPrivateLocals,
            MemoryContract::Normal,
        )?;
        assert_eq!(locations(&r.retained_sites), ["bb0:0", "bb0:term"]);
        assert_eq!(r.pc_provenance_note.is_some(), spec.starts_with("pc:"));
    }
    let value = f.blocks[0].insts[0].results[0].id.0;
    let q = Query::new(Direction::Forward, format!("val:%{value}"))?;
    let forward = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::AbiPrivateLocals,
        MemoryContract::Normal,
    )?;
    assert_eq!(
        locations(&forward.retained_sites),
        ["bb0:0", "bb0:term", "bb1:term"]
    );
    let q = Query::new(Direction::Backward, "pc:0x4000".into())?;
    assert!(
        matches!(report(&f, &source, &d, &q, FrameContract::AbiPrivateLocals, MemoryContract::Normal),
        Err(message) if message.contains("PC provenance") && message.contains("4000")
            && message.contains("site:bbN:I") && message.contains("val:%N"))
    );
    Ok(())
}

#[test]
fn forward_bus_disclosure_needs_no_opaque_sites() -> Result<(), String> {
    let f = parse(
        "fn @load(%a:bv64) -> bv8 {
        bb0:
          %v:bv8 = read_mem[bv8, le, align=1] %a
          ret %v
    }",
    )?;
    let q = Query::new(Direction::Forward, "site:bb0:0".into())?;
    let d = Discovery::default();
    let source = Provenance::new();
    let r = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert!(r.opaque_sites.is_empty() && r.entry_memory && r.entry_host_state);
    Ok(())
}

#[test]
fn fixed_thumb_returns_seed_register_writes_and_disclose_link_bit() -> Result<(), String> {
    let f = parse(&format!(
        "fn @fixed() -> () {{
        bb0:
          write_reg[0, bv32] 7:bv32
          %lr:bv32 = read_reg[14, bv32]
          %pc:bv32 = and %lr, 0xfffffffe:bv32
          indirect_jump {}:bv32, %pc
    }}",
        arch_common::registers::gba::THUMB.0
    ))?;
    let d = Discovery::default();
    let source = Provenance::new();
    for spec in ["return", "reg:r0", "indirect"] {
        let q = Query::new(Direction::Backward, spec.into())?;
        let r = run(
            Body {
                entry: Address {
                    context: arch_common::registers::gba::THUMB,
                    pc: 0x4000,
                },
                name: &f.name,
                function: &f,
                source: &source,
                discovery: &d,
                lifter: &arch_gba::Gba,
                abi: &arch_common::abi::AAPCS,
                view: IrView::Canonical,
                frame: FrameContract::StrictFlatMemory,
                memory: MemoryContract::Normal,
                image_contract: "synthetic",
                aligned_loads: false,
                non_ram: None,
            },
            &q,
        )?;
        assert_eq!(r.fixed_return_link_bits, [(BlockId(0), true)]);
        assert_eq!(locations(&r.seed_sites), ["bb0:term"]);
        assert_eq!(
            locations(&r.retained_sites).contains(&"bb0:0"),
            spec != "indirect"
        );
    }
    Ok(())
}

#[test]
fn fixed_direct_jump_is_not_an_indirect_seed() -> Result<(), String> {
    let f = parse(
        "fn @direct() -> () {
        bb0:
          indirect_jump 0:bv32, 0x8000:bv64
    }",
    )?;
    let d = Discovery::default();
    let source = Provenance::new();
    let q = Query::new(Direction::Backward, "indirect".into())?;
    assert!(
        matches!(report(&f, &source, &d, &q, FrameContract::StrictFlatMemory, MemoryContract::Normal),
        Err(message) if message.contains("matches no sites"))
    );
    Ok(())
}

#[test]
fn dynamic_context_keeps_an_immediate_target_indirect() -> Result<(), String> {
    let f = parse(
        "fn @mode(%mode:bv32) -> () {
        bb0:
          indirect_jump %mode, 0x8000:bv64
    }",
    )?;
    let d = Discovery::default();
    let source = Provenance::new();
    let q = Query::new(Direction::Backward, "indirect".into())?;
    let r = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert_eq!(locations(&r.seed_sites), ["bb0:term"]);
    assert_eq!(r.params, BTreeSet::from([f.params[0].id]));
    Ok(())
}

#[test]
fn forward_terminator_discloses_memory_from_a_sibling_edge_operand() -> Result<(), String> {
    let f = parse(
        "fn @edge(%a:bv8, %address:bv64) -> bv8 {
        bb0:
          %loaded:bv8 = read_mem[bv8, le, align=1] %address
          jump bb1(%a, %loaded)
        bb1(%arg:bv8, %unused:bv8):
          ret %arg
    }",
    )?;
    let q = Query::new(Direction::Forward, format!("val:%{}", f.params[0].id.0))?;
    let d = Discovery::default();
    let source = Provenance::new();
    let r = report(
        &f,
        &source,
        &d,
        &q,
        FrameContract::StrictFlatMemory,
        MemoryContract::Normal,
    )?;
    assert!(r.entry_memory && r.entry_host_state);
    assert_eq!(locations(&r.retained_sites), ["bb0:term", "bb1:term"]);
    assert!(r.memory_reads.is_empty());
    Ok(())
}
