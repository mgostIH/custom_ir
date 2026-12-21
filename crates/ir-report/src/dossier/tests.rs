use super::*;
use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_analysis::value::{SatSample, SatStatus};
use ir_core::{ast::{Bits, BlockId, Operand, Width}, provenance::SourceInst, text::parse};

const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0000 };
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn emit(input: &Input<'_>) -> TestResult<Vec<Value>> {
    let mut first = Vec::new();
    let mut second = Vec::new();
    write(&mut first, input)?;
    write(&mut second, input)?;
    assert_eq!(first, second);
    assert!(first.ends_with(b"\n"));
    Ok(std::str::from_utf8(&first)?.lines().map(serde_json::from_str).collect::<Result<_, _>>()?)
}

fn rows<'a>(rows: &'a [Value], kind: &'a str) -> impl Iterator<Item = &'a Value> {
    rows.iter().filter(move |row| row["kind"] == kind)
}

fn make_input<'a>(discovery: &'a Discovery, analysis: &'a Analysis, abi: &'a Abi<'a>) -> Input<'a> {
    Input {
        module: "fixture\n\"dossier\"",
        isa: "fixture",
        abi_name: "fixture ABI",
        abi,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline", digest: None, mappings: &[], readonly: &[] },
        discovery,
        view: IrView::Canonical,
        functions: discovery,
        provenance: discovery,
        analysis,
        memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals,
        limits: Limits::default(),
        supplements: Supplements::default(),
    }
}

#[test]
fn transfer_rows_distinguish_window_view_and_witness() -> TestResult {
    let at = |offset| Address { pc: ENTRY.pc + offset, ..ENTRY };
    let mut observed = ir_analysis::discover::ObservedTargets::default();
    observed.insert(at(4), at(0x18), ObservedTargetKind::SameFunction);
    observed.insert(at(4), at(0x20), ObservedTargetKind::ExternalEntry);
    let discovery = ir_analysis::discover::discover_with_observed(
        &[ENTRY], &AAPCS, &[], Limits::default(), |address| {
            let bytes: &[u8] = match address.pc - ENTRY.pc {
                0 => &[0x00, 0xf0, 0x10, 0xf8], // paired BL to +0x24; witness is its second half
                4 => &[0x00, 0x47], // bx r0
                0x18 | 0x20 => &[0x70, 0x47], // bx lr
                _ => return Ok(None),
            };
            Gba.lift(Window { address, bytes }).map(Some)
        }, None, &observed,
    )?;
    let mut optimized: BTreeMap<_, _> = discovery.bodies.iter().map(|(&a, b)| (a, b.function().clone())).collect();
    let mut provenance = BTreeMap::new();
    for (&function, body) in &mut optimized {
        // The analyzed view deliberately makes no guest-source claims.
        let input = ir_passes::VerifiedBody::canonical(body.clone(), Provenance::new())?;
        let (function_body, source) = ir_analysis::value::optimize_with_fact_sources(input)?.body.into_parts();
        *body = function_body;
        provenance.insert(function, source);
    }
    let analysis = ir_analysis::analyze_with_provenance(&optimized, &AAPCS, &provenance)?;
    let focus = [Focus {
        function: ENTRY, seed: Site::Term(BlockId(0)), direction: SliceDirection::Backward,
        policy: MemoryPolicy::Generic, label: "presented call site",
    }];
    let input = Input {
        view: IrView::FactGuided,
        functions: &optimized,
        provenance: &provenance,
        supplements: Supplements { focus: &focus, ..Supplements::default() },
        ..make_input(&discovery, &analysis, &AAPCS)
    };
    let all = emit(&input)?;
    assert_eq!(all[0]["format"], FORMAT);
    assert_eq!(all[0]["analyzed_ir"], "fact_guided_l1");
    assert_eq!(all[0]["module"], "fixture\n\"dossier\"");
    let direct = rows(&all, "edge").find(|row| row["evidence"] == "direct").ok_or("missing direct call")?;
    assert_eq!(direct["transfer"], "call");
    assert_eq!(direct["target"], address(at(0x24)));
    assert_eq!(direct["target_is_discovered_function_entry"], false);
    assert_eq!(direct["window"], address(ENTRY));
    assert_eq!(direct["source"], address(at(2)));
    assert_eq!(direct["canonical_site"]["pcs"], json!([address(ENTRY), address(at(2))]));
    assert!(direct["witness"].is_null());
    let focus = rows(&all, "focus_slice").next().ok_or("missing focus")?;
    assert_eq!(focus["seed"]["site"], direct["canonical_site"]["site"]);
    assert!(focus["seed"]["pcs"].is_null(), "discovery PC must not fill a missing presented witness");
    let local = rows(&all, "edge").find(|row| row["target"] == address(at(0x18))).ok_or("missing local guard")?;
    assert_eq!(local["transfer"], "local_indirect_jump");
    assert_eq!(local["target_is_discovered_function_entry"], false);
    assert_eq!(local["window"], address(at(4)));
    assert_eq!(local["window_site"], site(Site::Term(BlockId(0))));
    assert_ne!(local["window_site"], local["canonical_site"]["site"]);
    assert_eq!(local["canonical_site"]["pcs"], json!([address(at(4))]));
    let external = rows(&all, "edge").find(|row| row["target"] == address(at(0x20))).ok_or("missing external witness")?;
    assert_eq!(external["transfer"], "observed_function_entry");
    assert_eq!(external["target_is_discovered_function_entry"], true);
    for (row, target) in [(local, at(0x18)), (external, at(0x20))] {
        assert_eq!(row["scope"], "one_witness");
        assert_eq!(row["certainty"], "observed");
        assert!(row["residual_exhaustive"].is_null());
        assert_eq!(row["witness"], json!({"source": address(at(4)), "target": address(target)}));
    }
    assert!(rows(&all, "diagnostic").any(|row| {
        row["source"] == address(at(4)) && row["code"] == "residual_indirect" && row["certainty"] == "unknown"
    }));
    let entry = rows(&all, "function").find(|row| row["function"] == address(ENTRY)).ok_or("missing entry")?;
    assert_eq!(entry["effects"]["unknown_call"], true);
    assert_eq!(entry["effects"]["device_read"], "unknown");
    assert_eq!(entry["effects"]["memory_read_coverage"], "unknown_additional");
    Ok(())
}

#[test]
fn resolution_proof_completeness_is_only_at_the_proposal_round() -> TestResult {
    let analysis = ir_analysis::analyze(&BTreeMap::new(), &AAPCS)?;
    let discovery = Discovery::default();
    let input = Input { view: IrView::FactGuided, ..make_input(&discovery, &analysis, &AAPCS) };
    for (kind, exhaustive) in [
        (EdgeEvidence::RomStatic { exhaustive: true }, true),
        (EdgeEvidence::SatExhaustive, true),
        (EdgeEvidence::ExternallyResolved { exhaustive: false }, false),
    ] {
        let mut bytes = Vec::new();
        write_edge(&mut bytes, &input, &DiscoveredEdge {
            function: ENTRY, source: ENTRY, window: ENTRY, site: Site::Term(BlockId(0)), analysis_site: None,
            target: Address { pc: ENTRY.pc + 4, ..ENTRY }, evidence: kind,
        })?;
        let row: Value = serde_json::from_slice(&bytes)?;
        assert_eq!(row["scope"], "resolver_round_residual");
        assert_eq!(row["residual_exhaustive"], exhaustive);
        assert_eq!(row["transfer"], "local_indirect_jump");
        assert!(row["canonical_site"].is_null());
        assert!(row["witness"].is_null());
    }
    Ok(())
}

#[test]
fn webs_relations_slices_and_sat_samples_keep_their_own_sites() -> TestResult {
    let mut discovery = Discovery::default();
    let f = parse("fn @scopes(%idx: bv32, %len: bv32, %value: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %value
            %reload: bv32 = read_mem[bv32, le, align=4] %slot
            %less: bv1 = slt %idx, %len
            br_if %less, small, large
        small:
            %scale: bv32 = mul %idx, 4:bv32
            %addr: bv32 = add 4096:bv32, %scale
            %result: bv32 = read_mem[bv32, le, align=4] %addr
            ret %result
        large:
            br_if 0:bv1, dead, done
        dead:
            ret %idx
        done:
            ret %reload
    }")?;
    let (idx, len) = (f.params[0].id, f.params[1].id);
    let store = Site::Inst(BlockId(0), 3);
    let reload = Site::Inst(BlockId(0), 4);
    let indexed = Site::Inst(BlockId(1), 2);
    let small_exit = Site::Term(BlockId(1));
    discovery.insert_standalone(ENTRY, f, [store, reload, indexed, small_exit].into_iter().enumerate().map(|(i, site)| {
        let address = Address { pc: ENTRY.pc + 2 * i as u64, ..ENTRY };
        (site, vec![SourceInst { address, bytes: Box::new([0, 0]) }].into())
    }).collect())?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let ranges = &analysis.ranges[&ENTRY];
    assert!(!ranges.reachable(BlockId(3)));
    let index = Operand::Value(idx);
    let baseline = ranges.operand(BlockId(1), &index);
    let unsupported = ranges.operand(BlockId(0), &Operand::Value(len));
    let sat = [
        SatSample {
            function: ENTRY, block: BlockId(1), operand: index,
            baseline, outer: baseline, status: SatStatus::Partial, calls: 65,
            stopped: Some("call limit".into()),
            projection_exact: true, witnesses: (0..65).collect(),
        },
        SatSample {
            function: ENTRY, block: BlockId(0), operand: Operand::Value(len),
            baseline: unsupported, outer: unsupported, status: SatStatus::NotProjected, calls: 0,
            stopped: Some("unsupported semantics in the slice".into()),
            projection_exact: false, witnesses: vec![],
        },
        SatSample {
            function: ENTRY, block: BlockId(3), operand: Operand::Imm(Bits::from_u64(Width::B32, 0)),
            baseline: None, outer: None, status: SatStatus::Unreachable, calls: 0,
            stopped: None,
            projection_exact: false, witnesses: vec![],
        },
        SatSample {
            function: ENTRY, block: BlockId(1), operand: Operand::Value(idx),
            baseline, outer: baseline, status: SatStatus::Complete, calls: 8,
            stopped: None,
            projection_exact: false, witnesses: vec![],
        },
    ];
    let focus = [
        Focus { function: ENTRY, seed: small_exit, direction: SliceDirection::Backward, policy: MemoryPolicy::Generic, label: "returned load" },
        Focus { function: ENTRY, seed: store, direction: SliceDirection::Forward, policy: MemoryPolicy::PlainRam { frame: Some(&analysis.frames[&ENTRY]) }, label: "spill consumers" },
    ];
    let input = Input { supplements: Supplements { sat: &sat, focus: &focus, ..Supplements::default() }, ..make_input(&discovery, &analysis, &AAPCS) };
    let all = emit(&input)?;
    let function = rows(&all, "function").next().ok_or("missing function")?;
    assert_eq!(function["l1_ops"]["canonical"], 9);
    assert!(function["l1_ops"]["guided"].is_null());
    assert_eq!(function["effects"]["register_coverage"], "complete_for_scope");
    assert_eq!(function["effects"]["device_read"], "absent_in_modeled_ir");
    let web = rows(&all, "stack_web").next().ok_or("missing web")?;
    assert_eq!(web["offset"], -16);
    assert_eq!(web["live_blocks"], json!([0]));
    assert_eq!(web["writes"], json!([analyzed_site(&input, ENTRY, store)]));
    assert_eq!(web["reads"], json!([analyzed_site(&input, ENTRY, reload)]));
    let relation = rows(&all, "relations").find(|row| row["witness_site"]["site"] == site(small_exit)).ok_or("missing small-arm comparison")?;
    assert_eq!(relation["witness_site"], analyzed_site(&input, ENTRY, small_exit));
    let comparison = json!({"lhs": idx.0, "rhs": len.0, "relation": "slt"});
    assert!(relation["comparisons"].as_array().ok_or("missing comparisons")?.contains(&comparison));
    assert!(rows(&all, "relations").all(|row| {
        row["witness_site"]["site"]["block"] == 1 || !row["comparisons"].as_array().is_some_and(|items| items.contains(&comparison))
    }));
    let samples: Vec<_> = rows(&all, "sat_sample").collect();
    assert_eq!(samples[0]["certainty"], "sound_outer_bounds");
    assert_eq!(samples[0]["queries"], 65);
    assert_eq!(samples[0]["stopped"], "call limit");
    assert_eq!(samples[0]["witnesses_omitted"], 1);
    assert_eq!(samples[0]["baseline"], samples[0]["outer"]);
    assert_eq!(samples[0]["witness_site"], relation["witness_site"]);
    assert_eq!(samples[0]["outer"]["signed_inclusive"], json!(["-2147483648", "2147483646"]));
    assert_eq!(samples[1]["status"], "not_projected");
    assert_eq!(samples[1]["stopped"], "unsupported semantics in the slice");
    assert_eq!(samples[1]["certainty"], "baseline_only");
    assert_eq!(samples[2]["status"], "unreachable");
    assert!(samples[2]["outer"].is_null());
    assert_ne!(samples[1]["certainty"], samples[2]["certainty"]);
    assert_eq!(samples[3]["certainty"], "optimal_for_projection");
    assert!(samples[3]["stopped"].is_null());
    assert_eq!(samples[3]["projection_exact"], false);
    assert_eq!(samples[3]["witnesses"], json!([]));
    let backward = rows(&all, "focus_slice").find(|row| row["direction"] == "backward").ok_or("missing backward slice")?;
    assert_eq!(backward["policy"], "generic_shared_bus");
    let forward = rows(&all, "focus_slice").find(|row| row["direction"] == "forward").ok_or("missing forward slice")?;
    assert_eq!(forward["policy_frame"], "abi_private_locals");
    for (slice, expected) in [(backward, indexed), (forward, reload)] {
        assert!(slice["dependence"]["sites"].as_array().ok_or("missing contributors")?.iter().any(|entry| {
            entry["memory_read"] == true && entry["witness_site"] == analyzed_site(&input, ENTRY, expected)
        }));
    }
    Ok(())
}

#[test]
fn o32_effects_keep_the_word_modulus_and_outer_displacement() -> TestResult {
    let mut discovery = Discovery::default();
    let entry = Address { context: MIPS, pc: 0xffff_ffff_8000_1000 };
    discovery.insert_standalone(entry, parse("fn @o32() -> () {
        entry:
            %base: bv64 = read_reg[4, bv64]
            %word: bv32 = trunc[bv32] %base
            %sum: bv32 = add %word, 12:bv32
            %extend: bv64 = sext[bv64] %sum
            %addr: bv64 = add %extend, 4:bv64
            %load: bv32 = read_mem[bv32, be, align=4] %addr
            ret
    }")?, Default::default())?;
    let bytes = [0; 4];
    let readonly = [(entry.pc, bytes.as_slice())];
    let analysis = ir_analysis::analyze_with_readonly(
        &discovery, &O32, 100_000, &discovery, FrameContract::default(), &readonly,
    )?;
    let input = Input {
        isa: "mips",
        abi_name: "O32",
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline O32", digest: Some("fixture"), mappings: &[ImageMapping { guest: entry, file_offset: 0x1000, len: 4 }], readonly: &readonly },
        memory: MemoryContract::PreciseFaults,
        ..make_input(&discovery, &analysis, &O32)
    };
    let reg_input = Input {
        supplements: Supplements { reg_names: Some(&|reg| arch_mips::Vr4300.register(reg).map(|d| d.name)), ..Default::default() },
        ..input
    };
    assert!(query_focus(&reg_input, &[entry], "reg:$f31")?.is_empty());
    assert_eq!(query_focus(&reg_input, &[entry], "reg:$a0")?.len(), 1);
    assert!(query_focus(&reg_input, &[entry], "reg:$f32").is_err());
    let all = emit(&reg_input)?;
    let header = &all[0];
    assert_eq!(header["image"]["mappings"][0]["guest_start"], address(entry));
    assert_eq!(header["image"]["readonly_ranges"][0]["end_exclusive"], "0xffffffff80001004");
    assert_eq!(header["abi"]["pointer_displacement"], json!({"kind":"sign_extended","word_bits":32}));
    assert_eq!(header["abi"]["argument_bank_layout"], "leading_fp_prefix");
    assert_eq!(header["abi"]["fp_result_regs"], json!([35, 37]));
    assert_eq!(header["contracts"]["memory_fault_register_snapshot"], true);
    let effect = rows(&all, "memory_effect").next().ok_or("missing O32 region")?;
    assert_eq!(effect["access"], "read");
    let region = &effect["region"];
    assert_eq!(region["base"], json!({"kind":"entry_register","reg":4}));
    assert_eq!(region["byte_offset"], 12);
    assert_eq!(region["arithmetic"], json!({"kind":"sign_extended_word_modulo","word_bits":32,"outer_byte_offset":4,"outer_modulus_bits":64}));
    Ok(())
}

#[test]
fn rendered_call_entry_reads_use_the_selected_fault_register_contract() -> TestResult {
    let callee = Address { pc: 0x0800_0100, ..ENTRY };
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @caller() -> bv32 {
        entry: call 1:bv32, 0x08000100:bv32, done
        done: %v: bv32 = read_reg[1, bv32]
            ret %v
    }")?, Default::default())?;
    discovery.insert_standalone(callee, parse("fn @callee() -> () {
        entry: %v: bv32 = read_mem[bv32, le, align=4] 4096:bv32
            write_reg[1, bv32] %v
            ret
    }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let mut input = make_input(&discovery, &analysis, &AAPCS);
    for (memory, reads) in [(MemoryContract::Normal, json!([])), (MemoryContract::PreciseFaults, json!([1]))] {
        input.memory = memory;
        let all = emit(&input)?;
        let function = rows(&all, "function").find(|row| row["function"] == address(ENTRY)).ok_or("missing caller")?;
        assert_eq!(function["effects"]["read_regs"], reads);
        let mut brief = Vec::new();
        crate::brief::write(&mut brief, &input)?;
        let text = std::str::from_utf8(&brief)?;
        let effects = text.lines().find(|line| line.starts_with("  May effects")).ok_or("missing caller effects")?;
        let expected = if memory == MemoryContract::Normal { "read []" } else { "read [r#1]" };
        assert!(effects.contains(expected), "{effects}");
    }
    Ok(())
}

#[test]
fn query_seeds_distinguish_reaching_results_from_killed_writes_and_io_sources() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @sample() -> () {
        entry:
            write_reg[0, bv32] 42:bv32
            %keys: bv16 = read_mem[bv16, le, align=2] 0x04000130:bv32
            %wide: bv32 = zext[bv32] %keys
            write_reg[0, bv32] %wide
            write_mem[bv16, le, align=2] 0x04000010:bv32, %keys
            %lr: bv32 = read_reg[14, bv32]
            %t: bv1 = extract[0, bv1] %lr
            %ctx: bv32 = zext[bv32] %t
            %mask: bv32 = select %t, 0xfffffffe:bv32, 0xfffffffc:bv32
            %target: bv32 = and %lr, %mask
            indirect_jump %ctx, %target
        }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let mut input = make_input(&discovery, &analysis, &AAPCS);
    input.supplements.reg_names = Some(&|reg| Gba.register(reg).map(|d| d.name));
    input.supplements.hardware = Some(&|addr, _| match addr {
        0x04000130 => Some("KEYINPUT".into()),
        0x04000010 => Some("BG0HOFS".into()),
        _ => None,
    });
    let seeds = |s| -> Result<Vec<_>, String> {
        Ok(query_focus(&input, &[ENTRY], s)?.into_iter().map(|f| (f.seed, f.direction)).collect())
    };
    use SliceDirection::{Backward, Forward};
    let at = |i| Site::Inst(BlockId(0), i);
    assert_eq!(seeds("reg:r0")?, [(at(0), Backward), (at(3), Backward)]);
    assert_eq!(seeds("return")?, [(at(3), Backward), (Site::Term(BlockId(0)), Backward)]);
    assert_eq!(seeds("mmio")?, [(at(1), Forward), (at(4), Backward)]);
    assert_eq!(seeds("reg:lr")?, [(at(5), Forward)]);
    assert!(seeds("site:b0:10").is_err());
    assert_eq!(seeds("site:b0:2")?, [(at(2), Backward)]);
    let records = emit(&input)?;
    assert_eq!(records[0]["reg_names"]["14"], "lr");
    assert_eq!(records[0]["contracts"]["aligned_dynamic_loads_assumed"], false);
    Ok(())
}

/// Review regression: statically recovered targets of a computed call are reported as
/// computed-call edges to independent callees, not as local indirect jumps.
#[test]
fn static_computed_call_targets_are_call_edges() -> TestResult {
    let entry = Address { context: arch_common::registers::gba::ARM, pc: 0x1000 };
    let unit = |text: &str| -> Result<Option<arch_common::Lifted>, String> {
        Ok(Some(arch_common::Lifted::new(parse(text)?, Default::default(), 4)))
    };
    let discovery = ir_analysis::discover::discover(&[entry], &AAPCS, &[], Limits::default(), |address| match address.pc {
        0x1000 => unit("fn @dispatch() -> () {
  entry:
    %x: bv32 = read_reg[4, bv32]
    %c: bv1 = extract[0, bv1] %x
    %t: bv32 = select %c, 0x2000:bv32, 0x3000:bv32
    call 0:bv32, %t, after
  after:
    ret
}"),
        0x2000 | 0x3000 => unit("fn @leaf() -> () {\n  entry:\n    ret\n}"),
        _ => Ok(None),
    }, None)?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let all = emit(&make_input(&discovery, &analysis, &AAPCS))?;
    for pc in [0x2000, 0x3000] {
        let row = rows(&all, "edge").find(|row| row["target"] == address(Address { pc, ..entry })).ok_or("missing edge")?;
        assert_eq!(row["transfer"], "computed_call");
        assert_eq!(row["evidence"], "rom_static");
        assert_eq!(row["scope"], "computed_call_site");
        assert_eq!(row["target_is_discovered_function_entry"], true);
    }
    Ok(())
}
