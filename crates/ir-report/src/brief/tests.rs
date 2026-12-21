use super::*;
use ir_analysis::{Analysis, discover::{Discovery, Limits, ObservedTargetKind, ObservedTargets}};
use crate::dossier::{Focus, Image, Supplements};
use ir_analysis::value::{SatSample, SatStatus};
use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use ir_core::{ast::{BlockId, Operand}, provenance::SourceInst, text::parse};
use std::collections::BTreeMap;

mod discovery_fixture;
mod indexed_fixture;

type TestResult = Result<(), Box<dyn std::error::Error>>;
const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0000 };

fn at(offset: u64) -> Address { Address { pc: ENTRY.pc + offset, ..ENTRY } }

fn source(offset: u64) -> SourceInst {
    SourceInst { address: at(offset), bytes: Box::new([]) }
}

fn input<'a>(discovery: &'a Discovery, analysis: &'a Analysis) -> Input<'a> {
    Input {
        module: "fixture", isa: "gba", abi_name: "aapcs", abi: &AAPCS,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline", digest: None, mappings: &[], readonly: &[] },
        discovery, view: IrView::Canonical, functions: discovery,
        provenance: discovery, analysis, memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals, limits: Limits::default(), supplements: Supplements::default(),
    }
}

#[test]
fn rendering_rechecks_index_identity_after_binding() -> TestResult {
    use ir_index::{Header, Index};
    let sha1 = "1234567890abcdef1234567890abcdef12345678";
    let source = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(sha1, "gba", "aapcs", Default::default()),
            ..Header::default()
        },
        ..Index::default()
    };
    let mut bytes = Vec::new();
    source.write(&mut bytes)?;
    let index = CalleeIndex::read(bytes.as_slice(), sha1, "gba", "aapcs")?;
    let discovery = Discovery::default();
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let mut live = input(&discovery, &analysis);
    live.image.digest = Some(sha1);
    live.supplements.index = Some(&index);
    indexed::validate(&live)?;
    live.abi_name = "o32";
    assert!(indexed::validate(&live).expect_err("wrong ABI").to_string().contains("ABI mismatch"));
    live.abi_name = "aapcs";
    live.isa = "mips";
    assert!(indexed::validate(&live).expect_err("wrong ISA").to_string().contains("ISA mismatch"));
    Ok(())
}

#[test]
fn annotations_preserve_widths_phi_and_exact_view_sites() -> TestResult {
    let body = parse("fn @sample(%raw: bv32, %len: bv32) -> bv32 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %saved: bv32 = read_reg[4, bv32]
            write_mem[bv32, le, align=4] %slot, %saved
            write_reg[4, bv32] 42:bv32
            %restored: bv32 = read_mem[bv32, le, align=4] %slot
            write_reg[4, bv32] %restored
            %literal: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            write_mem[bv32, le, align=4] 12288:bv32, %literal
            %idx: bv32 = and %raw, 15:bv32
            %fits: bv1 = slt %idx, %len
            br_if %fits, small(%literal, %idx), large
        small(%x: bv32, %y: bv32):
            %scale: bv32 = mul %idx, 4:bv32
            %addr: bv32 = add 4096:bv32, %scale
            %load: bv32 = read_mem[bv32, le, align=4] %addr
            br_if 1:bv1, sum(%load, %y), sum(%x, %y)
        sum(%a: bv32, %b: bv32):
            %result: bv32 = add %a, %b
            ret %result
        large:
            ret %literal
    }")?;
    let idx = body.blocks[0].insts[9].results[0].id;
    let len = body.params[1].id;
    let indexed = Site::Inst(BlockId(1), 2);
    let literal_site = Site::Inst(BlockId(0), 7);
    let optimized_pure = Site::Inst(BlockId(0), 9);
    let term = Site::Term(BlockId(1));
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, body, [(optimized_pure, vec![source(0x99)].into())].into())?;
    let exact = BTreeMap::from([(ENTRY, ir_core::provenance::Provenance::from([
        (literal_site, vec![source(0x40)].into()),
        (indexed, vec![source(0x6a), source(0x7e)].into()),
        (term, vec![source(0x80)].into()),
    ]))]);
    let bytes = 0x1234_5678u32.to_le_bytes();
    let readonly: &[(u64, &[u8])] = &[(8192, &bytes)];
    let analysis = ir_analysis::analyze_with_readonly(
        &discovery, &AAPCS, 100_000, &exact, FrameContract::AbiPrivateLocals, readonly,
    )?;
    let baseline = analysis.ranges[&ENTRY].operand(BlockId(1), &Operand::Value(idx));
    let sat = [SatSample {
        function: ENTRY, block: BlockId(1), operand: Operand::Value(idx),
        baseline, outer: baseline, status: SatStatus::Partial,
        stopped: Some("call limit".into()),
        calls: 2, projection_exact: true, witnesses: vec![3],
    }];
    let focus = [Focus {
        function: ENTRY, seed: indexed, label: "indexed read", direction: SliceDirection::Backward,
        policy: MemoryPolicy::Generic,
    }];
    let reg = |RegId(reg)| match reg { 4 => Some("r4"), 13 => Some("sp"), _ => None };
    let input = Input {
        view: IrView::FactGuided, provenance: &exact,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline", digest: None, mappings: &[], readonly },
        supplements: Supplements { reg_names: Some(&reg), assume_aligned_loads: true, focus: &focus, sat: &sat, ..Supplements::default() },
        ..input(&discovery, &analysis)
    };
    let mut full = Vec::new();
    let mut repeated = Vec::new();
    write(&mut full, &input)?;
    write(&mut repeated, &input)?;
    assert_eq!(full, repeated);
    let full = String::from_utf8(full)?;
    assert!(full.contains("stopped: call limit"));
    for evidence in ["fact-guided L1", "assume-aligned-loads=true", "preserved at normal exits [r4]",
        "local#0 entry-SP-4:bv32", "0x3000:bv32 W=1", "generic shared bus",
        "backward \"indexed read\"", "bb1.2 @0x800006a/", "SAT %",
        "table origin=0x1000 stride=+4B (zero-index coordinates)", "address:bv32 = 0x1000+0x0+4*"] {
        assert!(full.contains(evidence), "missing {evidence:?}:\n{full}");
    }
    let region = full.lines().find(|line| line.contains("stride=+4B index")).ok_or("missing strided region")?;
    assert!(region.contains("+0x0:bv32 R=") && region.contains(" at "), "{region}");
    let mut ir = Vec::new();
    let mut all = Vec::new();
    write_ir(&mut ir, &input, ENTRY)?;
    write_all_ir(&mut all, &input)?;
    assert!(std::str::from_utf8(&all)?.contains("read_reg[sp, bv32]"));
    assert!(!std::str::from_utf8(&all)?.contains("in-slice"));
    let ir = String::from_utf8(ir)?;
    assert!(ir.contains("in-slice bb1.2") && full.contains("in-slice bb1.2"));
    assert!(!ir.contains("Global accesses"));
    assert!(!ir.contains("0x8000099"), "canonical-only source leaked into guided IR");
    assert!(ir.contains("read_reg[sp, bv32]"));
    assert!(ir.contains("immutable [0x2000] => 0x12345678 (successful read)"));
    assert!(ir.contains("index-bounds=0..15"), "{ir}");
    let bound = analysis.strided[&(ENTRY, indexed)].symbolic_bound.ok_or("missing symbolic bound")?;
    assert_eq!(bound.rhs, len);
    assert!(ir.contains(&format!("index {} %{}", relation(bound.relation), len.0)), "{ir}");
    assert!(ir.contains(&format!("term %{} <s %{}", idx.0, len.0)), "{ir}");
    let bundle = format!("@{}+{}", Addr(at(0x6a)), Addr(at(0x7e)));
    let pure = ir.lines().find(|line| line.contains(" = and ")).ok_or("missing index definition")?;
    assert!(pure.contains("u0x0..0xf") && !pure.contains('@'), "{pure}");
    let strided = ir.lines().find(|line| line.contains("; strided ")).ok_or("missing indexed IR annotation")?;
    assert!(strided.contains(&bundle), "{strided}");
    assert_eq!(full.matches("immutable [0x2000] =>").count(), 1);
    // Without blocks, the SAT sample still appears, keyed by its block.
    let summary = Input { supplements: Supplements { summary_only: true, ..input.supplements }, ..input };
    let mut text = Vec::new();
    write(&mut text, &summary)?;
    let text = String::from_utf8(text)?;
    assert!(text.contains("L1 blocks omitted (--summary-only)") && !text.contains(" = add "), "{text}");
    assert!(text.lines().any(|line| line.starts_with("  bb1:") && line.contains("SAT %")), "{text}");
    Ok(())
}

#[test]
fn clean_hides_only_proved_dead_pre_call_writes_in_the_rendering() -> TestResult {
    use ir_passes::saturate::RulePacks;

    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @caller() -> () {
        entry:
            write_reg[16, bv1] 1:bv1
            write_reg[17, bv1] 1:bv1
            write_reg[18, bv1] 1:bv1
            write_reg[15, bv32] 1:bv32
            call 1:bv32, 0x8000024:bv32, next
        next:
            %c: bv1 = read_reg[18, bv1]
            %carry: bv32 = zext[bv32] %c
            write_reg[0, bv32] %carry
            write_reg[16, bv1] 0:bv1
            write_reg[15, bv32] 2:bv32
            call 1:bv32, 0x8000030:bv32, done
        done: ret
    }")?, Default::default())?;
    discovery.insert_standalone(at(0x24), parse("fn @known() -> () {
        entry:
            %z: bv1 = read_reg[17, bv1]
            %result: bv32 = zext[bv32] %z
            write_reg[0, bv32] %result
            ret
    }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let architecture_names = |reg| Gba.register(reg).map(|desc| desc.name);
    let mut live = input(&discovery, &analysis);
    live.supplements.reg_names = Some(&architecture_names);
    let render = |input: &Input<'_>| -> Result<String, Box<dyn std::error::Error>> {
        let mut out = Vec::new();
        write_with_verbosity(&mut out, input, false)?;
        Ok(String::from_utf8(out)?)
    };
    let canonical = render(&live)?;
    live.view = IrView::Clean { private_stack: false, packs: RulePacks::for_gba() };
    let clean = render(&live)?;
    for (write, present) in [
        ("write_reg[n, bv1] 1:bv1", false), // Proved not read and overwritten in the continuation.
        ("write_reg[z, bv1] 1:bv1", true),  // Read by the discovered callee.
        ("write_reg[c, bv1] 1:bv1", true),  // Read on the continuation.
        ("write_reg[pc, bv32] 1:bv32", false),
        ("write_reg[n, bv1] 0:bv1", true),  // Unknown call.
        ("write_reg[pc, bv32] 2:bv32", true),
    ] {
        assert!(canonical.contains(write), "{write}: {canonical}");
        assert_eq!(clean.contains(write), present, "{write}: {clean}");
    }
    let mut dossier_ir = Vec::new();
    write_all_ir(&mut dossier_ir, &live)?;
    assert!(std::str::from_utf8(&dossier_ir)?.contains("write_reg[n, bv1] 1:bv1"));
    assert_eq!(live.functions[&ENTRY].blocks[0].insts.len(), 4);
    Ok(())
}

#[test]
fn clean_preserves_carry_observable_at_a_callers_continuation() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @Outer() -> () {
        entry: call 1:bv32, 0x8000024:bv32, continuation
        continuation:
            %carry: bv1 = read_reg[18, bv1]
            br_if %carry, yes, no
        yes: write_reg[0, bv32] 1:bv32
            ret
        no: ret
    }")?, Default::default())?;
    discovery.insert_standalone(at(0x24), parse("fn @Middle() -> () {
        entry:
            write_reg[18, bv1] 1:bv1
            call 1:bv32, 0x8000030:bv32, done
        done: ret
    }")?, Default::default())?;
    discovery.insert_standalone(at(0x30), parse("fn @Leaf() -> () { entry: ret }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let names = |reg| Gba.register(reg).map(|desc| desc.name);
    let mut live = input(&discovery, &analysis);
    live.view = IrView::Clean { private_stack: false, packs: ir_passes::saturate::RulePacks::for_gba() };
    live.supplements.reg_names = Some(&names);
    let mut out = Vec::new();
    write_with_verbosity(&mut out, &live, false)?;
    let out = String::from_utf8(out)?;
    assert!(out.contains("write_reg[c, bv1] 1:bv1"), "{out}");
    Ok(())
}

#[test]
fn clean_does_not_prune_using_snapshot_only_overwrite_evidence() -> TestResult {
    use ir_index::{PublishedSummary, Header, Index};

    let target = at(0x24);
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @caller() -> () {
        entry:
            write_reg[19, bv1] 1:bv1
            call 1:bv32, 0x8000024:bv32, done
        done: ret
    }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let digest = "1234567890abcdef1234567890abcdef12345678";
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(digest, "gba", "aapcs", Default::default()),
            contracts: vec!["caller-readonly [0x8000100,0x8000104)".into()] },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = target.into();
            fixture.edit_identity().name = "External".into();
            fixture.edit_transfers().must_write_regs = vec![19];
            fixture
        }],
        ..Default::default()
    };
    let mut wire = Vec::new();
    snapshot.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), digest, "gba", "aapcs")?;
    let names = |reg| Gba.register(reg).map(|desc| desc.name);
    let mut live = input(&discovery, &analysis);
    live.view = IrView::Clean { private_stack: false, packs: ir_passes::saturate::RulePacks::for_gba() };
    live.image.digest = Some(digest);
    live.supplements = Supplements { index: Some(&index), reg_names: Some(&names), ..Default::default() };
    let mut annotation = Vec::new();
    indexed::write_target(&mut annotation, &live, target)?;
    assert!(std::str::from_utf8(&annotation)?.contains("must-write before read=[v]"));
    let mut out = Vec::new();
    write_with_verbosity(&mut out, &live, false)?;
    let out = String::from_utf8(out)?;
    assert!(out.contains("Indexed evidence: matched image"), "{out}");
    assert!(out.contains("write_reg[v, bv1] 1:bv1"), "{out}");
    Ok(())
}

#[test]
fn incomplete_indexed_parameters_remain_open_and_linked_callee_facts_state_their_premise() -> TestResult {
    use ir_index::{PublishedSummary, Header, Index, whole::LINKED_LIBRARY_CONTRACT};
    use crate::pseudo::{PseudoOptions, render_pseudo_to_string};
    let target = at(0x24);
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @caller() -> () {
        entry: call 1:bv32, 0x8000024:bv32, done
        done: ret
    }")?, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let digest = "1234567890abcdef1234567890abcdef12345678";
    for (linked, unmodeled, failure) in [
        (true, true, None), (true, false, Some("unavailable".into())), (true, false, None), (false, false, None),
    ] {
        let snapshot = Index {
            header: Header { semantic_contract: ir_index::SemanticContract::new(digest, "gba", "aapcs", Default::default()),
                contracts: linked.then(|| LINKED_LIBRARY_CONTRACT.into()).into_iter().collect() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = target.into();
                fixture.edit_identity().name = "External".into();
                fixture.edit_local().linked_library = linked;
                fixture.edit_local().unmodeled = unmodeled;
                if let Some(error) = failure.clone() { fixture.fixture_failure(error); }
                fixture
            }],
            ..Default::default()
        };
        let index = CalleeIndex::from_snapshot(&snapshot, digest, "gba", "aapcs")?;
        let mut live = input(&discovery, &analysis);
        live.image.digest = Some(digest);
        live.supplements.index = Some(&index);
        live.supplements.register_admission = Some(index.contract().admission);
        let pseudo = render_pseudo_to_string(&live, &PseudoOptions::default(), None)?;
        assert!(pseudo.contains("External();"), "{pseudo}");
        assert_eq!(pseudo.contains("open call: arity unproved"), linked, "{pseudo}");
        if linked && failure.is_none() {
            let mut annotation = Vec::new();
            indexed::write_target(&mut annotation, &live, target)?;
            let annotation = std::str::from_utf8(&annotation)?;
            let (assumptions, _) = annotation.split_once("recorded effect flags").ok_or("missing effect facts")?;
            assert!(assumptions.contains("linked-library premise") && assumptions.contains(LINKED_LIBRARY_CONTRACT), "{annotation}");
        }
    }
    Ok(())
}

#[test]
fn term_relations_show_new_guarantees_and_local_uses_not_unrelated_inheritance() -> TestResult {
    let body = parse("fn @guards(%i: bv32, %n: bv32, %other: bv1) -> bv32 {
        entry:
            %fits: bv1 = ult %i, %n
            br_if %fits, bounded, unbounded
        bounded:
            jump bridge
        bridge:
            br_if %other, touch, exit
        touch:
            %used: bv32 = add %i, 1:bv32
            ret %used
        exit:
            ret 0:bv32
        unbounded:
            ret 1:bv32
    }")?;
    let (i, n) = (body.params[0].id, body.params[1].id);
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, body, Default::default())?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let input = input(&discovery, &analysis);
    let mut bytes = Vec::new();
    write_ir(&mut bytes, &input, ENTRY)?;
    let text = String::from_utf8(bytes)?;
    let bound = format!("term %{} <u %{}", i.0, n.0);
    let terms = |block| text.lines().skip_while(move |line| !line.starts_with(block)).skip(1)
        .take_while(|line| line.starts_with("    "));
    assert!(terms("  bb1:").any(|line| line.contains(&bound)), "{text}");
    assert!(analysis.ranges[&ENTRY].relation(BlockId(2), i, n, Relation::Ult));
    assert!(!terms("  bb2:").any(|line| line.contains(&bound)), "{text}");
    assert!(terms("  bb3:").any(|line| line.contains(&bound)), "{text}");
    assert!(!terms("  bb4:").any(|line| line.contains(&bound)), "{text}");
    Ok(())
}

#[test]
fn slice_only_keeps_loop_phi_uses_but_not_the_disjoint_return_arm() -> TestResult {
    let body = parse("fn @arms(%choose: bv1, %again: bv1) -> bv32 {
        entry:
            %base: bv32 = read_reg[3, bv32]
            br_if %choose, loop(%base), right
        loop(%p: bv32):
            br_if %again, step, left
        step:
            %next: bv32 = add %p, 4:bv32
            jump loop(%next)
        left:
            %unused: bv32 = xor %p, 42:bv32
            %loaded: bv32 = read_mem[bv32, le, align=4] %p
            ret %loaded
        right:
            %different: bv32 = sub %base, 37:bv32
            ret %different
    }")?;
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, body, Default::default())?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let render = |seed, slice_only| -> Result<String, Box<dyn std::error::Error>> {
        let focus = [Focus { function: ENTRY, seed, label: "return arm", direction: SliceDirection::Backward,
            policy: MemoryPolicy::Generic }];
        let input = Input {
            supplements: Supplements { focus: &focus, slice_only, ..Default::default() },
            ..input(&discovery, &analysis)
        };
        let mut bytes = Vec::new();
        write(&mut bytes, &input)?;
        Ok(String::from_utf8(bytes)?)
    };
    let left = Site::Term(BlockId(3));
    let full = render(left, false)?;
    let only = render(left, true)?;
    for text in [&full, &only] {
        for evidence in ["in-slice bb0.term", "in-slice bb1.term", "in-slice bb2.0", "in-slice bb3.1",
            "in-slice bb3.term"] {
            assert!(text.contains(evidence), "missing {evidence:?}: {text}");
        }
        assert!(!text.contains("in-slice bb3.0") && !text.contains("in-slice bb4"));
    }
    let (_, summary) = only.split_once("Focused may-dependence").ok_or("missing slice summary")?;
    assert!(summary.contains("phi=1, regs=1") && summary.contains("entry memory=true"));
    assert!(!summary.contains("bb3.1") && full.contains("phi=bb1:"), "slice-only enumerated its contributors twice");
    assert!(full.contains("  bb4:") && full.contains(" = xor "));
    assert!(!only.contains("  bb4:") && !only.contains(" = xor "));
    assert!(only.contains("not executable IR"));
    let right = render(Site::Term(BlockId(4)), true)?;
    assert!(right.contains("in-slice bb4.0") && right.contains("in-slice bb4.term"));
    assert!(!right.contains("  bb1(") && !right.contains("  bb3:") && !right.contains("read_mem["));
    Ok(())
}

#[test]
fn shape_witnesses_and_parallel_phi_bindings_are_not_flattened() -> TestResult {
    let mut discovery = Discovery::default();
    let mut functions = BTreeMap::from([
        (ENTRY, parse("fn @list(%head: bv32, %value: bv32) -> bv32 {
            entry:
                jump loop(%head, %value)
            loop(%current: bv32, %payload: bv32):
                %done: bv1 = eq %current, 0:bv32
                br_if %done, exit, step
            step:
                %next: bv32 = read_mem[bv32, le, align=4] %current
                jump loop(%next, %payload)
            exit:
                ret %payload
        }")?),
        (at(0x100), parse("fn @views(%base: bv32, %replacement: bv32) -> (bv1, bv16) {
            entry:
                %word: bv32 = read_mem[bv32, le, align=4] %base
                write_mem[bv32, le, align=4] %base, %replacement
                %interior: bv32 = add %base, 2:bv32
                %half: bv16 = read_mem[bv16, le, align=2] %interior
                %negative: bv1 = slt %word, 0:bv32
                %value: bv32 = read_mem[bv32, le, align=4] %word
                ret %negative, %half
        }")?),
    ]);
    let body = functions.remove(&at(0x100)).expect("source owner");
    discovery.insert_standalone(at(0x100), body, ir_core::provenance::Provenance::from([
        (Site::Inst(BlockId(0), 3), vec![source(0x102)].into()),
        (Site::Inst(BlockId(0), 4), vec![source(0x104)].into()),
        (Site::Inst(BlockId(0), 5), vec![source(0x106)].into()),
    ]))?;
    for (address, function) in functions {
        discovery.insert_standalone(address, function, Default::default())?;
    }
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let input = input(&discovery, &analysis);
    let mut brief = Vec::new();
    write(&mut brief, &input)?;
    let brief = String::from_utf8(brief)?;
    for evidence in [" recursive;", "overlap[+0x0,+0x4)", "ptr<Shape#", "+0x2>", "conflict(signed|ptr)",
        "needs signed at bb0.4@0x8000104/", "bb0.3@0x8000102/"] {
        assert!(brief.contains(evidence), "missing {evidence:?}:\n{brief}");
    }
    for (&addr, body) in input.functions {
        let mut annotated = Vec::new();
        write_ir(&mut annotated, &input, addr)?;
        let annotated = String::from_utf8(annotated)?;
        // The annotated body is exactly core mnemonic IR with comments. Recover
        // the canonical parser's function header to verify the whole SSA graph.
        let plain = body.to_string();
        let (header, _) = plain.split_once('\n').ok_or("missing mnemonic header")?;
        let (_, text) = annotated.split_once('\n').ok_or("missing annotated header")?;
        assert_eq!(parse(&format!("{header}\n{text}"))?, *body);
    }
    Ok(())
}

#[test]
fn discovery_distinguishes_direct_calls_observed_exits_and_residuals() -> TestResult {
    let mut observed = ObservedTargets::default();
    observed.insert(at(4), at(0x18), ObservedTargetKind::SameFunction);
    observed.insert(at(4), at(0x20), ObservedTargetKind::ExternalEntry);
    observed.insert_witness(at(0x20), at(0x40));
    let discovery = ir_analysis::discover::discover_with_observed(
        &[ENTRY], &AAPCS, &[], Limits::default(), |address| {
            let bytes: &[u8] = match address.pc - ENTRY.pc {
                0 => &[0x00, 0xf0, 0x10, 0xf8],
                4 => &[0x00, 0x47],
                0x18 | 0x20 => &[0x70, 0x47],
                _ => return Ok(None),
            };
            Gba.lift(Window { address, bytes }).map(Some)
        }, None, &observed,
    )?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let mut brief = Vec::new();
    write(&mut brief, &input(&discovery, &analysis))?;
    let brief = String::from_utf8(brief)?;
    let direct = brief.lines().find(|line| line.starts_with("  target 0x8000024/1")).ok_or("missing direct target")?;
    for evidence in ["body unavailable", "direct-call", "unavailable", "0x8000000/1", "@0x8000002/1"] {
        assert!(direct.contains(evidence), "{direct}");
    }
    for evidence in [
        "target 0x8000018/1: observed-guard", "target 0x8000020/1: observed-entry",
        "target 0x8000040/1: observed-return", "residual-indirect (unresolved)", "machine-return (proved under ABI)",
    ] {
        assert!(brief.contains(evidence), "missing {evidence:?}:\n{brief}");
    }
    Ok(())
}

#[test]
fn root_only_keeps_unavailable_requested_entries_and_root_owned_diagnostics() -> TestResult {
    let missing = at(0x10);
    let limited = at(0x14);
    let roots = [missing, ENTRY, limited];
    let discovery = ir_analysis::discover::discover(&roots, &AAPCS, &[],
        Limits { max_functions: 1, ..Limits::default() }, |address| {
            let bytes: &[u8] = match address.pc - ENTRY.pc {
                0 => &[0x00, 0xf0, 0x10, 0xf8], // bl 0x0800_0024
                4 => &[0x00, 0x47], // bx r0: unresolved transfer in the available root
                _ => return Ok(None),
            };
            Gba.lift(Window { address, bytes }).map(Some)
        }, None)?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let mut input = input(&discovery, &analysis);
    input.supplements.report_roots = Some(&roots);
    let mut brief = Vec::new();
    write(&mut brief, &input)?;
    let brief = String::from_utf8(brief)?;
    assert!(brief.contains("target 0x8000010/1 (body unavailable): unavailable"), "{brief}");
    assert!(brief.contains("target 0x8000014/1 (body unavailable): function limit"), "{brief}");
    assert!(brief.contains("0x8000000/1 @0x8000004/1: residual-indirect (unresolved)"), "{brief}");
    assert!(brief.contains("target 0x8000024/1: function limit from 0x8000000/1"), "{brief}");
    Ok(())
}

/// One effects line of a brief for an O32 leaf: an alignment check on the
/// argument, one load through it, one store to a global, a return through `$ra`.
fn o32_leaf_effects(fault: &str) -> Result<String, Box<dyn std::error::Error>> {
    o32_leaf_effects_ending(fault, &format!("trap_exit[{fault}]"))
}

/// The same leaf with `exit` after the fault block's trap notification.
fn o32_leaf_effects_ending(fault: &str, exit: &str) -> Result<String, Box<dyn std::error::Error>> {
    let entry = Address { context: arch_common::registers::mips::MIPS, pc: 0xffff_ffff_8000_0000 };
    let body = parse(&format!("fn @leaf() -> () {{
        entry:
            %a0: bv64 = read_reg[4, bv64]
            %low: bv64 = and %a0, 3:bv64
            %bad: bv1 = ne %low, 0:bv64
            br_if %bad, fault, load
        load:
            %word: bv32 = read_mem[bv32, be, align=4] %a0
            write_mem[bv32, be, align=4] 0xffffffff80001000:bv64, %word
            %ra: bv64 = read_reg[31, bv64]
            write_reg[34, bv64] %ra
            indirect_jump 0:bv32, %ra
        fault:
            trap[{fault}]
            {exit}
    }}"))?;
    let mut discovery = Discovery::default();
    discovery.insert_standalone(entry, body, Default::default())?;
    let analysis = ir_analysis::analyze(&discovery, &arch_common::abi::O32)?;
    let input = Input { isa: "mips", abi_name: "o32", abi: &arch_common::abi::O32, ..input(&discovery, &analysis) };
    let mut brief = Vec::new();
    write(&mut brief, &input)?;
    let brief = String::from_utf8(brief)?;
    let effects = brief.lines().find(|line| line.contains("May effects")).ok_or("missing effects line")?;
    for region in ["    R [entry r#4 mod bv64]:bv32", "    W [0xffffffff80001000 mod bv64]:bv32"] {
        assert!(brief.lines().any(|line| line == region), "missing {region:?}:\n{brief}");
    }
    Ok(effects.to_owned())
}

#[test]
fn a_terminating_trap_is_not_an_unknown_register_or_memory_effect() -> TestResult {
    // The architectural alignment trap ends the modeled execution: the listed
    // read and write are the whole footprint.
    let aligned = o32_leaf_effects("4")?;
    assert!(aligned.contains("; trap"), "{aligned}");
    for spurious in ["unknown regs", "unknown memory reads", "unknown memory writes", "unmodeled"] {
        assert!(!aligned.contains(spurious), "{spurious:?} in {aligned}");
    }
    // An instruction the lifter did not model is not an exit of the machine:
    // the same body with that placeholder stays open, and says why.
    let unmodeled = o32_leaf_effects("unimplemented")?;
    for expected in ["; trap", "unmodeled instruction", "unknown regs", "unknown memory reads", "unknown memory writes"] {
        assert!(unmodeled.contains(expected), "missing {expected:?} in {unmodeled}");
    }
    // Nor is a notification the code runs on from: its handler came back,
    // with whatever it did to the registers and to memory.
    let resumed = o32_leaf_effects_ending("4", "jump load")?;
    for expected in ["; trap", "trap handler that returns", "unknown regs", "unknown memory reads", "unknown memory writes"] {
        assert!(resumed.contains(expected), "missing {expected:?} in {resumed}");
    }
    assert!(!resumed.contains("unmodeled"), "{resumed}");
    // Also when what runs after the handler is in the trap's own block.
    let followed = o32_leaf_effects_ending("4", "write_reg[2, bv64] 0:bv64\n            trap_exit[4]")?;
    for expected in ["trap handler that returns", "unknown regs", "unknown memory writes"] {
        assert!(followed.contains(expected), "missing {expected:?} in {followed}");
    }
    Ok(())
}

#[test]
fn brief_marks_the_repeated_link_in_a_pointer_path() -> TestResult {
    use ir_analysis::effects::{Link, Slot, SlotBase};
    use ir_core::ast::Width;

    let discovery = Discovery::default();
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let link = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: true };
    let slot = Slot::new(SlotBase::Global(0x1000), &[link, Link { offset: 8, repeated: false, ..link }]).expect("two path segments");
    let mut out = Vec::new();
    region_base(&mut out, &input(&discovery, &analysis), RegionBase::LoadedFrom(slot))?;
    assert_eq!(std::str::from_utf8(&out)?, "pointer loaded from [0x1000 -> (+0x4)+:bv32+0x8]:bv32");
    Ok(())
}
