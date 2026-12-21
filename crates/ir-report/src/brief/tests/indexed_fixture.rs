use ir_index::IndirectReason;
use super::*;
use ir_index::{Access, DelegatedAccess, PublishedSummary, Header, Index, ObjectName, VIA_CALL_TRUNCATED};
use ir_analysis::project::{FunctionAnnotation, ObjectAnnotation, ObjectKind, Project, StructAnnotation};

#[test]
fn indexed_effect_labels_follow_matched_extents_and_keep_distinct_aliases() -> TestResult {
    const BASE: u64 = 0x0200_0000;
    const CELL: u64 = BASE + 0x40;
    const KEYS: u64 = 0x0400_0130;
    let target = at(0x24);
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let found = ir_analysis::discover::discover(&[ENTRY], &AAPCS, &[], limits, |address| {
        let bytes: &[u8] = match address.pc - ENTRY.pc {
            0 => &[0x00, 0xf0, 0x10, 0xf8],
            4 => &[0xfe, 0xe7],
            _ => return Ok(None),
        };
        Gba.lift(Window { address, bytes }).map(Some)
    }, None)?;
    let analysis = ir_analysis::analyze_with_provenance(&found, &AAPCS, &found)?;
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/project");
    let mut project = Project::load(&path)?;
    project.annotations.functions = vec![FunctionAnnotation { address: target.into(), name: "ProjectCallee".into() }];
    let annotation = |base, kind, name: &str| ObjectAnnotation { base, kind, name: name.into() };
    project.annotations.objects = vec![
        annotation(BASE, ObjectKind::Global, "ProjectObject"),
        annotation(CELL, ObjectKind::Global, "NotACellName"),
        annotation(CELL, ObjectKind::Cell, "ProjectCell"),
    ];
    project.annotations.structs = vec![StructAnnotation { base: BASE, kind: ObjectKind::Global, name: "ProjectLayout".into() }];

    let direct = |base, offset| Access {
        base, offset, width: 16, address_bits: 32, ..Access::default()
    };
    let cell = |base| Access { cell: true, cell_width: Some(32), write: true, ..direct(base, 8) };
    let object = |base, size, name: &str| ObjectName { base, size, name: name.into(), provenance: Some(ir_index::ObjectProvenance::Elf) };
    let snapshot = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(&project.manifest.sha1, "gba", "aapcs", Default::default()),
            ..Header::default()
        },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = target.into();
            fixture.edit_identity().name = "SnapshotCallee".into();
            fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_local().accesses = vec![
                direct(BASE, 0), direct(BASE, 2), direct(BASE, 3), direct(BASE, 8), direct(KEYS - 2, 2),
                cell(CELL), cell(KEYS),
                Access { stride: 8, bounds: Some((0, 3)), ..direct(BASE, 2) },
            ];
            fixture
        }],
        objects: vec![
            object(BASE, 8, "Outer"), object(BASE, 8, "OuterAlias"), object(BASE, 1, "Outer"),
            object(BASE, 2, "Narrow"), object(BASE + 2, 2, "Nested"), object(BASE + 2, 0, "Point"),
            object(CELL - 4, 8, "CellStorage"), object(CELL, 0, "ExactCell"),
            object(KEYS - 2, 4, "IoObject"),
        ],
        ..Index::default()
    };
    let mut wire = Vec::new();
    snapshot.write(&mut wire)?;
    let digest = &project.manifest.sha1;
    let index = CalleeIndex::read(wire.as_slice(), digest, "gba", "aapcs")?;
    let names = BTreeMap::from([(target, "LiveCallee".into())]);
    let hardware = |address, width: Width| {
        (address == KEYS).then(|| arch_gba::hardware::Label(address as u32, width.bits().div_ceil(8)).to_string())
    };
    let mut live = input(&found, &analysis);
    live.image.digest = Some(digest);
    live.limits = limits;
    live.supplements = Supplements {
        index: Some(&index), project: Some(&project), names: Some(&names), hardware: Some(&hardware),
        ..Supplements::default()
    };
    let mut out = Vec::new();
    write(&mut out, &live)?;
    let out = String::from_utf8(out)?;
    let line = |prefix| {
        out.lines().find(|line| line.trim_start().starts_with(prefix)).ok_or_else(|| format!("missing {prefix}: {out}"))
    };
    let discovery = line("target 0x8000024/1")?;
    assert!(discovery.contains("ProjectCallee") && discovery.contains("LiveCallee"), "{discovery}");
    assert!(line("indexed callee 0x8000024/1")?.contains("SnapshotCallee"));
    let base = line("global 0x2000000:bv16")?;
    assert!(base.contains("Narrow") && base.contains("\"Outer\" [ELF]"), "{base}");
    let interior = line("global 0x2000002:bv16")?;
    for label in ["\"Outer\"+0x2 [ELF]", "\"OuterAlias\"+0x2 [ELF]", "\"Nested\" [ELF]", "\"Point\" [ELF]",
        "\"ProjectObject\"+0x2 [project]", "\"ProjectLayout\"+0x2 [project]"] {
        assert_eq!(interior.matches(label).count(), 1, "{label}: {interior}");
    }
    assert!(!interior.contains("Narrow"), "{interior}");
    let past_point = line("global 0x2000003:bv16")?;
    assert!(past_point.contains("\"Nested\"+0x1") && !past_point.contains("Point"), "{past_point}");
    assert!(!line("global 0x2000008:bv16")?.contains("[ELF]"));
    let formula = line("global formula")?;
    assert!(formula.contains("formula base") && formula.contains("\"Outer\" [ELF]"), "{formula}");
    let cell = line("pointer-cell 0x2000040:bv32")?;
    for label in ["referent accesses", "\"CellStorage\"+0x4 [ELF]", "\"ExactCell\" [ELF]", "\"ProjectCell\" [project]"] {
        assert!(cell.contains(label), "{label}: {cell}");
    }
    assert!(!cell.contains("NotACellName"), "{cell}");
    let io = line("global 0x4000130:bv16")?;
    assert!(io.contains("KEYINPUT") && !io.contains("KEYCNT") && io.contains("\"IoObject\"+0x2 [ELF]"), "{io}");
    let io_cell = line("pointer-cell 0x4000130:bv32")?;
    assert!(io_cell.contains("KEYINPUT") && io_cell.contains("KEYCNT"), "{io_cell}");
    Ok(())
}

#[test]
fn live_index_labels_global_accesses_and_indirect_call_provenance() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @CallCallbacks() -> () {
        entry:
            %ptr: bv32 = read_mem[bv32, le, align=4] 0x3005d90:bv32
            %field: bv32 = add %ptr, 0xac:bv32
            %payload: bv32 = read_mem[bv32, le, align=4] %field
            write_mem[bv32, le, align=4] 0x30022c4:bv32, %payload
            call 1:bv32, 0x8000024:bv32, computed
        computed:
            call 1:bv32, %ptr, done
        done: ret
    }")?, [
        (Site::Term(BlockId(0)), vec![
            SourceInst { address: at(0x10), bytes: Box::new([0x00, 0xf0]) },
            SourceInst { address: at(0x12), bytes: Box::new([0x08, 0xf8]) },
        ].into()),
        (Site::Term(BlockId(1)), vec![source(0x14)].into()),
    ].into())?;
    discovery.insert_standalone(at(0x24), parse("fn @_call_via_r0() -> () {
        entry:
            %target: bv32 = read_reg[0, bv32]
            indirect_jump 1:bv32, %target
    }")?, Default::default())?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let digest = "1234567890abcdef1234567890abcdef12345678";
    let calls = [
        (0x10, ir_index::EdgeKind::IndirectField, Some(0x300_22c4)),
        (0x10, ir_index::EdgeKind::IndirectParam, None),
        (0x12, ir_index::EdgeKind::IndirectConstant, None), // Not a call source: the second halfword of BL.
        (0x14, ir_index::EdgeKind::IndirectTableRun, Some(0x300_22c4)),
        (0x14, ir_index::EdgeKind::IndirectTable, Some(0x300_22c4)),
        (0x14, ir_index::EdgeKind::IndirectConstant, None),
        (0x16, ir_index::EdgeKind::IndirectConstant, None), // Not the current listing's site.
    ].into_iter().map(|(pc, kind, location)| ir_index::CallEdge {
        target: at(0x40).into(), kind, source: at(pc).into(), location, reads: None, args: Vec::new(),
    }).collect();
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(digest, "gba", "aapcs", Default::default()),
            ..Header::default() },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ENTRY.into();
                fixture.edit_identity().name = "CallCallbacks".into();
                fixture.edit_joined().calls = calls;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = at(0x40).into();
                fixture.edit_identity().name = "Callback".into();
                fixture
            },
        ],
        objects: vec![
            ObjectName { base: 0x300_22c0, size: 8, name: "gMain".into(), provenance: Some(ir_index::ObjectProvenance::Elf) },
            ObjectName { base: 0x300_5d90, size: 0, name: "gSaveBlock2Ptr".into(), provenance: Some(ir_index::ObjectProvenance::Elf) },
        ],
        ..Default::default()
    };
    let mut wire = Vec::new();
    snapshot.write(&mut wire)?;
    let v4 = String::from_utf8(wire)?.replacen("\"version\":7", "\"version\":4", 1);
    let index = CalleeIndex::read(v4.as_bytes(), digest, "gba", "aapcs")?;
    let names = BTreeMap::from([(at(0x24), "_call_via_r0".into())]);
    let mut live = input(&discovery, &analysis);
    live.image.digest = Some(digest);
    live.supplements = Supplements { index: Some(&index), names: Some(&names), ..Default::default() };
    let mut out = Vec::new();
    write(&mut out, &live)?;
    let out = String::from_utf8(out)?;
    let (_, summary) = out.split_once("Global accesses").ok_or("missing global accesses")?;
    let (globals, l1) = summary.split_once("\nL1 @").ok_or("missing L1")?;
    for label in ["0x30022c4 (gMain+0x4):bv32", "pointer-cell 0x3005d90 (gSaveBlock2Ptr):bv32", "+0xac:bv32"] {
        assert!(globals.contains(label), "missing {label}: {globals}");
    }
    for annotation in ["addr=0x30022c4 (gMain+0x4)", "addr=0x3005d90 (gSaveBlock2Ptr)"] {
        assert!(l1.lines().any(|line| line.contains("_mem[") && line.contains(annotation)), "{l1}");
    }
    let direct = l1.lines().find(|line| line.contains("call 1:bv32, 0x08000024")).ok_or("missing trampoline call")?;
    assert!(direct.contains("@0x8000010/1+0x8000012/1") && direct.contains("_call_via_r0")
        && direct.contains("indirect:field (corroborated) from 0x30022c4 (gMain+0x4)")
        && direct.contains("indirect:param (corroborated)") && direct.contains("\"Callback\""), "{direct}");
    let computed = l1.lines().find(|line| line.contains("call 1:bv32, %")).ok_or("missing computed call")?;
    for evidence in ["indirect:table_run (corroborated)", "indirect:table (exhaustive)", "indirect:constant (exhaustive)"] {
        assert!(computed.contains(evidence), "{computed}");
    }
    assert_eq!(l1.matches("indexed indirect:constant").count(), 1, "{l1}");
    Ok(())
}

#[test]
fn indexed_callee_delegated_evidence_has_its_own_section() -> TestResult {
    const CELL: u64 = 0x0300_5d8c;
    let (target, relay, leaf) = (at(0x24), at(0x100), at(0x200));
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let found = ir_analysis::discover::discover(&[ENTRY], &AAPCS, &[], limits, |address| {
        let bytes: &[u8] = match address.pc - ENTRY.pc {
            0 => &[0x00, 0xf0, 0x10, 0xf8],
            4 => &[0xfe, 0xe7],
            _ => return Ok(None),
        };
        Gba.lift(Window { address, bytes }).map(Some)
    }, None)?;
    let analysis = ir_analysis::analyze_with_provenance(&found, &AAPCS, &found)?;
    let cell = |offset, write| Access {
        base: CELL, offset, width: 32, address_bits: 32, write, cell: true,
        cell_width: Some(32), ..Access::default()
    };
    let delegated = |offset, write, op| DelegatedAccess {
        access: cell(offset, write), block: 0, callee: relay.into(), leaf: leaf.into(), leaf_site: (0, op), leaf_source: None,
        leaf_field: None, tail: vec![(leaf.into(), 0, None)],
    };
    let callee = |entry: Address, name: &str| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = entry.into();
        fixture.edit_identity().name = name.into();
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 4;
        fixture
    };
    let sha1 = "12".repeat(20);
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&sha1, "gba", "aapcs", Default::default()), ..Header::default() },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = target.into();
                fixture.edit_identity().name = "Wrapper".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 2;
                *fixture.edit_call_facts() = ir_index::trace::CallFacts { direct: vec![(0,relay.into(),None)], ..Default::default() };
                fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_local().accesses = vec![cell(8, false)];
                fixture.edit_local().delegated_accesses = vec![delegated(0x490, false, 1), delegated(0x490, true, 2), delegated(-4, false, 3)];
                *fixture.edit_delegation_truncated() = true;
                *fixture.edit_diagnostics() = vec![format!("{VIA_CALL_TRUNCATED}: omitted 7 of 10 delegated witnesses"), "unrelated".into()];
                fixture
            },
            {
                let mut fixture = callee(relay, "Relay");
                *fixture.edit_call_facts() = ir_index::trace::CallFacts { direct: vec![(0,leaf.into(),None)], ..Default::default() };
                fixture
            },
            callee(leaf, "Leaf"),
        ],
        objects: vec![ObjectName { base: CELL, size: 4, name: "gCellPtr".into(), provenance: Some(ir_index::ObjectProvenance::Elf) }],
        ..Index::default()
    };
    let mut wire = Vec::new();
    snapshot.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), &sha1, "gba", "aapcs")?;
    let mut live = input(&found, &analysis);
    live.image.digest = Some(&sha1);
    live.limits = limits;
    live.supplements = Supplements { index: Some(&index), ..Supplements::default() };
    let mut out = Vec::new();
    write(&mut out, &live)?;
    let out = String::from_utf8(out)?;
    let lines: Vec<_> = out.lines().map(str::trim_start).skip_while(|l| !l.starts_with("indexed callee 0x8000024/1")).collect();
    let section = |prefix: &str| lines.iter().position(|l| l.starts_with(prefix)).ok_or(format!("missing {prefix}: {out}"));
    let local = section("local indexed accesses:")?;
    let via_call = section("delegated indexed accesses (via_call):")?;
    // Local counts and rows never include callee sites, and the sections do not interleave.
    assert!(lines[local].ends_with("globals R=0 W=0; through pointer cells R=1 W=0"), "{out}");
    assert_eq!(via_call, local + 2, "{out}");
    assert!(lines[local + 1].starts_with("pointer-cell 0x3005d8c:bv32 (referent accesses)") && lines[local + 1].ends_with("R=1 W=0"), "{out}");
    assert!(lines[via_call].ends_with("through pointer cells R=2 W=1"), "{out}");
    assert_eq!(lines[via_call + 1],
        "pointer-cell 0x3005d8c:bv32 field -0x4 access=bv32 \"gCellPtr\" [ELF] R=1 W=0 (witnesses 1; immediate callees 1)");
    assert_eq!(lines[via_call + 2],
        "pointer-cell 0x3005d8c:bv32 field +0x490 access=bv32 \"gCellPtr\" [ELF] R=1 W=1 (witnesses 2; immediate callees 1)");
    assert_eq!(lines[via_call + 3], format!("{VIA_CALL_TRUNCATED}: omitted 7 of 10 delegated witnesses"));
    assert!(!lines[via_call..].iter().take(5).any(|l| l.contains("unrelated")), "{out}");

    // The typed flag alone (no witnesses or notes left) still shows the marker.
    let mut typed = snapshot.clone();
    typed.functions[0].edit_local().delegated_accesses.clear();
    typed.functions[0].edit_diagnostics().clear();
    *typed.functions[0].edit_delegation_truncated() = true;
    let mut wire = Vec::new();
    typed.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), &sha1, "gba", "aapcs")?;
    live.supplements = Supplements { index: Some(&index), ..Supplements::default() };
    let mut out = Vec::new();
    write(&mut out, &live)?;
    let out = String::from_utf8(out)?;
    let lines: Vec<_> = out.lines().map(str::trim_start).skip_while(|l| !l.starts_with("indexed callee 0x8000024/1")).collect();
    let via_call = lines.iter().position(|l| l.starts_with("delegated indexed accesses (via_call):")).ok_or(out.clone())?;
    assert!(lines[via_call].ends_with("through pointer cells R=0 W=0"), "{out}");
    assert_eq!(lines[via_call + 1], VIA_CALL_TRUNCATED, "{out}");

    // A row resting on a declared body says so wherever its facts are shown.
    let mut declared = snapshot.clone();
    declared.header.contracts.push(ir_index::whole::DECLARED_BODY_CONTRACT.into());
    declared.header.semantic_contract.declared.push(ir_index::EntryIdentity { entry: target.into(), sha1: "ff".repeat(20) });
    (declared.functions[0].edit_machine().declared, declared.functions[0].edit_joined().declared_callers) = (true, true);
    let mut wire = Vec::new();
    declared.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), &sha1, "gba", "aapcs")?;
    live.supplements = Supplements { index: Some(&index), ..Supplements::default() };
    let mut out = Vec::new();
    write(&mut out, &live)?;
    let out = String::from_utf8(out)?;
    for line in ["rows marked declared-contract rest on function bodies the project declares",
        "recorded effect flags: [declared-contract]",
        "proved under index ABI/memory and the function bodies the project declares below it (declared-contract) on normal returns",
        "caller-dead outputs (recorded callers only, some resting on a declared body)",
        "delegated indexed accesses (via_call) [declared-contract]:"]
    {
        assert!(out.contains(line), "missing {line:?} in\n{out}");
    }
    Ok(())
}

#[test]
fn site_inventory_brief_shows_open_and_unlocated_snapshot_sites() -> TestResult {
    use ir_index::{Completeness, EdgeKind, IndirectRecord, SiteKind, SiteOrigin};

    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse("fn @fixture(%p: bv1, %dest: bv32) -> () {
        entry: call 1:bv32, 7:bv32, predicate
        predicate: br_if %p, taken, skipped
        taken: indirect_jump 1:bv32, %dest
        skipped: indirect_jump 1:bv32, 0x08000018:bv32 }")?, [
        (Site::Term(BlockId(0)), vec![source(0x10), source(0x12)].into()),
        (Site::Term(BlockId(1)), vec![source(0x14)].into()),
        (Site::Term(BlockId(2)), vec![source(0x14)].into()),
        (Site::Term(BlockId(3)), vec![source(0x14)].into()),
    ].into())?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery, &AAPCS, &discovery)?;
    let sha1 = "34".repeat(20);
    let index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&sha1, "gba", "aapcs", Default::default()),
            contracts: vec!["bounded test bytes".into()] },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_identity().entry = ENTRY.into();
            fixture.edit_identity().blocks = 2;
            fixture.edit_joined().indirect_sites = Some(vec![
                IndirectRecord { block: Some(1), source: Some(at(0x10).into()), kind: SiteKind::ComputedCall,
                    origin: SiteOrigin::Field, completeness: Completeness::Open, location: Some(0x3020),
                    reason: Some(IndirectReason::NoAdmittedStoredCodePointers), targets: Vec::new(), evidence: Default::default() },
                IndirectRecord { block: Some(0), source: Some(at(0x14).into()), kind: SiteKind::IndirectJump,
                    origin: SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
                    reason: Some(IndirectReason::UnclassifiedOrigin), targets: Vec::new(), evidence: Default::default() },
                IndirectRecord { block: Some(1), source: None, kind: SiteKind::IndirectJump,
                    origin: SiteOrigin::Unclassified, completeness: Completeness::Exhaustive, location: None,
                    reason: None, targets: vec![at(0x40).into()], evidence: Default::default() },
                IndirectRecord { block: Some(1), source: None, kind: SiteKind::TrampolineCall,
                    origin: SiteOrigin::Field, completeness: Completeness::Corroborated, location: Some(0x3020),
                    reason: None, targets: vec![at(0x54).into()], evidence: ir_index::IndirectEvidence {
                        conditions: ir_index::CodePtrConditions { open_call_preservation: true, ..Default::default() },
                        writers: vec![ir_index::FieldWriter {
                            function: at(0x60).into(), source: Some(at(0x64).into()), block: 1, instruction: 2,
                            target: at(0x54).into(), base: 0x3020, stride: 0, count: Some(1), parameter: None,
                            conditions: Default::default(),
                        }],
                        ..Default::default()
                    },
                },
            ]);
            fixture.edit_joined().calls = vec![ir_index::CallEdge { kind: EdgeKind::IndirectField, target: at(0x44).into(),
                source: at(0x10).into(), reads: None, location: Some(0x3020), args: Vec::new() }];
            fixture
        }],
        ..Default::default()
    };
    let mut wire = Vec::new();
    index.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), &sha1, "gba", "aapcs")?;
    let mut live = input(&discovery, &analysis);
    live.image.digest = Some(&sha1);
    live.supplements.index = Some(&index);
    let mut out = Vec::new();
    write_with_verbosity(&mut out, &live, false)?;
    let out = String::from_utf8(out)?;
    assert!(!out.contains("bounded test bytes"), "{out}");
    assert!(out.contains("bb0 0x8000010/1 ComputedCall Field Open targets=0 from 0x3020"), "{out}");
    let taken = out.lines().find(|line| line.contains("0x8000014/1 IndirectJump")).ok_or("missing jump site")?;
    assert!(taken.trim_start().starts_with("bb2 0x8000014/1"), "{taken}");
    assert!(out.contains("no_live_block no_pc IndirectJump Unclassified Exhaustive targets=1 0x8000040/1"), "{out}");
    assert!(out.contains("Field Corroborated targets=1 from 0x3020 ABI-conditional (open-call preservation)"), "{out}");
    assert!(out.contains("store candidate 0x8000054/1 by 0x8000060/1 snapshot bb1.2 @0x8000064/1 writing 0x3020"), "{out}");
    assert!(!out.contains("0x8000044/1"), "{out}");
    Ok(())
}

#[test]
fn folded_computed_jump_does_not_match_its_predicated_fallthrough() -> TestResult {
    check_predicated_jump(false)
}

#[test]
fn decoded_predicated_fallthrough_does_not_attach_an_indirect_jump_to_the_guard() -> TestResult {
    check_predicated_jump(true)
}

fn check_predicated_jump(decoded_fallthrough: bool) -> TestResult {
    use ir_core::ast::Term;
    use ir_index::{Completeness, IndirectRecord, SiteKind, SiteOrigin};

    let entry = Address { context: arch_common::registers::gba::ARM, ..ENTRY };
    let bx = Address { pc: entry.pc + 4, ..entry };
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let discovery = ir_analysis::discover::discover(&[entry], &AAPCS, &[], limits, |address| {
        // The return address is overwritten: a jump, not a tail call.
        let word: u32 = if address == entry { 0xe3a0_e001 } // mov lr, #1
            else if address == bx { 0x112f_ff1e } // bxne lr
            else if decoded_fallthrough && address.pc == bx.pc + 4 { 0xe3a0_002a } // mov r0, #42
            else { return Ok(None); };
        Gba.lift(Window { address, bytes: &word.to_le_bytes() }).map(Some)
    }, None)?;
    let jump = discovery.indirect_jumps(entry).first().ok_or("missing computed jump provenance")?;
    assert_eq!(jump.source, Some(bx));
    let sha1 = "34".repeat(20);
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&sha1, "gba", "aapcs", Default::default()),
            ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_identity().entry = entry.into();
            fixture.edit_identity().blocks = discovery.bodies[&entry].function().blocks.len() as u32;
            fixture.edit_joined().indirect_sites = Some(vec![IndirectRecord {
                block: jump.block.map(|b| b.0), source: Some(bx.into()),
                kind: SiteKind::IndirectJump, origin: SiteOrigin::Constant, completeness: Completeness::Open,
                location: None, reason: None, targets: Vec::new(), evidence: Default::default(),
            }]);
            fixture
        }],
        ..Default::default()
    };
    let mut wire = Vec::new();
    snapshot.write(&mut wire)?;
    let index = CalleeIndex::read(wire.as_slice(), &sha1, "gba", "aapcs")?;
    for view in [IrView::Canonical, IrView::Unconditional] {
        let (function, provenance) = ir_analysis::view::prepare(
            discovery.bodies[&entry].function(), discovery.bodies[&entry].provenance(),
            &AAPCS, FrameContract::AbiPrivateLocals, view,
        )?;
        let mut fixed_exits = BTreeMap::new();
        for (&site, bundle) in &provenance {
            if let Site::Term(block) = site && bundle.first().is_some_and(|inst| inst.address == bx)
                && let Term::IndirectJump { context: Operand::Imm(_), target: Operand::Imm(target) } = &function.blocks[block.0 as usize].term
            {
                fixed_exits.insert(target.low_u64(), block);
            }
        }
        let taken = fixed_exits[&0];
        if decoded_fallthrough {
            assert!(provenance.iter().any(|(&site, bundle)| matches!(site, Site::Term(block)
                if matches!(function.blocks[block.0 as usize].term, Term::BranchIf { .. }))
                && bundle.first().is_some_and(|inst| inst.address == bx)));
        } else {
            assert!(fixed_exits.contains_key(&(bx.pc + 4)), "{fixed_exits:?}");
        }
        let functions = BTreeMap::from([(entry, function)]);
        let provenance = BTreeMap::from([(entry, provenance)]);
        let analysis = ir_analysis::analyze_with_provenance(&functions, &AAPCS, &provenance)?;
        let mut live = input(&discovery, &analysis);
        live.image.digest = Some(&sha1);
        live.supplements.index = Some(&index);
        live.functions = &functions;
        live.provenance = &provenance;
        live.view = view;
        let mut out = Vec::new();
        indexed::write_sites(&mut out, &live, entry)?;
        let out = String::from_utf8(out)?;
        let line = out.lines().find(|line| line.contains("0x8000004/0 IndirectJump")).ok_or("missing jump line")?;
        assert!(line.trim_start().starts_with(&format!("bb{} 0x8000004/0", taken.0)), "{out}");

        let mut json = Vec::new();
        crate::ir_json::write(&mut json, &live)?;
        let report: serde_json::Value = serde_json::from_slice(&json)?;
        let function = &report["functions"][0];
        let sites = &function["indexed_indirect_sites"];
        assert_eq!(sites[0]["kind"], "indirect_jump");
        let attached: Vec<_> = function["blocks"].as_array().ok_or("missing blocks")?.iter()
            .filter(|block| block.get("indexed_indirect_sites").is_some()).collect();
        assert_eq!(attached.len(), 1, "{attached:?}");
        assert_eq!(attached[0]["id"], taken.0);
        assert_eq!(&attached[0]["indexed_indirect_sites"], sites);
    }
    Ok(())
}

#[test]
fn guided_view_attaches_computed_and_trampoline_evidence_to_the_same_call() -> TestResult {
    check_call_attachments(false, 0x40)
}

#[test]
fn shared_call_provenance_never_attaches_sites_to_the_fixed_fallthrough() -> TestResult {
    check_call_attachments(true, 0x44)
}

#[test]
fn trampoline_attachment_requires_the_indexed_veneer_destination() -> TestResult {
    check_call_attachments(false, 0x44)
}

fn check_call_attachments(fallthrough: bool, veneer_offset: u64) -> TestResult {
    use ir_analysis::extract::destination;
    use ir_index::{CallEdge, Completeness, EdgeKind, IndirectRecord, SiteKind, SiteOrigin};

    let mut discovery = Discovery::default();
    let function = if fallthrough {
        "fn @fixture(%p: bv1) -> () {
            entry: br_if %p, taken, skipped
            taken:
                %target: bv32 = add 0x08000000:bv32, 64:bv32
                call 1:bv32, %target, done
            skipped: call 1:bv32, 0x08000044:bv32, done
            done: ret }"
    } else {
        "fn @fixture() -> () {
            entry:
                %target: bv32 = add 0x08000000:bv32, 64:bv32
                call 1:bv32, %target, done
            done: ret }"
    };
    let taken = BlockId(u32::from(fallthrough));
    let skip = BlockId(2);
    let bundle: ir_core::provenance::Bundle = vec![source(0x10), source(0x12)].into();
    let mut provenance = ir_core::provenance::Provenance::from([(Site::Term(taken), bundle.clone())]);
    use ir_core::provenance::{ExitRole, MachineOrigin, SiteOrigin as Origin};
    let original = |block| Origin::Original(MachineOrigin {
        window_address: at(0x10), original_local_site: Site::Term(block), phase: 0,
    });
    provenance.set_origin(Site::Term(taken), original(taken), Some(ExitRole::Call));
    if fallthrough {
        provenance.insert(Site::Term(skip), bundle);
        provenance.set_origin(Site::Term(skip), original(skip), Some(ExitRole::Fallthrough));
    }
    discovery.insert_standalone(ENTRY, parse(function)?, provenance)?;
    let canonical = discovery.bodies[&ENTRY].function();
    assert!(destination(&canonical.blocks[taken.0 as usize].term).is_none());
    assert!(discovery.folded_computed_calls(ENTRY).is_empty());

    let sha1 = "34".repeat(20);
    let index = Index { header: Header {
        semantic_contract: ir_index::SemanticContract::new(&sha1, "gba", "aapcs", Default::default()), ..Default::default()
    }, functions: vec![{
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = ENTRY.into();
        fixture.edit_joined().calls = vec![CallEdge {
        target: at(veneer_offset).into(), kind: EdgeKind::Direct, source: at(0x12).into(),
        reads: None, location: None, args: Vec::new(),
    }];
        fixture.edit_joined().indirect_sites = Some(
        [SiteKind::ComputedCall, SiteKind::TrampolineCall].into_iter().map(|kind| IndirectRecord {
            block: Some(0), source: Some(at(0x10).into()), kind, origin: SiteOrigin::Constant,
            completeness: Completeness::Corroborated, location: None, reason: None, targets: vec![at(0x60).into()],
            evidence: Default::default(),
        }).collect());
        fixture
    }], ..Default::default() };
    let index = CalleeIndex::from_snapshot(&index, &sha1, "gba", "aapcs")?;
    for view in [IrView::Canonical, IrView::FactGuided] {
        let prepared = ir_analysis::view::prepare_module(&discovery, &AAPCS, FrameContract::AbiPrivateLocals, view)?;
        if view == IrView::FactGuided {
            assert!(prepared.bodies[&ENTRY].function().blocks.iter().any(|b| destination(&b.term) == Some(at(0x40))));
        }
        let analysis = ir_analysis::analyze_with_provenance(&prepared, &AAPCS, &prepared)?;
        let mut input = input(&discovery, &analysis);
        input.view = view;
        input.image.digest = Some(&sha1);
        input.supplements.index = Some(&index);
        input.functions = &prepared;
        input.provenance = &prepared;
        let mut json = Vec::new();
        crate::ir_json::write(&mut json, &input)?;
        let report: serde_json::Value = serde_json::from_slice(&json)?;
        let function = &report["functions"][0];
        let sites = &function["indexed_indirect_sites"];
        assert_eq!(sites.as_array().ok_or("missing function sites")?.len(), 2);
        let attached: Vec<_> = function["blocks"].as_array().ok_or("missing blocks")?.iter()
            .filter(|b| b.get("indexed_indirect_sites").is_some()).collect();
        if fallthrough && view == IrView::FactGuided {
            assert!(attached.is_empty(), "{attached:?}");
        } else {
            assert_eq!(attached.len(), 1, "{attached:?}");
            if view == IrView::Canonical { assert_eq!(attached[0]["id"], taken.0); }
            let expected = if view == IrView::FactGuided && veneer_offset == 0x40 {
                sites.clone()
            } else { serde_json::json!([sites[0]]) };
            assert_eq!(attached[0]["indexed_indirect_sites"], expected);
        }
    }
    Ok(())
}
