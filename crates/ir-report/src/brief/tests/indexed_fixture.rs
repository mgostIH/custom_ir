use super::*;
use ir_index::{Access, FunctionSummary, Header, Index, ObjectName};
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
    let analysis = ir_analysis::analyze_with_provenance(&found.functions, &AAPCS, &found.provenance)?;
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
        base, offset, width: 16, address_bits: 32, arithmetic: "native".into(), ..Access::default()
    };
    let cell = |base| Access { cell: true, cell_width: Some(32), write: true, ..direct(base, 8) };
    let object = |base, size, name: &str| ObjectName { base, size, name: name.into() };
    let snapshot = Index {
        header: Header {
            sha1: project.manifest.sha1.clone(), isa: "gba".into(), abi: "aapcs".into(), view: "canonical".into(),
            ..Header::default()
        },
        functions: vec![FunctionSummary {
            entry: target.into(), name: "SnapshotCallee".into(),
            accesses: vec![
                direct(BASE, 0), direct(BASE, 2), direct(BASE, 3), direct(BASE, 8), direct(KEYS - 2, 2),
                cell(CELL), cell(KEYS),
                Access { stride: 8, bounds: Some((0, 3)), ..direct(BASE, 2) },
            ],
            ..FunctionSummary::default()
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
