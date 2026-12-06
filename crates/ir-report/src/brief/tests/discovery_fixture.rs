use super::*;
use ir_analysis::discover::{IndirectRequest, IndirectResolver, IndirectTargets, ResolverProofKind};

#[test]
fn limited_target_groups_sites_but_preserves_each_caller_and_raw_witness() -> TestResult {
    let limits = Limits { max_functions: 2, ..Limits::default() };
    let discovery = ir_analysis::discover::discover(&[ENTRY, at(0x10)], &AAPCS, &[], limits, |address| {
        let bytes: &[u8] = match address.pc - ENTRY.pc {
            0 => &[0x00, 0xf0, 0x10, 0xf8],
            4 => &[0x00, 0xf0, 0x0e, 0xf8],
            0x10 => &[0x00, 0xf0, 0x08, 0xf8],
            8 | 0x14 => &[0x00, 0x47],
            _ => return Ok(None),
        };
        Gba.lift(Window { address, bytes }).map(Some)
    }, None)?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery.functions, &AAPCS, &discovery.provenance)?;
    let names = BTreeMap::from([(ENTRY, "first".into()), (at(0x10), "second".into()), (at(0x24), "callee".into())]);
    let input = Input {
        limits,
        supplements: Supplements { names: Some(&names), ..Default::default() },
        ..input(&discovery, &analysis)
    };
    let mut brief = Vec::new();
    discovery::write(&mut brief, &input)?;
    let mut repeated = Vec::new();
    discovery::write(&mut repeated, &input)?;
    assert_eq!(brief, repeated);
    let brief = String::from_utf8(brief)?;
    let mut targets = brief.lines().filter(|line| line.starts_with("  target "));
    let target = targets.next().ok_or("missing limited target")?;
    for witness in [
        "0x8000024/1 \"callee\" (body unavailable)",
        "\"first\" @0x8000002/1", "\"second\" @0x8000012/1",
    ] {
        assert!(target.contains(witness), "{target}");
    }
    assert_eq!(target.matches("(2 sites)").count(), 1, "{target}");
    assert_eq!(target.matches("direct-call").count(), 2, "{target}");
    assert_eq!(target.matches("function limit").count(), 2, "{target}");
    assert_eq!(targets.next(), None);
    let mut raw = Vec::new();
    crate::dossier::write(&mut raw, &input)?;
    let raw = String::from_utf8(raw)?;
    let mut pcs: Vec<_> = raw.lines()
        .map(serde_json::from_str::<serde_json::Value>).collect::<Result<Vec<_>, _>>()?
        .into_iter().filter(|row| row["kind"] == "edge" && row["target"]["pc"] == "0x8000024")
        .map(|row| row["source"]["pc"].as_str().expect("source PC").to_owned()).collect();
    pcs.sort_unstable();
    assert_eq!(pcs, ["0x8000002", "0x8000006", "0x8000012"]);
    Ok(())
}

#[test]
fn compact_target_keeps_static_sat_and_dynamic_evidence_separate() -> TestResult {
    struct Sat;
    impl IndirectResolver for Sat {
        fn proof_kind(&self) -> ResolverProofKind { ResolverProofKind::SatProjection }
        fn resolve(&mut self, req: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
            assert_eq!(req.source, at(0x10));
            Ok(IndirectTargets { targets: vec![at(0x20)], exhaustive: true, stopped: None })
        }
    }

    let mut observed = ObservedTargets::default();
    for offset in [2, 0x10] {
        observed.insert(at(offset), at(0x20), ObservedTargetKind::SameFunction);
    }
    let literal = ((at(0x20).pc | 1) as u32).to_le_bytes();
    let discovery = ir_analysis::discover::discover_with_observed(
        &[ENTRY, at(0x10)], &AAPCS, &[(at(4).pc, &literal)], Limits::default(), |address| {
            let bytes: &[u8] = match address.pc - ENTRY.pc {
                0 => &[0x00, 0x48], // load immutable literal into r0
                2 | 0x10 => &[0x00, 0x47], // bx r0
                0x20 => &[0x70, 0x47], // bx lr
                _ => return Ok(None),
            };
            Gba.lift(Window { address, bytes }).map(Some)
        }, Some(&mut Sat), &observed,
    )?;
    let analysis = ir_analysis::analyze_with_provenance(&discovery.functions, &AAPCS, &discovery.provenance)?;
    let mut brief = Vec::new();
    discovery::write(&mut brief, &input(&discovery, &analysis))?;
    let brief = String::from_utf8(brief)?;
    let target = brief.lines().find(|line| line.starts_with("  target 0x8000020/1:")).ok_or("missing shared target")?;
    for (source, evidence) in [
        ("@0x8000002/1", "ROM-candidate/exhaustive"),
        ("@0x8000010/1", "SAT-exhaustive"),
    ] {
        let group = target.split(';').find(|group| group.contains(source)).ok_or("missing evidence group")?;
        assert!(group.contains(evidence) && group.contains("observed-guard"), "{group}");
    }
    assert!(!target.contains("body unavailable"), "{target}");
    Ok(())
}

#[test]
fn hardware_names_apply_to_observed_absolute_widths_and_overlap_is_hex() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.functions.insert(ENTRY, parse("fn @key_registers() -> () {
        entry:
            %keys: bv16 = read_mem[bv16, le, align=2] 0x04000130:bv32
            write_mem[bv32, le, align=4] 0x04000130:bv32, 0:bv32
            ret
    }")?);
    let analysis = ir_analysis::analyze(&discovery.functions, &AAPCS)?;
    let hardware = |addr, width: Width| {
        (addr == 0x04000130).then(|| arch_gba::hardware::Label(addr as u32, width.bits().div_ceil(8)).to_string())
    };
    let input = Input { supplements: Supplements { hardware: Some(&hardware), ..Default::default() }, ..input(&discovery, &analysis) };
    let mut brief = Vec::new();
    write(&mut brief, &input)?;
    let brief = String::from_utf8(brief)?;
    let globals = brief.split("Global accesses").nth(1).ok_or("missing globals")?
        .split("\n\n").next().ok_or("missing global observations")?;
    for (width, direction, labels) in [("bv16", "R=1", &["KEYINPUT"][..]), ("bv32", "W=1", &["KEYINPUT", "KEYCNT"][..])] {
        let line = globals.lines().find(|line| line.contains(&format!("0x4000130:{width}"))).ok_or("missing hardware access")?;
        assert!(line.contains(direction) && labels.iter().all(|label| line.contains(label)), "{line}");
    }
    assert!(globals.contains("coordinate overlap [0x4000130,0x4000134)"), "{globals}");
    Ok(())
}
