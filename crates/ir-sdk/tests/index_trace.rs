//! V2 observations are independent of static proof authority.
#![forbid(unsafe_code)]
use ir_sdk::{
    index::{
        IndexBuildRequest,
        trace::{
            self, AuditStatus, Coordinates, DiffFormat, Trace, TraceAuditRequest, TraceDiffRequest,
            WitnessStatus,
        },
    },
    prelude::{Elf64, Program},
};
use serde_json::json;

const HOST: &[u8] = include_bytes!("../../../tests/fixtures/link/host.elf");
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[test]
fn trace_audit_v2_refuses_cross_isa_stale_versions_and_zero_count_witnesses() -> Result<()> {
    let base = 0x400000;
    let host =
        Program::<Elf64>::from_elf_bytes_at(HOST.to_vec(), ir_image::PlacementRequest::at(base))?;
    let index = IndexBuildRequest::new(&host).build()?.artifact;
    let capture = |arch: &str, module_base: u64| {
        json!({
            "trace_version":2,"image_sha1":host.digest(),"arch":arch,"module_base":module_base,
            "records":[{"kind":"edge","edge_kind":trace::EdgeKind::IndirectCall,
                "src_rva":0x1000,"src_context":0,"dst_rva":0x1004,"dst_context":0,"count":1}]
        })
        .to_string()
    };
    let refusal = |trace: &Trace| {
        trace::trace_audit(TraceAuditRequest {
            index: &index,
            trace,
        })
        .err()
        .expect("invalid witness")
        .to_string()
    };
    for arch in ["gba", "mips"] {
        let foreign = Trace::parse(&capture(arch, base), host.digest(), base)?.bind_isa(arch)?;
        assert!(refusal(&foreign).contains("trace architecture mismatch"));
    }
    let mut trace =
        Trace::parse(&capture("x86", 0x60000000), host.digest(), base)?.bind_isa("x86")?;
    let report = trace::trace_audit(TraceAuditRequest {
        index: &index,
        trace: &trace,
    })?;
    assert_eq!(report.counts.unmatched_site, 1);
    for version in [0, 1, 3] {
        trace.trace_version = version;
        assert!(
            trace::trace_audit(TraceAuditRequest {
                index: &index,
                trace: &trace
            })
            .is_err()
        );
    }
    trace.trace_version = 2;
    *trace
        .edges
        .get_mut(&(base + 0x1000))
        .expect("source")
        .values_mut()
        .next()
        .expect("edge") = 0;
    assert!(refusal(&trace).contains("count"));
    Ok(())
}

#[test]
fn relocated_v2_witness_checks_static_and_runtime_endpoints_independently() -> Result<()> {
    let host = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let parse = |runtime: u64, image_base: u64| {
        Trace::parse(&json!({"trace_version":2,"image_sha1":host.digest(),
        "arch":"x86","module_base":runtime,"records":[{"kind":"call_sample","site_rva":1,"callee_rva":4,"regs":{"rsp":0x8000}}]
    }).to_string(),host.digest(),image_base)
    };
    let last = u64::MAX - 4;
    let valid = parse(last, last)?.bind_isa("x86")?;
    assert_eq!(valid.call_samples[&(last + 1)][0].callee, u64::MAX);
    assert!(
        parse(last + 1, 0)
            .expect_err("runtime overflow")
            .contains("runtime address space")
    );
    assert!(
        parse(0, last + 1)
            .expect_err("static overflow")
            .contains("static address space")
    );
    Ok(())
}

#[test]
fn trace_audit_v2_accepts_machine_target_and_reports_discrepancy() -> Result<()> {
    let host = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let index = IndexBuildRequest::new(&host).build()?.artifact;
    let (owner, call) = index
        .functions
        .iter()
        .find_map(|f| {
            f.joined()
                .calls
                .iter()
                .find(|e| e.kind == ir_index::EdgeKind::Direct)
                .map(|call| (f, call))
        })
        .expect("host machine call");
    let actual = owner
        .call_facts()
        .redirects
        .iter()
        .find(|r| r.0 == call.source)
        .map_or(call.target, |r| r.2);
    let base = index.header.semantic_contract.placement.load_base();
    for (observed, status, witness) in [
        (actual.1, AuditStatus::Ok, WitnessStatus::MatchedClosed),
        (
            actual.1 + 1,
            AuditStatus::Discrepancy,
            WitnessStatus::Discrepancy,
        ),
    ] {
        let capture=json!({"trace_version":2,"image_sha1":host.digest(),"arch":"x86","module_base":"0x60000000","records":[
            {"kind":"call_sample","owner_rva":owner.entry.1-base,"site_rva":call.source.1-base,"callee_rva":observed-base,"regs":{"rsp":0x8000}}
        ]}).to_string();
        let trace = Trace::parse(&capture, host.digest(), base)?.bind_isa("x86")?;
        let report = trace::trace_audit(TraceAuditRequest {
            index: &index,
            trace: &trace,
        })?;
        assert_eq!(report.status, status);
        assert_eq!(report.edges.len(), 1);
        assert_eq!(report.edges[0].status, witness);
        assert_eq!(report.edges[0].owner, Some(owner.entry));
        assert!(report.edges[0].root_witnessed);
        assert_eq!(
            report.counts.discrepancies,
            usize::from(observed != actual.1)
        );
        let wire = serde_json::to_value(&report)?;
        let mut text = Vec::new();
        report.write_text(&mut text)?;
        if observed != actual.1 {
            assert_eq!(wire["status"], "discrepancy");
            assert!(String::from_utf8(text)?.contains("callee disagrees with machine call target"));
        } else {
            assert_eq!(wire["status"], "ok");
            assert_eq!(report.counts.matched_closed, 1);
        }
        println!(
            "trace-audit v2: status={status:?}, counts={:?}",
            report.counts
        );
        let wrong = Trace::parse(&capture, host.digest(), base + 1)?.bind_isa("x86")?;
        assert!(
            trace::trace_audit(TraceAuditRequest {
                index: &index,
                trace: &wrong
            })
            .is_err()
        );
    }
    Ok(())
}

#[test]
fn trace_import_and_diff_preserve_observations_without_promoting_unknowns() -> Result<()> {
    let host = Program::<Elf64>::from_elf_bytes(HOST.to_vec())?;
    let index = IndexBuildRequest::new(&host).build()?.artifact;
    let site = index
        .functions
        .iter()
        .find(|f| f.name == "host_visit")
        .expect("host_visit");
    let target = index
        .functions
        .iter()
        .find(|f| f.name == "bump")
        .expect("bump");
    let row = |destination, count| {
        json!({"site":format!("{:#x}",site.entry.1),"owner":format!("{:#x}",site.entry.1),"target":format!("{destination:#x}"),"count":count}).to_string()
    };
    let input = row(target.entry.1, 3);
    let imported = trace::import_jsonl(&host, &input)?;
    assert_eq!(imported.record_count, 1);
    assert_eq!(imported.trace.trace_version, 2);
    assert!(trace::import_jsonl(&host, &row(target.entry.1, 0)).is_err());
    assert!(trace::import_jsonl(&host, &row(1, 1)).is_err());
    assert!(trace::import_jsonl(&host, " ").is_err());
    let audit = trace::trace_audit(TraceAuditRequest {
        index: &index,
        trace: &imported.trace,
    })?;
    assert_eq!(audit.counts.unmatched_site, 1);
    assert!(site.machine().effects.unknown_call);
    let encoded = std::str::from_utf8(&imported.encoded)?;
    let include = [encoded];
    let diff = trace::trace_diff(TraceDiffRequest {
        include: &include,
        exclude: &[],
        index: Some(&index),
        min_hits: 2,
    })?;
    assert_eq!(diff.header.coordinates, Coordinates::Static);
    let (edge, &hits) = diff
        .inventory
        .edges
        .first_key_value()
        .expect("observed transfer");
    assert_eq!(hits, 3);
    assert_eq!(edge.site.exact(), Some(site.entry));
    assert_eq!(edge.target.exact(), Some(target.entry));
    let mut bytes = Vec::new();
    diff.write(DiffFormat::Json, &mut bytes)?;
    let doc: serde_json::Value = serde_json::from_slice(&bytes)?;
    assert_eq!(doc["indirect_edges"][0]["hits"], 3);
    let subtracted = trace::trace_diff(TraceDiffRequest {
        include: &include,
        exclude: &include,
        index: None,
        min_hits: 1,
    })?;
    assert_eq!(subtracted.header.coordinates, Coordinates::Rva);
    assert!(subtracted.inventory.edges.is_empty());
    Ok(())
}
