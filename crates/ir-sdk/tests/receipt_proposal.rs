#![cfg(all(feature = "live", target_os = "linux", target_arch = "x86_64"))]
#[path = "runtime_support/elf.rs"]
mod runtime_elf;
use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest, admit};
use ir_protocol::{
    Completeness, Coord, Epoch, EventPayload, ImageContract, Placement, ProbeId, RuntimeEvent,
    TransferKind,
};
use ir_runtime::journal::EventJournal;
use ir_workbench::evidence::{
    proof::{AxiomSpec, Coordinate, ProposeRequest, render_proposal},
    propose, select,
};
use serde_json::json;
#[test]
fn pie_binding_translates_all_coordinates_and_refuses_edited_mapping()
-> Result<(), Box<dyn std::error::Error>> {
    let path = std::env::temp_dir().join(format!("proposal-pie-{}.elf", std::process::id()));
    runtime_elf::build(&path, true);
    let mut raw = std::fs::read(&path)?;
    std::fs::remove_file(path)?;
    let original = ir_image::elf::Executable::load(&raw, Some(0))?;
    let symbol = |name| {
        original
            .functions
            .iter()
            .find(|(_, (n, _))| n == name)
            .expect("symbol")
            .0
            .pc
    };
    let owner = symbol("sample");
    let target = symbol("marker");
    let other = symbol("add_value");
    let runtime_base = 0x7000_0000u64;
    let mut spans = ir_sdk::live::linux::parse_elf64_load_spans(&raw)?.mapping_spans;
    for span in &mut spans {
        span.start += runtime_base;
    }
    let offset = original
        .file_offset_of(arch_common::StaticVa(owner))
        .expect("sample bytes")
        .get() as usize;
    raw[offset..offset + 4].copy_from_slice(&[0x90, 0xff, 0xd0, 0xc3]); // nop; call *rax; ret
    let image = admit(
        ImageSource::Elf(&raw),
        PlacementRequest::at(0),
        AdmissionPolicy::default(),
    )?;
    let contract = ImageContract {
        target: image.target(),
        sha1: image.digest().parse()?,
        placement: Placement {
            static_base: 0,
            runtime_base,
            mapping_spans: spans,
        },
    };
    let coord = |addr| Coord { context: 0, addr };
    let row = RuntimeEvent {
        epoch: Epoch(1),
        probe_id: ProbeId(7),
        payload: EventPayload::Transfer {
            src: coord(owner + 1),
            owner: Some(coord(owner)),
            dst: coord(target).into(),
            kind: TransferKind::IndirectCall,
            vptr: None,
            vptr_offset: None,
        },
    };
    let mut journal = EventJournal::from_events_with_attestation(
        contract,
        ir_protocol::AttestationReport::verified_interval(0),
        vec![row.clone()],
        Completeness::Complete,
    )?;
    let out = render_proposal(
        &propose(select(&journal, Default::default())?, &image)?,
        None,
    )?;
    let elf = ir_image::elf::Executable::load(&raw, None)?;
    assert_eq!(elf.base, 0x5555_5555_4000);
    let entry = coord(elf.base + owner).into();
    let program = ir_workbench::claim::receipts::x86_program(&elf, &raw, entry, ir_sdk::MxcsrPolicy::Checked, 64)
        .map_err(|e| e.to_string())?;
    let bind = |doc| {
        serde_json::from_value::<ProposeRequest>(doc)
            .expect("proposal")
            .bindings(&program, &elf)
    };
    let file = bind(out.clone())?;
    let site = Coordinate::from(coord(elf.base + owner + 1));
    assert_eq!(file.sites[0].call, Some(site));
    let AxiomSpec::ConditionalDispatch {
        site: bound,
        targets,
        ..
    } = &file.axioms[0]
    else {
        panic!("dispatch")
    };
    assert_eq!(*bound, site);
    assert_eq!(targets, &[Coordinate::from(coord(elf.base + target))]);
    let checkpoint = ir_protocol::CheckpointId(1);
    journal.checkpoint(checkpoint)?;
    journal.restore(checkpoint)?;
    let mut repeated = row;
    repeated.epoch = Epoch(2);
    let mut distinct = repeated.clone();
    distinct.epoch = Epoch(3);
    let EventPayload::Transfer { dst, .. } = &mut distinct.payload else {
        unreachable!()
    };
    *dst = coord(other).into();
    journal.append(vec![repeated, distinct], None, Completeness::Complete, None)?;
    let branched = render_proposal(
        &propose(select(&journal, Default::default())?, &image)?,
        None,
    )?;
    assert_eq!(branched["dispatches"][0]["occurrences"], json!([2]));
    assert_eq!(branched["dispatches"][1]["occurrences"], json!([4, 5]));
    let merged = bind(branched)?;
    assert_eq!((merged.sites.len(), merged.axioms.len()), (1, 1));
    let AxiomSpec::ConditionalDispatch { targets, .. } = &merged.axioms[0] else {
        panic!("dispatch")
    };
    assert_eq!(
        targets,
        &[
            Coordinate::from(coord(elf.base + target)),
            Coordinate::from(coord(elf.base + other))
        ]
    );
    for invalid in ["0xffffffffffffffff", "0x800000000000"] {
        let mut bad = out.clone();
        bad["dispatches"][0]["targets"][0]["addr"] = json!(invalid);
        assert!(bind(bad).is_err());
    }
    let mut bad = out;
    let len = bad["image"]["mapping_spans"][0]["len"]
        .as_u64()
        .expect("span");
    bad["image"]["mapping_spans"][0]["len"] = json!(len + 1);
    assert!(bind(bad).is_err());
    Ok(())
}
