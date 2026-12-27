//! N64 delayed control and O32 result observations through specialization.
use ir_core::ast::{Bits, RegId, Width};
use ir_sdk::{
    N64, Program,
    eval::{EvalResult, EvalStop, GuestEvalSpec, eval_image_ir, execute_eval},
    inspect::{
        InspectionFormat, InspectionOptions, SliceDirection, SliceQuery, Specialization,
        inspect_image,
    },
};
use serde_json::Value;

type Test<T = ()> = Result<T, Box<dyn std::error::Error>>;
const ENTRY: u64 = 0xffff_ffff_8000_4200;

fn program(words: &[u32]) -> Test<Program<N64>> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&(ENTRY as u32).to_be_bytes());
    image.extend(words.iter().flat_map(|w| w.to_be_bytes()));
    Ok(Program::<N64>::from_n64_bytes(image)?)
}

fn replay(program: &Program<N64>, spec: GuestEvalSpec, ir: &str) -> Test<EvalResult> {
    let native = execute_eval(program.image(), spec.clone(), None)?;
    let replay = eval_image_ir(program.image(), spec, ir, Default::default())?;
    assert_eq!(native.stop, replay.stop, "{ir}");
    assert_eq!(native.defined_registers(), replay.defined_registers());
    Ok(native)
}

#[test]
fn inspect_n64_backward_return_includes_delay_slot_result_write() -> Test {
    // jr $ra; addiu $v0, $zero, 0x1234
    let p = program(&[0x03e0_0008, 0x2402_1234])?;
    let entry = p.fr0_function(ENTRY)?.address();
    let slice = InspectionOptions {
        direction_slice: Some(SliceQuery::new(SliceDirection::Backward, "return".into())?),
        format: InspectionFormat::SliceJson,
        ..Default::default()
    };
    let report: Value = serde_json::from_str(&inspect_image(p.image(), entry, &slice)?)?;
    let sites = report["retained_sites"].as_array().ok_or("missing sites")?;
    assert!(
        sites
            .iter()
            .any(|row| row["text"] == "write_reg[$v0, bv64] 0x0000000000001234:bv64"),
        "{report}"
    );
    assert_eq!(report["entry"]["pc"], format!("{ENTRY:#x}"));
    let mut query = Specialization::default();
    query.add("$a0=1")?;
    let options = InspectionOptions {
        format: InspectionFormat::IrJson,
        specialize: Some(query),
        ..Default::default()
    };
    let result: Value = serde_json::from_str(&inspect_image(p.image(), entry, &options)?)?;
    assert_eq!(result["contracts"]["memory"], "PreciseFaults");
    assert_eq!(result["module"], "n64");
    assert_eq!(result["isa"], "mips");
    assert_eq!(result["abi"], "o32");
    Ok(())
}

#[test]
fn n64_bounded_pruning_discloses_each_active_machine_assumption() -> Test {
    let p = program(&[0x03e0_0008, 0x2402_1234])?;
    let entry = p.fr0_function(ENTRY)?.address();
    for (aligned, immutable, expected) in [
        (true, false, vec!["assume-aligned-loads"]),
        (false, true, vec!["n64-immutable-payload"]),
        (
            true,
            true,
            vec!["assume-aligned-loads", "n64-immutable-payload"],
        ),
    ] {
        let options = InspectionOptions {
            format: InspectionFormat::PseudoJson,
            smt_prune: true,
            assume_aligned_loads: aligned,
            n64_immutable_payload: immutable,
            ..Default::default()
        };
        let doc: Value = serde_json::from_str(&inspect_image(p.image(), entry, &options)?)?;
        let proof = &doc["functions"][0]["proof"];
        assert_eq!(proof["status"], "Incomplete");
        assert_eq!(proof["completeness"], "Partial");
        assert_eq!(proof["validity"], "Conditional");
        assert_eq!(proof["premises"], serde_json::json!(expected));
    }
    Ok(())
}

#[test]
fn closed_boot_payload_specializes_big_endian_load_and_replays() -> Test {
    // Save ra in t0. Load the word in the call delay slot, resume at jr t0.
    let p = program(&[
        0x03e0_4021,
        0x0c00_1085,
        0x8c82_0000,
        0x0100_0008,
        0,
        0x2442_0001,
        0x03e0_0008,
        0,
        0x1234_5678,
    ])?;
    let entry = p.fr0_function(ENTRY)?.address();
    let mut query = Specialization::default();
    query.closed_image = true;
    query.add("$a0=0xffffffff80004220")?;
    let mut options = InspectionOptions {
        format: InspectionFormat::Ir,
        specialize: Some(query),
        ..Default::default()
    };
    let mutable = inspect_image(p.image(), entry, &options)?;
    assert!(mutable.contains("pruned_reads=0"), "{mutable}");
    options.n64_immutable_payload = true;
    let ir = inspect_image(p.image(), entry, &options)?;
    assert!(ir.contains("pruned_reads=1"), "{ir}");
    let spec = GuestEvalSpec {
        entry,
        include_initial_data: true,
        registers: [(RegId(4), Bits::from_u64(Width::B64, ENTRY + 32))].into(),
        ..Default::default()
    };
    let result = replay(&p, spec, &ir)?;
    assert_eq!(result.stop, EvalStop::Returned);
    assert_eq!(
        result.registers[&RegId(2)],
        Bits::from_u64(Width::B64, 0x12345679)
    );
    Ok(())
}

#[test]
fn word_abi_opaque_identity_replays() -> Test {
    // daddu t0,s0,zero; jr ra; nop
    let p = program(&[0x0200_402d, 0x03e0_0008, 0, 0, 0, 0, 0])?;
    let entry = p.fr0_function(ENTRY)?.address();
    let mut query = Specialization::default();
    query.closed_image = true;
    let options = InspectionOptions {
        format: InspectionFormat::Ir,
        specialize: Some(query),
        ..Default::default()
    };
    let ir = inspect_image(p.image(), entry, &options)?;
    let result = replay(
        &p,
        GuestEvalSpec {
            entry,
            ..Default::default()
        },
        &ir,
    )?;
    assert!(matches!(result.stop, EvalStop::UnmodeledEvent { .. }));
    Ok(())
}
