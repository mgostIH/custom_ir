//! Record-level replay of a specialized function against its original cartridge.
#![forbid(unsafe_code)]

use ir_analysis::project::Project;
use ir_core::ast::{Bits, RegId, Width};
use ir_sdk::{
    Gba, Program,
    eval::{EvaluationRecord, GuestEvalSpec, eval_image_ir, execute_eval},
    inspect::{
        InspectionFormat, InspectionOptions, InspectionResources, Specialization, inspect_image,
    },
};
use serde_json::json;

type Test = Result<(), Box<dyn std::error::Error>>;

#[test]
fn residual_guest_records_preserve_thumb_return_and_interworking_fault() -> Test {
    enum Entry {
        Thumb,
        ArmToThumb,
    }
    for (mode, input, thumb) in [
        // push; ldr; bl to adds/bx; pop; data at +0x14.
        (
            Entry::Thumb,
            0x0800_0114,
            &[
                0xb510u16, 0x6800, 0xf000, 0xf804, 0xbd10, 0, 0, 0, 0x3001, 0x4770, 0x5678, 0x1234,
            ][..],
        ),
        // Enter from ARM, return from a Thumb BL into a faulting Thumb ldr.
        (
            Entry::ArmToThumb,
            0x0090_0000,
            &[0xf000u16, 0xf802, 0x6800, 0x4770, 0x4770][..],
        ),
    ] {
        let mut bytes = vec![0; 0x100];
        if matches!(mode, Entry::ArmToThumb) {
            bytes.extend(
                [0xe28f_3001u32, 0xe12f_ff13]
                    .into_iter()
                    .flat_map(u32::to_le_bytes),
            );
        }
        bytes.extend(thumb.iter().flat_map(|w| w.to_le_bytes()));
        let program = Program::<Gba>::from_gba_bytes(
            bytes,
            None,
            ir_image::AdmissionPolicy::AllowRawCartridge,
        )?;
        let image = program.image();
        let mut query = Specialization::default();
        let entry = match mode {
            Entry::Thumb => {
                query.closed_image = true;
                query.add("r0=0x08000114")?;
                program.thumb_function(0x0800_0100)?.address()
            }
            Entry::ArmToThumb => program.arm_function(0x0800_0100)?.address(),
        };
        // A computed BX target isn't an admitted executable window of a
        // raw cartridge. Declare both contexts as in the original replay.
        let project = if matches!(mode, Entry::ArmToThumb) {
            Some(Project {
                manifest: serde_json::from_value(json!({
                    "version":1,"sha1":image.digest(),"isa":"gba","abi":"aapcs",
                    "code":[{"context":0,"start":0x0800_0100,"end":0x0800_0108},
                            {"context":1,"start":0x0800_0108,"end":0x0800_0112}]
                }))?,
                entries: [(entry, "mixed".into())].into(),
                targets: Vec::new(),
                annotations: Default::default(),
                receipt_package: None,
                contracts: Default::default(),
                linked_libraries: Vec::new(),
            })
        } else {
            None
        };
        let ir = inspect_image(
            image,
            entry,
            &InspectionOptions {
                format: InspectionFormat::Ir,
                resources: InspectionResources {
                    project: project.as_ref(),
                    ..Default::default()
                },
                specialize: Some(query),
                ..Default::default()
            },
        )?;
        let spec = GuestEvalSpec {
            entry,
            registers: [(RegId(0), Bits::from_u64(Width::B32, input))].into(),
            ..Default::default()
        };
        let native = execute_eval(image, spec.clone(), None)?;
        let replay = eval_image_ir(image, spec.clone(), &ir, Default::default())?;
        let native = EvaluationRecord::guest(image, &native)?.into_record();
        let replay = EvaluationRecord::guest(image, &replay)?.into_record();
        assert_eq!(native["verdict"], replay["verdict"], "{ir}");
        assert_eq!(native["final_regs"], replay["final_regs"], "{ir}");
        match mode {
            Entry::Thumb => {
                assert_eq!(native["verdict"]["kind"], "Returned");
                assert_eq!(native["final_regs"]["r0"], "0x12345679");
            }
            Entry::ArmToThumb => {
                assert_eq!(native["verdict"]["pc"], json!([1, 0x0800_010c]));
                assert!(
                    ir.contains("0x8000108/ctx1") && ir.contains("0x800010c/ctx1"),
                    "{ir}"
                );
                let wrong = ir.replace("/ctx1", "/ctx2");
                assert!(eval_image_ir(image, spec, &wrong, Default::default()).is_err());
            }
        }
    }
    Ok(())
}
