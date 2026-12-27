use std::{collections::BTreeMap, io::Write};

use arch_gba::{
    bus::{Region, region},
    hardware::Label,
};
use ir_analysis::{
    value::{SaturationCounts, compare_saturation},
    view::IrView,
};
use ir_core::{
    ast::{Function, Width},
    verify::verify,
};
use ir_index::HardwareLookup;
use ir_passes::{ReadOnlyImage, saturate, simplify};
use ir_report::{dossier, dossier::Input, dossier::Supplements};
use ir_sat::dossier::sample_facts;

use arch_common::MachineTarget;

pub(super) fn hardware(address: u32) -> bool {
    matches!(
        region(address),
        Region::Io | Region::Palette | Region::Vram | Region::Oam | Region::GamePakSave
    )
}

fn gba_label(address: u64, width: Width) -> Option<String> {
    let address = u32::try_from(address)
        .ok()
        .filter(|&address| hardware(address))?;
    Some(Label(address, width.bits().div_ceil(8)).to_string())
}

pub(super) fn hardware_map(target: MachineTarget) -> Option<&'static HardwareLookup<'static>> {
    if target.profile().isa() == arch_common::Isa::Gba {
        Some(&gba_label)
    } else {
        None
    }
}

pub fn indexed_hardware(isa: &str) -> Option<ir_index::driver::HardwareNames<'static>> {
    fn register(name: &str) -> Option<(u64, u64)> {
        arch_gba::hardware::REGISTERS
            .iter()
            .find(|r| r.name == name || r.name.split('/').any(|alias| alias == name))
            .map(|r| (u64::from(r.address), u64::from(r.bytes)))
    }
    (isa == "gba").then_some(ir_index::driver::HardwareNames {
        label: &gba_label,
        resolve_register: &register,
    })
}

fn fact_guided_counts(canonical: &Function, guided: &Function) -> Result<SaturationCounts, String> {
    // The reported body already has exact sources; derive only the missing
    // unconditional alternative from the canonical artifact.
    let count = |body: &Function| body.blocks.iter().map(|b| b.insts.len()).sum();
    let mut unconditional = canonical.clone();
    saturate::saturate(&mut unconditional)?;
    simplify::simplify(&mut unconditional)?;
    verify(&unconditional)?;
    Ok(SaturationCounts {
        canonical: count(canonical),
        unconditional: count(&unconditional),
        guided: count(guided),
    })
}

pub(super) fn write(out: &mut impl Write, input: Input<'_>) -> Result<(), String> {
    let mut saturation = BTreeMap::new();
    let mut sat = Vec::new();
    let image = ReadOnlyImage::new(input.image.readonly)?;
    for (&function, body) in input.functions {
        let counts = match input.view {
            IrView::Canonical => Some(compare_saturation(body)?),
            IrView::FactGuided => Some(fact_guided_counts(
                input.discovery.bodies[&function].function(),
                body,
            )?),
            IrView::Clean { .. } | IrView::Unconditional => None,
        };
        if let Some(counts) = counts {
            saturation.insert(function, counts);
        }
        sat.extend(sample_facts(function, body, input.analysis, &image)?);
    }
    let supplements = Supplements {
        saturation: matches!(input.view, IrView::Canonical | IrView::FactGuided)
            .then_some(&saturation),
        sat: &sat,
        ..input.supplements
    };
    dossier::write(
        out,
        &Input {
            supplements,
            ..input
        },
    )
    .map_err(|error| error.to_string())
}

#[cfg(test)]
pub(super) fn rows(out: &[u8]) -> Vec<serde_json::Value> {
    std::str::from_utf8(out)
        .expect("dossier uses UTF-8")
        .lines()
        .map(|line| {
            let row =
                serde_json::from_str::<serde_json::Value>(line).expect("one JSON object per line");
            assert!(row.is_object());
            row
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::abi::AAPCS;
    use arch_common::abi::SYSV;
    use arch_common::registers::gba::THUMB;
    use arch_common::registers::x86::LONG;
    use arch_common::{Abi, Lifter, Window};
    use arch_gba::Gba;
    use arch_x86::assume_canonical_memory_and_control_targets;
    use ir_analysis::{
        analyze_with_readonly,
        discover::{Limits, discover},
        frame::FrameContract,
    };
    use ir_core::provenance::Address;
    use ir_passes::MemoryContract;
    use ir_report::{dossier::FORMAT, dossier::Image, dossier::ImageMapping};

    fn render(
        target: MachineTarget,
        abi: &Abi<'_>,
        lifter: impl Lifter,
        entry: Address,
        code: &[u8],
        align: u64,
        readonly: &[(u64, &[u8])],
    ) -> Result<Vec<u8>, String> {
        let limits = Limits::default();
        let discovery = discover(
            &[entry],
            abi,
            readonly,
            limits,
            |address| {
                let Some(bytes) = address
                    .pc
                    .checked_sub(entry.pc)
                    .and_then(|offset| code.get(offset as usize..))
                    .filter(|bytes| !bytes.is_empty())
                else {
                    return Ok(None);
                };
                if address.context != entry.context || !address.pc.is_multiple_of(align) {
                    return Ok(None);
                }
                lifter.lift(Window { address, bytes }).map(Some)
            },
            None,
        )?;
        let analysis = analyze_with_readonly(
            &discovery,
            abi,
            100_000,
            &discovery,
            FrameContract::AbiPrivateLocals,
            readonly,
        )?;
        assert!(
            analysis
                .constant_accesses
                .values()
                .any(|access| access.address == 0x0400_0130)
        );
        let mut output = Vec::new();
        write(
            &mut output,
            Input {
                module: "offline \"MMIO\"\nfixture",
                isa: target.identity().0,
                abi_name: target.identity().1,
                abi,
                image: Image {
                    origin: crate::inspect::target::fixture_origin(target),
                    readonly_contract: Default::default(),
                    digest: None,
                    placement: ir_index::ImagePlacement::Unmapped,
                    mappings: &[ImageMapping {
                        guest: entry,
                        file_offset: 0,
                        len: code.len() as u64,
                    }],
                    readonly,
                },
                discovery: &discovery,
                view: IrView::Canonical,
                functions: &discovery,
                provenance: &discovery,
                analysis: &analysis,
                memory: MemoryContract::Normal,
                frame: FrameContract::AbiPrivateLocals,
                limits,
                supplements: Supplements {
                    hardware: hardware_map(target),
                    ..Default::default()
                },
            },
        )?;
        Ok(output)
    }

    #[test]
    fn real_thumb_lift_is_deterministic_and_preserves_static_mmio_pc() -> Result<(), String> {
        // ldr r0, literal; ldrh r0,[r0]; cmp r0,#0; beq return; movs r0,#3; bx lr.
        let code = [
            0x02, 0x48, 0x00, 0x88, 0x00, 0x28, 0x00, 0xd0, 0x03, 0x20, 0x70, 0x47,
        ];
        let entry = Address {
            context: THUMB,
            pc: 0x0800_0000,
        };
        let literal = 0x0400_0130u32.to_le_bytes();
        let readonly = [(entry.pc + code.len() as u64, literal.as_slice())];
        let first = render(MachineTarget::GBA, &AAPCS, Gba, entry, &code, 2, &readonly)?;
        assert_eq!(
            first,
            render(MachineTarget::GBA, &AAPCS, Gba, entry, &code, 2, &readonly)?
        );
        let rows = rows(&first);
        let header = &rows[0];
        assert_eq!(header["format"], FORMAT);
        assert_eq!(header["module"], "offline \"MMIO\"\nfixture");
        assert_eq!(header["image"]["readonly_ranges"][0]["start"], "0x800000c");
        assert_eq!(header["contracts"]["memory"], "normal");
        assert_eq!(header["contracts"]["frame"], "abi_private_locals");
        let touch = rows
            .iter()
            .find(|row| row["kind"] == "mmio_touch")
            .expect("KEYINPUT touch");
        assert_eq!(touch["certainty"], "exact_static_address");
        assert_eq!(touch["address"], "0x4000130");
        assert_eq!(touch["label"], "KEYINPUT");
        assert_eq!(touch["width_bits"], 16);
        assert_eq!(touch["at"]["function"]["pc"], "0x8000000");
        let location = &touch["at"]["location"];
        assert_eq!(location["site"]["kind"], "inst");
        assert_eq!(
            location["pcs"],
            serde_json::json!([{"pc": "0x8000002", "context": THUMB.0}])
        );
        assert!(
            rows.iter()
                .any(|r| r["kind"] == "function" && r["l1_ops"]["guided"].is_u64())
        );
        assert!(rows.iter().any(|r| r["kind"] == "diagnostic"
            && r["code"] == "machine_return"
            && r["certainty"] == "proved_under_abi"));
        assert!(rows.iter().any(|r| r["kind"] == "sat_sample"));
        Ok(())
    }

    #[test]
    fn x86_lift_never_maps_gba_addresses() -> Result<(), String> {
        // movzx eax, word ptr [0x04000130]; ret
        let code = [0x0f, 0xb7, 0x04, 0x25, 0x30, 0x01, 0x00, 0x04, 0xc3];
        let entry = Address {
            context: LONG,
            pc: 0x0800_0000,
        };
        let data = render(
            MachineTarget::X86_SYSV,
            &SYSV,
            assume_canonical_memory_and_control_targets(),
            entry,
            &code,
            1,
            &[],
        )?;
        let rows = rows(&data);
        assert_eq!(rows[0]["supplements"]["hardware_mapper"], false);
        let origin = rows[0]["image"]["origin"].as_str().expect("fixture source");
        assert!(origin.contains("canonical dynamic data memory spans"));
        assert!(origin.contains("canonical dynamic near control targets"));
        assert!(!rows.iter().any(|r| r["kind"] == "mmio_touch"));
        Ok(())
    }
}
