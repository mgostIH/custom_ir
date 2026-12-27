use arch_common::Lifter;
use arch_common::abi::O32;
use arch_mips::Vr4300;
use ir_analysis::{
    Analysis,
    discover::{Discovery, Limits},
    frame::FrameContract,
    slice::MemoryPolicy,
    value::{SaturationCounts, compare_saturation},
    view::IrView,
};
use ir_core::verify::verify;
use ir_core::{
    ast::{BlockId, Function, RegId, Term},
    memory::MemoryContract,
    provenance::{Address, Site},
};
use ir_passes::ReadOnlyImage;
use ir_passes::{saturate::saturate, simplify::simplify};
use ir_report::{
    dossier, dossier::Focus, dossier::Image, dossier::Input, dossier::SliceDirection,
    dossier::Supplements,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, io::Write};

pub(super) fn reg_name(reg: RegId) -> Option<&'static str> {
    Vr4300.register(reg).map(|desc| desc.name)
}

pub use ir_image::hex_digest as sha1_hex;
pub(super) const MODULE: &str = "n64";
pub(super) const ISA: &str = "mips";

pub fn input<'a>(
    discovery: &'a Discovery,
    analysis: &'a Analysis,
    limits: Limits,
    image: Image<'a>,
) -> Input<'a> {
    Input {
        module: MODULE,
        isa: ISA,
        abi_name: O32.name,
        abi: &O32,
        image,
        discovery,
        functions: discovery,
        provenance: discovery,
        analysis,
        memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals,
        limits,
        view: IrView::Canonical,
        supplements: Supplements {
            reg_names: Some(&reg_name),
            ..Supplements::default()
        },
    }
}

pub fn root_focus(input: &Input<'_>, root: Address) -> Option<Focus<'static>> {
    // Prefer a witnessed indexed access; fall back to a witnessed conditional IR
    // terminator (which may be an instruction guard rather than a guest branch).
    let body = input.functions.get(&root)?;
    let provenance = &input.provenance[&root];
    let canonical = input.view == IrView::Canonical;
    let indexed = input
        .analysis
        .strided
        .range((root, Site::Inst(BlockId(0), 0))..)
        .take_while(|&(&(function, _), _)| function == root)
        .find_map(|(&(_, site), _)| {
            provenance.contains_key(&site).then_some((
                site,
                if canonical {
                    "first witnessed indexed access in canonical root site order"
                } else {
                    "first witnessed indexed access in reported root site order"
                },
            ))
        });
    let (seed, label) = indexed.or_else(|| {
        body.blocks.iter().enumerate().find_map(|(i, block)| {
            let site = Site::Term(BlockId(i as u32));
            (matches!(block.term, Term::BranchIf { .. }) && provenance.contains_key(&site))
                .then_some((
                    site,
                    if canonical {
                        "first witnessed conditional IR terminator in canonical root block order"
                    } else {
                        "first witnessed conditional IR terminator in reported root block order"
                    },
                ))
        })
    })?;
    Some(Focus {
        function: root,
        seed,
        direction: SliceDirection::Backward,
        policy: MemoryPolicy::Generic,
        label,
    })
}

pub fn write(
    out: &mut impl Write,
    input: Input<'_>,
    root: Address,
    rom_header: Option<(&str, Value)>,
) -> Result<(), String> {
    let saturation = match input.view {
        IrView::Canonical => Some(
            input
                .functions
                .iter()
                .map(|(&entry, body)| Ok((entry, compare_saturation(body)?)))
                .collect::<Result<BTreeMap<_, _>, String>>()?,
        ),
        IrView::FactGuided => Some(
            input
                .functions
                .iter()
                .map(|(&entry, body)| {
                    let canonical = input.discovery.bodies[&entry].function();
                    let mut unconditional = canonical.clone();
                    saturate(&mut unconditional)?;
                    simplify(&mut unconditional)?;
                    verify(&unconditional)?;
                    let count =
                        |body: &Function| body.blocks.iter().map(|block| block.insts.len()).sum();
                    Ok((
                        entry,
                        SaturationCounts {
                            canonical: count(canonical),
                            unconditional: count(&unconditional),
                            guided: count(body),
                        },
                    ))
                })
                .collect::<Result<BTreeMap<_, _>, String>>()?,
        ),
        IrView::Clean { .. } | IrView::Unconditional => None,
    };
    let focus = root_focus(&input, root);
    let aligned = input.supplements.assume_aligned_loads;
    let body = input.functions.get(&root).filter(|_| !aligned);
    let sat = if let Some(body) = body {
        ir_sat::dossier::sample_facts(
            root,
            body,
            input.analysis,
            &ReadOnlyImage::new(input.image.readonly)?,
        )?
    } else {
        Vec::new()
    };
    dossier::write(
        out,
        &Input {
            supplements: Supplements {
                saturation: saturation.as_ref(),
                focus: focus.as_slice(),
                sat: &sat,
                ..input.supplements
            },
            ..input
        },
    )
    .map_err(|error| error.to_string())?;
    let is_rom = rom_header.is_some();
    let (order, header) = rom_header.unwrap_or(("big", Value::Null));
    dossier::write_row(
        out,
        &json!({
            "kind": "n64_boot",
            "root": { "context": root.context.0, "pc": format!("{:#x}", root.pc) },
            "context": {
                "id": root.context.0, "arch": "vr4300", "endian": "big", "address_bits": 64,
                "cop1_fr": 0, "cop1_cu1": "assumed_enabled_if_used",
            },
            "source_byte_order": order,
            "rom_header": header,
            "mapping_basis": if is_rom { "header_entry_boot_payload" } else { "linked_fixture_image_offset" },
            "digest": { "algorithm": "sha1", "scope": if is_rom { "full_normalized_z64_rom" } else { "linked_fixture_bytes" } },
            "readonly_contract": if is_rom && matches!(input.image.placement, ir_index::ImagePlacement::MappedBoot {
                memory: ir_index::BootMemory::ImmutablePayload | ir_index::BootMemory::ImmutableRanges { .. }, ..
            }) {
                input.image.origin
            } else if is_rom { "boot_bytes_for_decode_only_not_immutable_rdram" } else { "linked_image_only" },
            "initial_registers": "unknown",
            "pif_simulated": false,
            "dma_overlays_modeled": false,
            "tlb_aliases_modeled": false,
            "sat_selection": {
                "scope": if aligned { "not_run_on_assumed_alignment" } else { "selected_root_only" },
                "operand_limit": 3,
                "operands": "non-singleton strided indices, then branch/return/indirect operands",
                "omitted_functions": input.functions.len() - usize::from(body.is_some()),
                "samples": sat.len(),
            },
        }),
    )
    .map_err(|error| error.to_string())
}
