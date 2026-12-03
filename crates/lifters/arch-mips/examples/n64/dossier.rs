use arch_mips::O32;
use ir_analysis::{
    Analysis,
    discover::{Discovery, Limits},
    dossier::{self, Focus, Image, ImageMapping, Input, IrView, SliceDirection, Supplements},
    frame::FrameContract,
    slice::MemoryPolicy,
    value::compare_saturation,
};
use ir_core::{
    ast::{BlockId, Term},
    memory::MemoryContract,
    provenance::{Address, Site},
};
use ir_passes::ReadOnlyImage;
use serde_json::json;
use std::{collections::BTreeMap, io::Write};

pub(super) struct Source<'a> {
    pub image: Image<'a>,
    pub rom_order: Option<&'a str>,
}

pub(super) fn sha1_hex(digest: [u8; 20]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut hex = String::with_capacity(40);
    for byte in digest {
        hex.push(char::from(HEX[usize::from(byte >> 4)]));
        hex.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    hex
}

pub(super) fn fixture_image<'a>(
    mappings: &'a [ImageMapping],
    readonly: &'a [(u64, &'a [u8])],
    digest: &'a str,
) -> Image<'a> {
    Image {
        origin: "n64_linked_fixture_image",
        digest: Some(digest),
        mappings,
        readonly,
    }
}

pub(super) fn write(
    out: &mut impl Write,
    discovery: &Discovery,
    analysis: &Analysis,
    root: Address,
    limits: Limits,
    source: Source<'_>,
) -> Result<(), String> {
    let Source { image, rom_order } = source;
    let saturation = discovery
        .functions
        .iter()
        .map(|(&entry, body)| Ok((entry, compare_saturation(body)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    // Prefer a witnessed indexed access; fall back to a witnessed conditional IR
    // terminator (which may be an instruction guard rather than a guest branch).
    let body = discovery.functions.get(&root);
    let focus = body.and_then(|body| {
        let provenance = &discovery.provenance[&root];
        let indexed = analysis
            .strided
            .range((root, Site::Inst(BlockId(0), 0))..)
            .take_while(|&(&(function, _), _)| function == root)
            .find_map(|(&(_, site), _)| {
                provenance
                    .contains_key(&site)
                    .then_some((site, "first witnessed indexed access in canonical root site order"))
            });
        let (seed, label) = indexed.or_else(|| {
            body.blocks.iter().enumerate().find_map(|(i, block)| {
                let site = Site::Term(BlockId(i as u32));
                (matches!(block.term, Term::BranchIf { .. }) && provenance.contains_key(&site))
                    .then_some((site, "first witnessed conditional IR terminator in canonical root block order"))
            })
        })?;
        Some(Focus {
            function: root,
            seed,
            direction: SliceDirection::Backward,
            policy: MemoryPolicy::Generic,
            label,
        })
    });
    let sat = if let Some(body) = body {
        ir_sat::dossier::sample_facts(root, body, analysis, &ReadOnlyImage::new(image.readonly)?)?
    } else {
        Vec::new()
    };
    dossier::write(
        out,
        &Input {
            module: "n64",
            abi_name: "vr4300_o32",
            abi: &O32,
            image,
            discovery,
            functions: &discovery.functions,
            provenance: &discovery.provenance,
            analysis,
            memory: MemoryContract::Normal,
            frame: FrameContract::AbiPrivateLocals,
            limits,
            view: IrView::Canonical,
            supplements: Supplements {
                saturation: Some(&saturation),
                focus: focus.as_slice(),
                sat: &sat,
                ..Supplements::default()
            },
        },
    )
    .map_err(|error| error.to_string())?;
    let is_rom = rom_order.is_some();
    dossier::write_row(
        out,
        &json!({
            "kind": "n64_boot",
            "root": { "context": root.context.0, "pc": format!("{:#x}", root.pc) },
            "context": {
                "id": root.context.0, "arch": "vr4300", "endian": "big", "address_bits": 64,
                "cop1_fr": 0, "cop1_cu1": "assumed_enabled_if_used",
            },
            "source_byte_order": rom_order.unwrap_or("big"),
            "mapping_basis": if is_rom { "header_entry_boot_payload" } else { "linked_fixture_image_offset" },
            "digest": { "algorithm": "sha1", "scope": if is_rom { "full_normalized_z64_rom" } else { "linked_fixture_bytes" } },
            "readonly_contract": if is_rom { "boot_bytes_for_decode_only_not_immutable_rdram" } else { "linked_image_only" },
            "initial_registers": "unknown",
            "pif_simulated": false,
            "dma_overlays_modeled": false,
            "tlb_aliases_modeled": false,
            "sat_selection": {
                "scope": "selected_root_only",
                "operand_limit": 3,
                "operands": "non-singleton strided indices, then branch/return/indirect operands",
                "omitted_functions": discovery.functions.len() - usize::from(body.is_some()),
                "samples": sat.len(),
            },
        }),
    )
    .map_err(|error| error.to_string())
}
