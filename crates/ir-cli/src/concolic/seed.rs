//! Atomic seed emission matching `custom-ir eval --seed FILE` schema v1,
//! verified via `crate::check::replay_seed` before publishing.
use std::collections::BTreeMap;
use std::path::Path;

use ir_core::ast::{Bits, RegId};
use ir_core::provenance::Address;
use ir_sat::concolic::Inputs;
use serde_json::{Value, json};

use crate::check::{BoundOptions, MAX_INLINE_DEPTH, SEED_PROVENANCE, hex, publish_seed, replay_seed};
use crate::eval::Guest;
use crate::image_bytes::Image;

use super::host::{GuestLayout, isa_name};

const MAX_SEED_BYTES: usize = 16 << 20;

#[allow(clippy::too_many_arguments)]
pub(super) fn build_and_verify_seed(
    image: &Image,
    guest: &Guest<'_, '_>,
    entry: Address,
    layout: &GuestLayout,
    target_label: &str,
    witness: &Inputs,
    inline_depth: usize,
    aligned: bool,
    include_initial_data: bool,
    max_steps: usize,
) -> Result<Value, String> {
    if include_initial_data {
        return Err("seed v1 does not carry --include-initial-data".into());
    }
    if target_label.starts_with("bb") {
        return Err(
            "--emit-seed requires a guest PC target (0xPC), not raw block index bbN".into(),
        );
    }
    if inline_depth > MAX_INLINE_DEPTH {
        return Err(format!(
            "--emit-seed requires --inline-depth <= {MAX_INLINE_DEPTH} (eval --seed limit)"
        ));
    }
    let isa = isa_name(image);
    if inline_depth > 0 && isa != "gba" {
        return Err(
            "--emit-seed with --inline-depth > 0 is only supported by eval --seed on GBA images"
                .into(),
        );
    }
    let mut replay_regs: BTreeMap<RegId, Bits> = BTreeMap::new();
    let mut registers = BTreeMap::new();
    for (&id, value) in &layout.initial_regs {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
        replay_regs.insert(id, value.clone());
        registers.insert(name, hex(value));
    }
    for (&id, value) in &witness.registers {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
        replay_regs.insert(id, value.clone());
        registers.insert(name, hex(value));
    }
    let mut memory = layout.seed_memory.clone();
    for (&addr, &byte) in &witness.memory {
        memory.insert(addr, byte);
    }
    let pc = entry.pc | u64::from(isa == "gba" && entry.context == arch_common::registers::gba::THUMB);
    let image_base = if matches!(image.bytes(), ir_image::ImageBytes::Gba { .. }) {
        0
    } else {
        image.load_base()
    };
    let root = format!("{pc:#x}");
    let ram = !memory.is_empty();
    // Replay through the exact verifier used by `custom-ir eval --seed` before claiming replayed=true.
    crate::guest::with_image(image, None, None, |bound| {
        let settings = BoundOptions {
            private_stack: true,
            ordinary_ram: ram,
            aligned,
            mxcsr: layout.assume_default_mxcsr,
            inline_depth,
            ..Default::default()
        };
        bound.with_subject(
            root.as_str().into(),
            settings,
            ir_core::observation::CommitPoint::Exit,
            |subject, _, _| {
                let checked_witness = ir_sat::check::Witness {
                    registers: replay_regs,
                    memory: memory.clone(),
                    ..Default::default()
                };
                replay_seed(subject, bound.abi(), target_label, &checked_witness, max_steps)
            },
        )
    })
    .map_err(|error| format!("cannot emit unverified seed for target {target_label}: {error}"))?;

    let payload = json!({
        "seed_version": 1,
        "provenance": SEED_PROVENANCE,
        "replayed": true,
        "entry": format!("{pc:#x}"),
        "image_sha1": image.digest(),
        "image_base": format!("{image_base:#x}"),
        "isa": isa,
        "abi": guest.abi.name,
        "target": target_label,
        "registers": registers,
        "memory": memory,
        "inputs": [],
        "private_stack": true,
        "ram": ram,
        "aligned": aligned,
        "mxcsr": layout.assume_default_mxcsr,
        "inline_depth": inline_depth,
    });
    let encoded_len = serde_json::to_vec(&payload)
        .map_err(|e| e.to_string())?
        .len()
        .saturating_add(1);
    if encoded_len > MAX_SEED_BYTES {
        return Err(format!(
            "seed payload ({encoded_len} bytes) exceeds the {MAX_SEED_BYTES}-byte eval --seed limit"
        ));
    }
    Ok(payload)
}

pub(super) fn write_seed(path: &Path, payload: &Value) -> Result<(), String> {
    publish_seed(path, payload)
}
