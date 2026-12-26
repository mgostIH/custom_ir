//! Atomic seed emission matching `custom-ir eval --seed FILE` schema v1.
use std::collections::BTreeMap;
use std::path::Path;

use ir_core::provenance::Address;
use ir_sat::concolic::Inputs;
use serde_json::{Value, json};

use crate::check::{MAX_INLINE_DEPTH, SEED_PROVENANCE, hex, publish_seed};
use crate::eval::Guest;
use crate::image_bytes::Image;

use super::host::{GuestLayout, isa_name};

#[allow(clippy::too_many_arguments)]
pub(super) fn build_seed_payload(
    image: &Image,
    guest: &Guest<'_, '_>,
    entry: Address,
    layout: &GuestLayout,
    target_label: &str,
    witness: &Inputs,
    inline_depth: usize,
    aligned: bool,
) -> Result<Value, String> {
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
    let mut registers = BTreeMap::new();
    for (&id, value) in &layout.initial_regs {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
        registers.insert(name, hex(value));
    }
    for (&id, value) in &witness.registers {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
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
    Ok(json!({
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
        "ram": !memory.is_empty(),
        "aligned": aligned,
        "mxcsr": layout.assume_default_mxcsr,
        "inline_depth": inline_depth,
    }))
}

pub(super) fn write_seed(path: &Path, payload: &Value) -> Result<(), String> {
    publish_seed(path, payload)
}
