//! Print a linked L0 or canonical L1 listing: `gba_ir thumb 08000000 884200d00220`.
//! Input is a contiguous instruction region in little-endian byte order, not a ROM with embedded data.
use arch_common::{Lifter, Window};
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_core::provenance::Address;
use ir_passes::{canonical_body, cfg};
use std::collections::BTreeMap;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let ctx = match args.next().as_deref() {
        Some("thumb") => THUMB,
        Some("arm") => ARM,
        _ => return Err("usage: gba_ir (arm|thumb) HEX_ADDRESS HEX_BYTES [--l0]".into()),
    };
    let address = args.next().ok_or("missing hexadecimal address")?;
    let pc =
        u32::from_str_radix(address.trim_start_matches("0x"), 16).map_err(|e| e.to_string())?;
    let hex = args.next().ok_or("missing bytes")?;
    if !hex.is_ascii() || !hex.len().is_multiple_of(2) {
        return Err("expected pairs of hexadecimal byte digits".into());
    }
    let bytes = (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let l0 = match args.next().as_deref() {
        None => false,
        Some("--l0") => true,
        Some(s) => return Err(format!("unknown option {s}")),
    };
    if args.next().is_some() {
        return Err("unexpected argument".into());
    }
    let entry = Address {
        context: ctx,
        pc: pc.into(),
    };
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let address = Address {
            context: ctx,
            pc: u64::from(pc.wrapping_add(
                u32::try_from(offset).map_err(|_| "region exceeds GBA address space")?,
            )),
        };
        let unit = Gba.lift(Window {
            address,
            bytes: &bytes[offset..],
        })?;
        // A Thumb BL suffix is a legal independent entry point even when fallthrough from
        // the prefix uses the fused bundle. Unreachable suffixes are discarded by the linker.
        offset += if ctx == THUMB { 2 } else { unit.len };
        units.insert(address, unit);
    }
    let f = cfg::link(entry, &units)?;
    let f = if l0 { f } else { canonical_body(&f, &ir_passes::CANONICAL)? };
    print!("{f}");
    Ok(())
}
