use std::borrow::Cow;

use ir_core::{ast::*, verify::verify};

/// Produce an independent L1 view specialized to caller-supplied immutable bytes.
/// Every successful read in a supplied range must agree with the byte image for
/// the lifetime of the view. Do not supply RAM, MMIO, protected BIOS, save-bus or
/// cartridge peripheral windows. Address aliases must be supplied explicitly.
///
/// Only naturally aligned, IR-aligned reads wholly inside a single slice qualify.
/// In particular an unaligned ARM7 word is **not** interpreted as four sequential
/// bytes at the CPU's effective address. The original memory event is retained:
/// host callbacks, faults and trace ordering are observable even when uses of the
/// loaded word become constants. Neither the source nor its provenance is edited.
/// Empty ranges are ignored; overlapping or address-wrapping ranges are rejected.
pub fn fold_readonly_memory(l1: &Function, ranges: &[(u64, &[u8])]) -> Result<Function, String> {
    verify(l1)?;
    let ordered = if ranges.iter().all(|(_, bytes)| !bytes.is_empty())
        && ranges.is_sorted_by_key(|&(base, _)| base)
    {
        Cow::Borrowed(ranges)
    } else {
        let mut v: Vec<_> = ranges
            .iter()
            .copied()
            .filter(|(_, b)| !b.is_empty())
            .collect();
        v.sort_unstable_by_key(|&(base, _)| base);
        Cow::Owned(v)
    };
    let mut previous_end = None;
    for &(base, bytes) in ordered.iter() {
        if previous_end.is_some_and(|last| base <= last) {
            return Err(format!("overlapping read-only range at {base:#x}"));
        }
        previous_end = Some(
            base.checked_add((bytes.len() - 1) as u64)
                .ok_or("read-only range crosses the address space")?,
        );
    }

    let mut view = l1.clone();
    if !ordered.is_empty() {
        super::simplify::simplify_with_reads(&mut view, |addr, access| {
            let count = u64::from(access.width.bits() / 8);
            if !addr.is_multiple_of(count) || !addr.is_multiple_of(u64::from(access.align)) {
                return None;
            }
            let i = ordered
                .partition_point(|&(base, _)| base <= addr)
                .checked_sub(1)?;
            let (base, image) = ordered[i];
            let offset = usize::try_from(addr - base).ok()?;
            let bytes = image.get(offset..)?.get(..count as usize)?;
            Some(match access.endian {
                Endian::Little => Bits::from_le_bytes(access.width, bytes),
                Endian::Big => Bits::from_be_bytes(access.width, bytes),
            })
        })?;
        verify(&view)?;
    }
    Ok(view)
}
