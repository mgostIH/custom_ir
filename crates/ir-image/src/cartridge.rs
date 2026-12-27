//! Cartridge data classification for static pointer evidence.
use gba_image::allocated;
use object::{Object, ObjectSection};

fn runtime_data(flags: object::SectionFlags, file_backed: bool) -> bool {
    let object::SectionFlags::Elf { sh_flags, .. } = flags else {
        return false;
    };
    // The cartridge can initialize ROM data; the RAM sections are writable
    // even if uninitialized. Read-only NOBITS sections can describe layout
    // offsets rather than allocating any storage in the guest.
    allocated(flags)
        && sh_flags & object::elf::SHF_EXECINSTR != object::elf::SHF_EXECINSTR
        && (file_backed || sh_flags & object::elf::SHF_WRITE == object::elf::SHF_WRITE)
}

/// Allocated ROM data and writable guest storage, excluding layout-only offsets.
pub fn data_ranges(elf: &gba_image::Elf<'_>) -> Vec<(u64, u64)> {
    let mut data_ranges: Vec<_> = elf
        .sections()
        .filter_map(|s| {
            let start = s.address();
            let file_backed = s.file_range().is_some_and(|(_, len)| len != 0);
            if s.size() == 0 || !runtime_data(s.flags(), file_backed) {
                return None;
            }
            Some((start, start.checked_add(s.size())?))
        })
        .collect();
    data_ranges.sort_unstable();
    // Allocated sections need not be disjoint.
    let mut spans: Vec<(u64, u64)> = Vec::new();
    for (start, end) in data_ranges {
        if let Some(last) = spans.last_mut().filter(|last| start <= last.1) {
            last.1 = last.1.max(end);
        } else {
            spans.push((start, end));
        }
    }

    spans
}
