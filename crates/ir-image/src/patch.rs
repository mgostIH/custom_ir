//! Canonical, immutable binary patch sets and derived `ImageRevision` views.
//!
//! Patches never modify original files on disk, never alter structural loader
//! or MMIO regions, and never leak synthetic loader bindings into `NumericView`.
use std::fmt;

use arch_common::{image_sha1, sha256};

use crate::{
    AdmittedImage, CheckedMapping, ExecutableExtents, ImageBytes, ImageIdentity,
    SymbolCatalog, n64, view::ReadView,
};

pub const MAX_PATCH_EDITS: usize = 4096;
pub const MAX_PATCH_TOTAL_BYTES: usize = 64 * 1024;
pub const MAX_PATCH_LABEL_BYTES: usize = 256;

/// Typed errors emitted when validating or applying a [`PatchSet`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PatchError {
    EmptyEdit { addr: u64 },
    NoOpEdit { addr: u64 },
    AlreadyPatched,
    LengthMismatch { addr: u64, original_len: usize, replacement_len: usize },
    AddressOverflow { addr: u64, len: usize },
    UnsortedOrOverlapping { prev_addr: u64, prev_len: usize, next_addr: u64 },
    LimitExceeded(&'static str),
    InvalidLabel,
    InvalidRevisionId,
    UnmappedAddress { addr: u64, len: usize },
    StructuralRegion { addr: u64, len: usize, region: &'static str },
    SyntheticImport { addr: u64, len: usize },
    OriginalMismatch { addr: u64, offset: usize, expected: u8, actual: u8 },
}

impl fmt::Display for PatchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyEdit { addr } => write!(f, "empty patch edit at {addr:#x}"),
            Self::NoOpEdit { addr } => write!(f, "no-op patch edit at {addr:#x} (replacement equals original)"),
            Self::AlreadyPatched => write!(f, "cannot apply a patch set on top of an already-patched ImageRevision; compose edits against the base image"),
            Self::LengthMismatch { addr, original_len, replacement_len } => write!(
                f,
                "patch edit at {addr:#x} changes length ({original_len} -> {replacement_len} bytes)"
            ),
            Self::AddressOverflow { addr, len } => {
                write!(f, "patch edit at {addr:#x} ({len} bytes) overflows address space")
            }
            Self::UnsortedOrOverlapping { prev_addr, prev_len, next_addr } => write!(
                f,
                "patch edits must be strictly sorted and non-overlapping ({prev_addr:#x}+{prev_len} vs {next_addr:#x})"
            ),
            Self::LimitExceeded(msg) => write!(f, "patch set limit exceeded: {msg}"),
            Self::InvalidLabel => write!(f, "patch edit label exceeds limit or contains control characters"),
            Self::InvalidRevisionId => write!(f, "invalid revision id (expected 'base' or 64 hex chars)"),
            Self::UnmappedAddress { addr, len } => {
                write!(f, "patch edit at {addr:#x} ({len} bytes) falls outside mapped image bytes")
            }
            Self::StructuralRegion { addr, len, region } => write!(
                f,
                "patch edit at {addr:#x} ({len} bytes) overlaps structural region: {region}; full re-admission required"
            ),
            Self::SyntheticImport { addr, len } => write!(
                f,
                "patch edit at {addr:#x} ({len} bytes) overlaps synthetic import binding"
            ),
            Self::OriginalMismatch { addr, offset, expected, actual } => write!(
                f,
                "patch edit original byte mismatch at {addr:#x}+{offset:#x}: expected {expected:#04x}, found {actual:#04x}"
            ),
        }
    }
}

impl std::error::Error for PatchError {}

/// One fixed-length byte replacement at an admitted guest virtual address.
/// Fields are private so construction invariants (non-empty, equal length,
/// non-no-op, bounded size, non-overflowing end) always hold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatchEdit {
    addr: u64,
    original: Vec<u8>,
    replacement: Vec<u8>,
    label: Option<String>,
}

impl PatchEdit {
    pub fn new(
        addr: u64,
        original: Vec<u8>,
        replacement: Vec<u8>,
        label: Option<String>,
    ) -> Result<Self, PatchError> {
        if original.is_empty() && replacement.is_empty() {
            return Err(PatchError::EmptyEdit { addr });
        }
        if original.len() != replacement.len() {
            return Err(PatchError::LengthMismatch {
                addr,
                original_len: original.len(),
                replacement_len: replacement.len(),
            });
        }
        if original == replacement {
            return Err(PatchError::NoOpEdit { addr });
        }
        if original.len() > MAX_PATCH_TOTAL_BYTES {
            return Err(PatchError::LimitExceeded("single edit exceeds total byte limit"));
        }
        if addr.checked_add(original.len() as u64).is_none() {
            return Err(PatchError::AddressOverflow { addr, len: original.len() });
        }
        if let Some(text) = &label
            && (text.len() > MAX_PATCH_LABEL_BYTES || text.chars().any(char::is_control))
        {
            return Err(PatchError::InvalidLabel);
        }
        Ok(Self { addr, original, replacement, label })
    }

    pub fn addr(&self) -> u64 { self.addr }
    pub fn original(&self) -> &[u8] { &self.original }
    pub fn replacement(&self) -> &[u8] { &self.replacement }
    pub fn label(&self) -> Option<&str> { self.label.as_deref() }
    pub fn len(&self) -> usize { self.original.len() }
    pub fn is_empty(&self) -> bool { self.original.is_empty() }
    pub fn end(&self) -> u64 { self.addr.checked_add(self.original.len() as u64).expect("validated PatchEdit end") }

    pub fn overlaps(&self, start: u64, len: u64) -> bool {
        if len == 0 {
            return false;
        }
        let end = start.saturating_add(len);
        self.addr < end && start < self.end()
    }
}

/// Canonical, strictly sorted, non-overlapping set of fixed-length edits.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PatchSet {
    edits: Vec<PatchEdit>,
}

impl PatchSet {
    pub const fn empty() -> Self { Self { edits: Vec::new() } }

    /// Construct from pre-sorted, strictly non-overlapping edits (rejects unsorted/overlapping inputs).
    pub fn from_edits(edits: Vec<PatchEdit>) -> Result<Self, PatchError> {
        if edits.len() > MAX_PATCH_EDITS {
            return Err(PatchError::LimitExceeded("too many edits in patch set"));
        }
        let mut total = 0usize;
        let mut prev: Option<(u64, usize)> = None;
        for edit in &edits {
            if edit.original.is_empty() && edit.replacement.is_empty() {
                return Err(PatchError::EmptyEdit { addr: edit.addr });
            }
            if edit.original.len() != edit.replacement.len() {
                return Err(PatchError::LengthMismatch {
                    addr: edit.addr,
                    original_len: edit.original.len(),
                    replacement_len: edit.replacement.len(),
                });
            }
            if edit.original == edit.replacement {
                return Err(PatchError::NoOpEdit { addr: edit.addr });
            }
            if edit.addr.checked_add(edit.original.len() as u64).is_none() {
                return Err(PatchError::AddressOverflow { addr: edit.addr, len: edit.original.len() });
            }
            if let Some(text) = &edit.label
                && (text.len() > MAX_PATCH_LABEL_BYTES || text.chars().any(char::is_control))
            {
                return Err(PatchError::InvalidLabel);
            }
            total = total.checked_add(edit.len()).ok_or(PatchError::LimitExceeded("total bytes overflow"))?;
            if total > MAX_PATCH_TOTAL_BYTES {
                return Err(PatchError::LimitExceeded("total patched bytes exceed 64 KiB"));
            }
            if let Some((prev_addr, prev_len)) = prev
                && prev_addr.saturating_add(prev_len as u64) > edit.addr
            {
                return Err(PatchError::UnsortedOrOverlapping {
                    prev_addr,
                    prev_len,
                    next_addr: edit.addr,
                });
            }
            prev = Some((edit.addr, edit.len()));
        }
        Ok(Self { edits })
    }

    /// Sort a collection of disjoint edits into canonical order (still rejecting overlaps).
    pub fn sorted(mut edits: Vec<PatchEdit>) -> Result<Self, PatchError> {
        edits.sort_by_key(|e| e.addr);
        Self::from_edits(edits)
    }

    pub fn edits(&self) -> &[PatchEdit] { &self.edits }
    pub fn is_empty(&self) -> bool { self.edits.is_empty() }
    pub fn total_bytes(&self) -> usize { self.edits.iter().map(PatchEdit::len).sum() }

    pub fn overlaps(&self, start: u64, len: u64) -> bool {
        if len == 0 {
            return false;
        }
        self.edits.iter().any(|edit| edit.overlaps(start, len))
    }

    /// Compose two disjoint patch sets into a canonical sorted set.
    pub fn compose(&self, other: &Self) -> Result<Self, PatchError> {
        let mut combined = Vec::with_capacity(self.edits.len().saturating_add(other.edits.len()));
        combined.extend(self.edits.iter().cloned());
        combined.extend(other.edits.iter().cloned());
        Self::sorted(combined)
    }

    /// Swap `original` and `replacement` to form the exact inverse patch set.
    pub fn invert(&self) -> Self {
        Self {
            edits: self
                .edits
                .iter()
                .map(|e| PatchEdit {
                    addr: e.addr,
                    original: e.replacement.clone(),
                    replacement: e.original.clone(),
                    label: e.label.clone(),
                })
                .collect(),
        }
    }

    /// Overlay this patch set onto a contiguous runtime/mapped byte slice starting at `base_addr`.
    pub fn apply_to_slice(&self, base_addr: u64, bytes: &mut [u8]) {
        let slice_end = base_addr.saturating_add(bytes.len() as u64);
        for edit in &self.edits {
            let lo = edit.addr.max(base_addr);
            let hi = edit.end().min(slice_end);
            if lo < hi {
                let dst_start = (lo - base_addr) as usize;
                let src_start = (lo - edit.addr) as usize;
                let n = (hi - lo) as usize;
                bytes[dst_start..dst_start + n].copy_from_slice(&edit.replacement[src_start..src_start + n]);
            }
        }
    }
}

/// Deterministic content identity of an [`ImageRevision`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RevisionId([u8; 32]);

impl RevisionId {
    pub const BASE: Self = Self([0u8; 32]);

    pub fn is_base(self) -> bool { self == Self::BASE }

    pub fn compute(base_sha1: &str, target: arch_common::MachineTarget, static_base: u64, patches: &PatchSet) -> Self {
        if patches.is_empty() {
            return Self::BASE;
        }
        let mut data = Vec::new();
        data.extend_from_slice(b"custom-ir-image-revision-v1\0");
        data.extend_from_slice(&(base_sha1.len() as u32).to_le_bytes());
        data.extend_from_slice(base_sha1.as_bytes());
        let (isa, abi) = target.identity();
        data.extend_from_slice(&(isa.len() as u32).to_le_bytes());
        data.extend_from_slice(isa.as_bytes());
        data.extend_from_slice(&(abi.len() as u32).to_le_bytes());
        data.extend_from_slice(abi.as_bytes());
        data.extend_from_slice(&static_base.to_le_bytes());
        data.extend_from_slice(&(patches.edits().len() as u64).to_le_bytes());
        for edit in patches.edits() {
            data.extend_from_slice(&edit.addr.to_le_bytes());
            data.extend_from_slice(&(edit.len() as u64).to_le_bytes());
            data.extend_from_slice(&edit.original);
            data.extend_from_slice(&edit.replacement);
        }
        Self(sha256::digest(&data))
    }

    pub fn from_str_id(text: &str) -> Result<Self, PatchError> {
        if text == "base" {
            return Ok(Self::BASE);
        }
        if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PatchError::InvalidRevisionId);
        }
        let mut out = [0u8; 32];
        for (i, slot) in out.iter_mut().enumerate() {
            *slot = u8::from_str_radix(&text[i * 2..i * 2 + 2], 16)
                .map_err(|_| PatchError::InvalidRevisionId)?;
        }
        Ok(Self(out))
    }

    pub fn to_id_string(self) -> String {
        if self.is_base() {
            return "base".into();
        }
        let mut out = String::with_capacity(64);
        for b in self.0 {
            use fmt::Write;
            let _ = write!(out, "{b:02x}");
        }
        out
    }

    pub fn as_bytes(&self) -> &[u8; 32] { &self.0 }

    pub fn short(self) -> String {
        if self.is_base() {
            "base".into()
        } else {
            self.to_id_string()[..12].to_owned()
        }
    }
}

impl std::str::FromStr for RevisionId {
    type Err = PatchError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_str_id(s)
    }
}

impl fmt::Display for RevisionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_id_string())
    }
}

/// Checked, in-memory patched derivation of an authenticated [`AdmittedImage`].
///
/// The wrapped [`AdmittedImage`] returned by [`Self::admitted_image`] carries
/// `effective_sha1` (distinct from `base_sha1` whenever `patches` is non-empty)
/// so unpatched base indexes or Receipt v5 proofs can never silently match it.
pub struct ImageRevision {
    base_sha1: String,
    effective_sha1: String,
    revision_id: RevisionId,
    patches: PatchSet,
    admitted: AdmittedImage,
}

impl ImageRevision {
    pub fn base_sha1(&self) -> &str { &self.base_sha1 }
    pub fn effective_sha1(&self) -> &str { &self.effective_sha1 }
    pub fn revision_id(&self) -> RevisionId { self.revision_id }
    pub fn patches(&self) -> &PatchSet { &self.patches }
    pub fn is_patched(&self) -> bool { !self.patches.is_empty() }
    pub fn admitted_image(&self) -> &AdmittedImage { &self.admitted }
    pub fn into_admitted(self) -> AdmittedImage { self.admitted }

    /// True when a base symbol's `[addr, addr + len)` body overlaps any patch edit.
    pub fn is_symbol_patched(&self, addr: u64, len: u64) -> bool {
        self.patches.overlaps(addr, len.max(1))
    }
}

fn check_structural_and_imports(base: &AdmittedImage, edit: &PatchEdit) -> Result<(), PatchError> {
    let addr = edit.addr;
    let len = edit.len();
    let len_u64 = len as u64;
    match base.bytes() {
        ImageBytes::Elf(elf) => {
            if let Some(region) = elf.structural_region(addr, len_u64) {
                return Err(PatchError::StructuralRegion { addr, len, region });
            }
            if elf.overlaps_synthetic_import(addr, len_u64) {
                return Err(PatchError::SyntheticImport { addr, len });
            }
        }
        ImageBytes::Pe(pe) => {
            if let Some(region) = pe.structural_region(addr, len_u64) {
                return Err(PatchError::StructuralRegion { addr, len, region });
            }
            if pe.overlaps_synthetic_import(addr, len_u64) {
                return Err(PatchError::SyntheticImport { addr, len });
            }
        }
        ImageBytes::Gba { .. } => {
            let start = gba_image::ROM;
            let end = gba_image::FOLDABLE_START;
            if addr < end && start < edit.end() {
                return Err(PatchError::StructuralRegion {
                    addr,
                    len,
                    region: "GBA cartridge header/GPIO MMIO (0x08000000..0x08000100)",
                });
            }
        }
        ImageBytes::N64(_) => {
            // Virtual kernel_range() starts at file offset BOOT_START (0x1000).
            // Reject low literal offsets AND physical aliases of cartridge
            // header/IPL3 (0x1000_0000..0x1000_1000) and SP DMEM (0x0400_0000..0x0400_1000).
            let phys = addr & 0x1fff_ffff;
            let phys_end = phys.saturating_add(len_u64);
            let hits_sp_dmem = phys < 0x0400_1000 && 0x0400_0000 < phys_end;
            let hits_cart_hdr = phys < 0x1000_1000 && 0x1000_0000 < phys_end;
            if addr < n64::BOOT_START as u64 || hits_sp_dmem || hits_cart_hdr {
                return Err(PatchError::StructuralRegion {
                    addr,
                    len,
                    region: "N64 boot header/IPL3 or SP DMEM alias",
                });
            }
        }
    }
    Ok(())
}

fn effective_digest_for_revision(
    base_sha1: &str,
    target: arch_common::MachineTarget,
    static_base: u64,
    patches: &PatchSet,
) -> String {
    let mut data = Vec::new();
    data.extend_from_slice(b"custom-ir-patched-image-v1\0");
    data.extend_from_slice(&(base_sha1.len() as u32).to_le_bytes());
    data.extend_from_slice(base_sha1.as_bytes());
    let (isa, abi) = target.identity();
    data.extend_from_slice(&(isa.len() as u32).to_le_bytes());
    data.extend_from_slice(isa.as_bytes());
    data.extend_from_slice(&(abi.len() as u32).to_le_bytes());
    data.extend_from_slice(abi.as_bytes());
    data.extend_from_slice(&static_base.to_le_bytes());
    data.extend_from_slice(&(patches.edits().len() as u64).to_le_bytes());
    for edit in patches.edits() {
        data.extend_from_slice(&edit.addr.to_le_bytes());
        data.extend_from_slice(&(edit.len() as u64).to_le_bytes());
        data.extend_from_slice(&edit.original);
        data.extend_from_slice(&edit.replacement);
    }
    crate::hex_digest(image_sha1(&data))
}

impl AdmittedImage {
    /// Derive a validated, in-memory [`ImageRevision`] without modifying any file on disk.
    pub fn with_patch_set(&self, patches: PatchSet) -> Result<ImageRevision, PatchError> {
        if self.is_patched() {
            return Err(PatchError::AlreadyPatched);
        }
        let base_sha1 = self.digest().to_owned();
        let static_base = self.load_base();
        let revision_id = RevisionId::compute(&base_sha1, self.target(), static_base, &patches);
        for edit in patches.edits() {
            check_structural_and_imports(self, edit)?;
            let Some((_, span)) = self.locate(edit.addr) else {
                return Err(PatchError::UnmappedAddress { addr: edit.addr, len: edit.len() });
            };
            let Some(actual) = span.bytes.get(..edit.len()) else {
                return Err(PatchError::UnmappedAddress { addr: edit.addr, len: edit.len() });
            };
            if let Some((offset, (&expected, &got))) = edit
                .original
                .iter()
                .zip(actual.iter())
                .enumerate()
                .find(|(_, (e, a))| e != a)
            {
                return Err(PatchError::OriginalMismatch {
                    addr: edit.addr,
                    offset,
                    expected,
                    actual: got,
                });
            }
        }
        let raw_edits: Vec<(u64, &[u8])> = patches
            .edits()
            .iter()
            .map(|e| (e.addr, e.replacement.as_slice()))
            .collect();
        let eff = if patches.is_empty() {
            base_sha1.clone()
        } else {
            effective_digest_for_revision(&base_sha1, self.target(), static_base, &patches)
        };
        let bytes = match self.bytes() {
            ImageBytes::Elf(elf) => {
                ImageBytes::Elf(Box::new(elf.clone_with_patches(&raw_edits, eff.clone())))
            }
            ImageBytes::Pe(pe) => {
                ImageBytes::Pe(Box::new(pe.clone_with_patches(&raw_edits, eff.clone())))
            }
            ImageBytes::N64(image) => {
                ImageBytes::N64(image.clone_with_patches(&raw_edits))
            }
            ImageBytes::Gba { rom, symbols } => {
                let mut patched_rom = rom.clone();
                for &(addr, repl) in &raw_edits {
                    let off = (addr - gba_image::ROM) as usize;
                    patched_rom[off..off + repl.len()].copy_from_slice(repl);
                }
                ImageBytes::Gba { rom: patched_rom, symbols: symbols.clone() }
            }
        };
        let effective_sha1 = eff;
        let static_dispatch = match &self.static_dispatch {
            ReadView::Executable(p) => ReadView::Executable(*p),
            ReadView::MatchedCartridge(r) => ReadView::MatchedCartridge(r.clone()),
            ReadView::FoldableRom => ReadView::FoldableRom,
            ReadView::MutableBoot => ReadView::MutableBoot,
        };
        let numeric = match &self.numeric {
            ReadView::Executable(p) => ReadView::Executable(*p),
            ReadView::MatchedCartridge(r) => ReadView::MatchedCartridge(r.clone()),
            ReadView::FoldableRom => ReadView::FoldableRom,
            ReadView::MutableBoot => ReadView::MutableBoot,
        };
        let mapping = CheckedMapping {
            placement: self.mapping.placement,
            coordinates: self.mapping.coordinates.clone(),
            file: self.mapping.file.clone(),
        };
        let executable = ExecutableExtents {
            ranges: self.executable.ranges.clone(),
            scopes: self.executable.scopes.clone(),
        };
        let symbols = SymbolCatalog {
            functions: self.symbols.functions.clone(),
            objects: self.symbols.objects.clone(),
        };
        let admitted = AdmittedImage {
            bytes,
            target: self.target,
            identity: ImageIdentity {
                digest: effective_sha1.clone(),
                matched_symbols: self.identity.matched_symbols,
                revision_id,
            },
            mapping,
            executable,
            static_dispatch,
            numeric,
            symbols,
        };
        Ok(ImageRevision {
            base_sha1,
            effective_sha1,
            revision_id,
            patches,
            admitted,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AdmissionPolicy, ImageSource, PlacementRequest, admit};

    #[test]
    fn patch_set_rejects_empty_mismatch_unsorted_overlap_and_original_diff() {
        assert!(matches!(
            PatchEdit::new(0x100, vec![], vec![], None),
            Err(PatchError::EmptyEdit { .. })
        ));
        assert!(matches!(
            PatchEdit::new(0x100, vec![1], vec![1, 2], None),
            Err(PatchError::LengthMismatch { .. })
        ));
        assert!(matches!(
            PatchEdit::new(0x100, vec![0x90], vec![0x90], None),
            Err(PatchError::NoOpEdit { .. })
        ));
        let e1 = PatchEdit::new(0x200, vec![1, 2], vec![3, 4], None).expect("e1");
        let e2 = PatchEdit::new(0x100, vec![5], vec![6], None).expect("e2");
        assert!(matches!(
            PatchSet::from_edits(vec![e1.clone(), e2.clone()]),
            Err(PatchError::UnsortedOrOverlapping { .. })
        ));
        let e3 = PatchEdit::new(0x100, vec![5, 6], vec![7, 8], None).expect("e3");
        let e4 = PatchEdit::new(0x101, vec![6], vec![9], None).expect("e4");
        assert!(matches!(
            PatchSet::from_edits(vec![e3, e4]),
            Err(PatchError::UnsortedOrOverlapping { .. })
        ));
        let sorted = PatchSet::sorted(vec![e1, e2]).expect("sorted");
        assert_eq!(sorted.edits()[0].addr, 0x100);
        let inv = sorted.invert();
        assert_eq!(sorted.edits()[0].replacement, inv.edits()[0].original);

        // GBA raw cartridge: structural header/GPIO rejected, code edit succeeds & changes effective_sha1.
        let rom = vec![0u8; 0x200];
        let base = admit(
            ImageSource::Gba { rom: &rom, symbols: None },
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .expect("gba base");
        for addr in [0x0800_0004u64, 0x0800_00c4, 0x0800_00ff] {
            let ps = PatchSet::from_edits(vec![PatchEdit::new(addr, vec![0], vec![1], None).expect("e")]).expect("ps");
            assert!(matches!(base.with_patch_set(ps), Err(PatchError::StructuralRegion { .. })), "addr={addr:#x}");
        }
        let bad_orig = PatchSet::from_edits(vec![PatchEdit::new(0x0800_0100, vec![0xaa], vec![0xbb], None).expect("e")]).expect("ps");
        assert!(matches!(base.with_patch_set(bad_orig), Err(PatchError::OriginalMismatch { .. })));

        let good = PatchSet::from_edits(vec![PatchEdit::new(0x0800_0100, vec![0, 0], vec![0x00, 0xbf], Some("nop".into())).expect("e")]).expect("ps");
        let rev = base.with_patch_set(good).expect("rev");
        assert!(rev.is_patched());
        assert!(!rev.revision_id().is_base());
        assert_ne!(rev.base_sha1(), rev.effective_sha1());
        assert_eq!(rev.admitted_image().digest(), rev.effective_sha1());
        assert_eq!(rev.revision_id().to_id_string().parse::<RevisionId>(), Ok(rev.revision_id()));
        assert_eq!(rev.revision_id().short().len(), 12);
        assert_eq!(rev.admitted_image().locate(0x0800_0100).expect("loc").1.bytes[..2], [0x00, 0xbf]);
        assert!(rev.is_symbol_patched(0x0800_0100, 4));
        assert!(!rev.is_symbol_patched(0x0800_0110, 4));
        // Patched ImageRevision cannot be rewrapped as Base.
        assert_eq!(rev.admitted_image().revision_id(), rev.revision_id());
        assert!(rev.admitted_image().is_patched());
        assert!(matches!(rev.admitted_image().with_patch_set(PatchSet::empty()), Err(PatchError::AlreadyPatched)));
        // Effective digest is domain-separated, never raw patched ROM SHA-1.
        let mut alt_rom = rom.clone();
        alt_rom[0x100..0x102].copy_from_slice(&[0x00, 0xbf]);
        assert_ne!(rev.effective_sha1(), crate::hex_digest(image_sha1(&alt_rom)));

        // Empty patch set yields base identity.
        let base_rev = base.with_patch_set(PatchSet::empty()).expect("empty rev");
        assert!(!base_rev.is_patched());
        assert!(base_rev.revision_id().is_base());
        assert_eq!(base_rev.effective_sha1(), base.digest());

        // N64 boot header rejected cleanly.
        let mut n64_rom = vec![0u8; n64::BOOT_START + 16];
        n64_rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        n64_rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
        let n64_base = admit(
            ImageSource::N64(n64_rom),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .expect("n64 base");
        let hdr_patch = PatchSet::from_edits(vec![PatchEdit::new(0x4, vec![0], vec![1], None).expect("e")]).expect("ps");
        assert!(matches!(n64_base.with_patch_set(hdr_patch), Err(PatchError::StructuralRegion { .. })));
        // N64 IPL3 alias (0xa400_0040) rejected even when admitted as entry.
        let mut n64_ipl = vec![0u8; n64::BOOT_START + 16];
        n64_ipl[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
        n64_ipl[8..12].copy_from_slice(&0xa400_0040u32.to_be_bytes());
        let n64_ipl_base = admit(
            ImageSource::N64(n64_ipl),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .expect("n64 ipl base");
        let alias_patch = PatchSet::from_edits(vec![
            PatchEdit::new(0xffff_ffff_a400_0040, vec![0], vec![1], None).expect("e"),
        ])
        .expect("ps");
        assert!(matches!(n64_ipl_base.with_patch_set(alias_patch), Err(PatchError::StructuralRegion { .. })));
    }
}
