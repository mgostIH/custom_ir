//! Mandatory remote executable-byte attestation before IRPB `Hello`.
use std::{fs::File, io::Read};

use ir_protocol::{
    AddrSpan, AttestationReport, CodeGeneration, EvidenceLevel, ImageDigest, LoadedObject,
    ObjectId, Placement, image_sha1, truncate_attestation_detail,
};

use crate::{
    rsp::{Offsets, ReadMemError, RspClient},
    xml::{XmlLibrary, parse_libraries_svr4_xml, parse_libraries_xml},
};

pub const MAX_ATTEST_SAMPLE_BYTES: usize = 4096;
pub const MAX_ATTEST_SPANS: usize = 64;
pub const MAX_RELOC_OFFSETS: usize = 65_536;
pub const MAX_REVERIFY_BYTES: u64 = 512 * 1024;
pub const MAX_PATCH_OVERLAY_EDITS: usize = 4096;
pub const MAX_PATCH_OVERLAY_BYTES: usize = 64 * 1024;
const MAX_IMAGE_BYTES: u64 = 512 << 20;

/// One validated fixed-length patch overlay applied in memory to expected remote
/// bytes before executable attestation (never touches the bound file on disk).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PatchOverlayEdit {
    pub static_va: u64,
    pub file_offset: u64,
    pub original: Vec<u8>,
    pub replacement: Vec<u8>,
}

/// Static placement bases used when translating patched VAs to adapter spans
/// and hashing the domain-separated effective image digest.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PatchBases {
    pub static_base: u64,
    pub patch_static_base: Option<u64>,
}

/// Validate sorted, non-overlapping patch overlays against the bound base image,
/// reject overlaps with `DIR64` relocations or inconsistent `exec_spans`, apply
/// replacements in memory, and return the domain-separated effective SHA-1
/// matching `ir_image::patch::effective_digest_for_revision`.
pub fn apply_patch_overlays(
    image_bytes: &mut [u8],
    base_sha1: ImageDigest,
    target: ir_protocol::MachineTarget,
    bases: PatchBases,
    exec_spans: &[AttestSpan],
    reloc_specs: &[RelocSpec],
    edits: &[PatchOverlayEdit],
) -> Result<ImageDigest, String> {
    if edits.is_empty() {
        return Ok(base_sha1);
    }
    if edits.len() > MAX_PATCH_OVERLAY_EDITS {
        return Err(format!("too many --patch-overlay entries (max {MAX_PATCH_OVERLAY_EDITS})"));
    }
    let static_base = bases.static_base;
    let exec_base = bases.patch_static_base.unwrap_or(static_base);
    let mut total = 0usize;
    let mut prev_va_end = 0u64;
    let mut file_ranges: Vec<(u64, u64)> = Vec::with_capacity(edits.len());
    for (i, edit) in edits.iter().enumerate() {
        if edit.original.is_empty() || edit.original.len() != edit.replacement.len() {
            return Err(format!("invalid patch overlay length at {:#x}", edit.static_va));
        }
        if edit.original == edit.replacement {
            return Err(format!("no-op patch overlay at {:#x}", edit.static_va));
        }
        let len = edit.original.len();
        total = total
            .checked_add(len)
            .ok_or("patch overlay total bytes overflow")?;
        if total > MAX_PATCH_OVERLAY_BYTES {
            return Err(format!("patch overlay total bytes exceed {MAX_PATCH_OVERLAY_BYTES}"));
        }
        let va_end = edit
            .static_va
            .checked_add(len as u64)
            .ok_or_else(|| format!("patch overlay VA overflows at {:#x}", edit.static_va))?;
        if i > 0 && edit.static_va < prev_va_end {
            return Err(format!("patch overlay edits must be strictly sorted and non-overlapping at {:#x}", edit.static_va));
        }
        prev_va_end = va_end;
        let span_va = match target.profile().format() {
            ir_protocol::BinaryFormat::GbaRom | ir_protocol::BinaryFormat::N64 => edit.static_va,
            ir_protocol::BinaryFormat::Elf
            | ir_protocol::BinaryFormat::Pe
            | ir_protocol::BinaryFormat::Raw => edit
                .static_va
                .checked_sub(exec_base)
                .and_then(|rva| rva.checked_add(static_base))
                .ok_or_else(|| format!("patch overlay VA {:#x} outside --patch-static-base {exec_base:#x}", edit.static_va))?,
        };
        let span_edit_end = span_va
            .checked_add(len as u64)
            .ok_or_else(|| format!("patch overlay translated VA overflows at {span_va:#x}"))?;
        let file_end = edit
            .file_offset
            .checked_add(len as u64)
            .ok_or_else(|| format!("patch overlay file offset overflows at {:#x}", edit.file_offset))?;
        if file_end > image_bytes.len() as u64 {
            return Err(format!("patch overlay file range {:#x}..{file_end:#x} past end of image", edit.file_offset));
        }
        let mut matched_span = false;
        for span in exec_spans {
            let span_va_end = span.static_va.saturating_add(span.len);
            let span_file_end = span.file_offset.saturating_add(span.len);
            let va_hit = span_va < span_va_end && span.static_va < span_edit_end;
            let file_hit = edit.file_offset < span_file_end && span.file_offset < file_end;
            if va_hit {
                if span_va < span.static_va || span_edit_end > span_va_end {
                    return Err(format!("patch overlay at {:#x} straddles exec span boundary {:#x}..{span_va_end:#x}", edit.static_va, span.static_va));
                }
                let expected_off = span.file_offset.saturating_add(span_va - span.static_va);
                if edit.file_offset != expected_off {
                    return Err(format!(
                        "patch overlay file offset mismatch at {:#x}: expected {expected_off:#x}, got {:#x}",
                        edit.static_va, edit.file_offset
                    ));
                }
                matched_span = true;
            } else if file_hit {
                return Err(format!(
                    "patch overlay at {:#x} aliases exec span file range {:#x}..{span_file_end:#x}",
                    edit.static_va, span.file_offset
                ));
            }
        }
        if !matched_span {
            return Err(format!(
                "patch overlay at {:#x} ({len}B) lies outside attested executable spans",
                edit.static_va
            ));
        }
        for reloc in reloc_specs {
            let backed = reloc.orig_word.map_or(8u64, |(_, n)| u64::from(n));
            let reloc_end = reloc.file_offset.saturating_add(backed);
            if edit.file_offset < reloc_end && reloc.file_offset < file_end {
                return Err(format!(
                    "patch overlay at {:#x} overlaps DIR64 relocation slot at file offset {:#x}",
                    edit.static_va, reloc.file_offset
                ));
            }
        }
        file_ranges.push((edit.file_offset, file_end));
        let start = edit.file_offset as usize;
        let end = file_end as usize;
        if image_bytes[start..end] != edit.original[..] {
            return Err(format!(
                "patch overlay original byte mismatch at {:#x} (file offset {:#x})",
                edit.static_va, edit.file_offset
            ));
        }
    }
    file_ranges.sort_unstable();
    for pair in file_ranges.windows(2) {
        if pair[0].1 > pair[1].0 {
            return Err(format!("patch overlay edits overlap in file offset space at {:#x}", pair[1].0));
        }
    }
    for edit in edits {
        let start = edit.file_offset as usize;
        let end = start + edit.replacement.len();
        image_bytes[start..end].copy_from_slice(&edit.replacement);
    }
    let base_hex = base_sha1.to_string();
    let (isa, abi) = target.identity();
    // Matches `AdmittedImage::load_base()` in `ir-image`, which reports 0 for
    // `Placement::Cartridge` (GBA) and `Placement::MappedBoot` (N64).
    let rev_base = match target.profile().format() {
        ir_protocol::BinaryFormat::GbaRom | ir_protocol::BinaryFormat::N64 => 0,
        ir_protocol::BinaryFormat::Elf
        | ir_protocol::BinaryFormat::Pe
        | ir_protocol::BinaryFormat::Raw => exec_base,
    };
    let mut data = Vec::new();
    data.extend_from_slice(b"custom-ir-patched-image-v1\0");
    data.extend_from_slice(&(base_hex.len() as u32).to_le_bytes());
    data.extend_from_slice(base_hex.as_bytes());
    data.extend_from_slice(&(isa.len() as u32).to_le_bytes());
    data.extend_from_slice(isa.as_bytes());
    data.extend_from_slice(&(abi.len() as u32).to_le_bytes());
    data.extend_from_slice(abi.as_bytes());
    data.extend_from_slice(&rev_base.to_le_bytes());
    data.extend_from_slice(&(edits.len() as u64).to_le_bytes());
    for edit in edits {
        data.extend_from_slice(&edit.static_va.to_le_bytes());
        data.extend_from_slice(&(edit.original.len() as u64).to_le_bytes());
        data.extend_from_slice(&edit.original);
        data.extend_from_slice(&edit.replacement);
    }
    Ok(ImageDigest(image_sha1(&data)))
}

/// Describes an immutable executable segment inside the local image file.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AttestSpan {
    pub file_offset: u64,
    pub static_va: u64,
    pub len: u64,
}

/// Describes a DIR64 relocation slot inside a sampled executable window.
/// `orig_word` carries `(zero_padded_le_word, backed_len)` when the slot
/// straddles a section's file-backed/zero-fill boundary (`1 <= backed_len <= 8`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RelocSpec {
    pub file_offset: u64,
    pub orig_word: Option<(u64, u8)>,
}

impl RelocSpec {
    fn checked_end(&self, image_len: usize) -> Result<u64, String> {
        let off = self.file_offset;
        let backed = match self.orig_word {
            Some((_, n @ 1..=8)) => u64::from(n),
            Some((_, n)) => return Err(format!("DIR64 relocation backed_len {n} out of range 1..=8 at {off:#x}")),
            None => 8,
        };
        let end = off.checked_add(backed)
            .ok_or_else(|| format!("DIR64 relocation offset {off:#x} overflows"))?;
        if end > image_len as u64 {
            return Err(format!("DIR64 relocation offset {off:#x} past end of image"));
        }
        Ok(end)
    }
}

#[derive(Clone, Debug)]
pub struct RemotePlacement {
    pub placement: Placement,
    /// Verified executable spans in runtime VA coordinates (for write-overlap detection).
    pub exec_spans_runtime: Vec<AddrSpan>,
    /// Expected relocated bytes for stop-time reverification when initial tier is `VerifiedAtStop`.
    pub reverify_spans: Vec<(AddrSpan, Vec<u8>)>,
    /// Loaded objects with verified content digests (main executable only unless a
    /// remote library's digest is independently verified).
    pub objects: Vec<LoadedObject>,
    /// Unverified remote library entries reported by `libraries.xml` (kept out of
    /// `LoadedObject` identity normalization so distinct libraries never collide).
    pub libraries: Vec<XmlLibrary>,
    /// Honest runtime byte-correspondence tier established during attach.
    pub attestation: AttestationReport,
}

enum SampleError {
    /// Synchronized mismatch or RSP `E..` reply (waivable by `--allow-unverified`).
    Mismatch(String),
    /// Timeout, EOF, malformed reply, or invalid local spec (never waived).
    Fatal(String),
}

fn validate_reloc_specs(image_len: usize, relocs: &[RelocSpec]) -> Result<(), String> {
    if relocs.len() > MAX_RELOC_OFFSETS {
        return Err(format!("too many --reloc-dir64-off entries (max {MAX_RELOC_OFFSETS})"));
    }
    let mut prev_end = 0u64;
    for (i, spec) in relocs.iter().enumerate() {
        let off = spec.file_offset;
        let end = spec.checked_end(image_len)?;
        if i > 0 && off < prev_end {
            return Err(format!("DIR64 relocation offsets unsorted or overlapping at {off:#x}"));
        }
        prev_end = end;
    }
    Ok(())
}

/// Compute SHA-1 of the bound local image file with a strict 512 MiB cap.
pub fn file_sha1(path: &std::path::Path) -> Result<(ImageDigest, u64), String> {
    let (bytes, digest) = read_and_sha1(path)?;
    Ok((digest, bytes.len() as u64))
}

/// Read a regular image file once without blocking on FIFOs, capped at 512 MiB,
/// returning the exact immutable buffer whose SHA-1 was computed.
pub fn read_and_sha1(path: &std::path::Path) -> Result<(Vec<u8>, ImageDigest), String> {
    let pre = std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if !pre.is_file() {
        return Err(format!("{}: bound image must be a regular file", path.display()));
    }
    if pre.len() > MAX_IMAGE_BYTES {
        return Err(format!("{}: image exceeds 512 MiB limit", path.display()));
    }
    let mut f = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let meta = f.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: bound image must be a regular file", path.display()));
    }
    if meta.len() > MAX_IMAGE_BYTES {
        return Err(format!("{}: image exceeds 512 MiB limit", path.display()));
    }
    let mut buf = Vec::with_capacity(meta.len() as usize);
    f.by_ref()
        .take(MAX_IMAGE_BYTES + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if buf.len() as u64 > MAX_IMAGE_BYTES {
        return Err(format!("{}: image exceeds 512 MiB limit", path.display()));
    }
    let digest = ImageDigest(image_sha1(&buf));
    Ok((buf, digest))
}

/// Resolve runtime base and verify sampled executable bytes from the remote
/// GDB stub against the bound local image file before answering IRPB `Hello`.
pub fn attest_remote(
    client: &mut RspClient,
    image_path: &std::path::Path,
    expected_sha1: ImageDigest,
    static_base: u64,
    explicit_runtime_base: Option<u64>,
    spans: &[AttestSpan],
) -> Result<RemotePlacement, String> {
    let (bytes, actual_sha1) = read_and_sha1(image_path)?;
    if actual_sha1 != expected_sha1 {
        return Err(format!(
            "{}: image SHA-1 mismatch (expected {expected_sha1}, actual {actual_sha1})",
            image_path.display()
        ));
    }
    attest_remote_bytes(
        client,
        &bytes,
        image_path,
        expected_sha1,
        static_base,
        explicit_runtime_base,
        spans,
        &[],
    )
}

/// Verify sampled executable bytes against the exact immutable buffer whose SHA-1
/// was already verified, separating full placement `map_spans` from `exec_spans`.
#[allow(clippy::too_many_arguments)]
pub fn attest_remote_bytes(
    client: &mut RspClient,
    image_bytes: &[u8],
    image_path: &std::path::Path,
    expected_sha1: ImageDigest,
    static_base: u64,
    explicit_runtime_base: Option<u64>,
    exec_spans: &[AttestSpan],
    map_spans: &[AddrSpan],
) -> Result<RemotePlacement, String> {
    attest_remote_bytes_with_options(
        client,
        image_bytes,
        image_path,
        expected_sha1,
        static_base,
        explicit_runtime_base,
        exec_spans,
        map_spans,
        &[],
        false,
    )
}

/// Relocation- and unverified-attach-aware remote executable-byte attestation.
///
/// Reports `VerifiedAtStop` only when every byte of every `exec_span` matched,
/// `Sampled` when only head/tail samples matched, and `Unverified` (preserving
/// mismatch detail) when `allow_unverified` permits attaching past a mismatch.
/// Never claims `VerifiedInterval`, because GDB RSP cannot guarantee remote
/// immutability across execution intervals.
#[allow(clippy::too_many_arguments)]
pub fn attest_remote_bytes_with_options(
    client: &mut RspClient,
    image_bytes: &[u8],
    image_path: &std::path::Path,
    expected_sha1: ImageDigest,
    static_base: u64,
    explicit_runtime_base: Option<u64>,
    exec_spans: &[AttestSpan],
    map_spans: &[AddrSpan],
    reloc_dir64_offsets: &[u64],
    allow_unverified: bool,
) -> Result<RemotePlacement, String> {
    let specs: Vec<RelocSpec> = reloc_dir64_offsets
        .iter()
        .map(|&file_offset| RelocSpec { file_offset, orig_word: None })
        .collect();
    attest_remote_bytes_with_relocs(
        client,
        image_bytes,
        image_path,
        expected_sha1,
        static_base,
        explicit_runtime_base,
        exec_spans,
        map_spans,
        &specs,
        allow_unverified,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn attest_remote_bytes_with_relocs(
    client: &mut RspClient,
    image_bytes: &[u8],
    image_path: &std::path::Path,
    expected_sha1: ImageDigest,
    static_base: u64,
    explicit_runtime_base: Option<u64>,
    exec_spans: &[AttestSpan],
    map_spans: &[AddrSpan],
    reloc_specs: &[RelocSpec],
    allow_unverified: bool,
) -> Result<RemotePlacement, String> {
    attest_remote_bytes_with_overlays(
        client,
        image_bytes,
        image_path,
        expected_sha1,
        static_base,
        explicit_runtime_base,
        exec_spans,
        map_spans,
        reloc_specs,
        &[],
        None,
        allow_unverified,
    )
}

struct Elf64PieHeader {
    big_endian: bool,
    e_entry: u64,
    pt_phdr_vaddr: Option<u64>,
}

fn parse_x86_64_pie_header(bytes: &[u8]) -> Option<Elf64PieHeader> {
    if bytes.len() < 64 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 2 {
        return None;
    }
    let big_endian = match bytes[5] {
        1 => false,
        2 => true,
        _ => return None,
    };
    let rd16 = |off: usize| -> Option<u16> {
        let s: [u8; 2] = bytes.get(off..off + 2)?.try_into().ok()?;
        Some(if big_endian { u16::from_be_bytes(s) } else { u16::from_le_bytes(s) })
    };
    let rd32 = |off: usize| -> Option<u32> {
        let s: [u8; 4] = bytes.get(off..off + 4)?.try_into().ok()?;
        Some(if big_endian { u32::from_be_bytes(s) } else { u32::from_le_bytes(s) })
    };
    let rd64 = |off: usize| -> Option<u64> {
        let s: [u8; 8] = bytes.get(off..off + 8)?.try_into().ok()?;
        Some(if big_endian { u64::from_be_bytes(s) } else { u64::from_le_bytes(s) })
    };
    let e_type = rd16(16)?;
    let e_machine = rd16(18)?;
    if e_type != 3 || e_machine != 62 {
        return None;
    }
    let e_entry = rd64(24)?;
    let e_phoff = rd64(32)?;
    let e_phentsize = usize::from(rd16(54)?);
    let e_phnum = usize::from(rd16(56)?);
    let mut pt_phdr_vaddr = None;
    if e_phentsize >= 56 && e_phoff != 0 {
        for i in 0..e_phnum.min(128) {
            let off = usize::try_from(e_phoff).ok()?.checked_add(i.checked_mul(e_phentsize)?)?;
            if off.checked_add(56)? > bytes.len() {
                break;
            }
            if rd32(off)? == 6 {
                pt_phdr_vaddr = rd64(off + 16);
                break;
            }
        }
    }
    Some(Elf64PieHeader {
        big_endian,
        e_entry,
        pt_phdr_vaddr,
    })
}

fn pie_slide_from_auxv(hdr: &Elf64PieHeader, auxv_bytes: &[u8]) -> Option<u64> {
    const AT_NULL: u64 = 0;
    const AT_PHDR: u64 = 3;
    const AT_ENTRY: u64 = 9;
    let rd64 = |off: usize| -> Option<u64> {
        let s: [u8; 8] = auxv_bytes.get(off..off + 8)?.try_into().ok()?;
        Some(if hdr.big_endian { u64::from_be_bytes(s) } else { u64::from_le_bytes(s) })
    };
    let mut at_entry = None;
    let mut at_phdr = None;
    let mut off = 0usize;
    while off + 16 <= auxv_bytes.len() {
        let tag = rd64(off)?;
        let val = rd64(off + 8)?;
        off += 16;
        if tag == AT_NULL {
            break;
        }
        if tag == AT_ENTRY {
            at_entry = Some(val);
        } else if tag == AT_PHDR {
            at_phdr = Some(val);
        }
    }
    if hdr.e_entry != 0
        && let Some(entry_rt) = at_entry
        && let Some(slide) = entry_rt.checked_sub(hdr.e_entry)
    {
        return Some(slide);
    }
    if let (Some(phdr_vaddr), Some(phdr_rt)) = (hdr.pt_phdr_vaddr, at_phdr)
        && let Some(slide) = phdr_rt.checked_sub(phdr_vaddr)
    {
        return Some(slide);
    }
    None
}

#[allow(clippy::too_many_arguments)]
pub fn attest_remote_bytes_with_overlays(
    client: &mut RspClient,
    image_bytes: &[u8],
    image_path: &std::path::Path,
    expected_sha1: ImageDigest,
    static_base: u64,
    explicit_runtime_base: Option<u64>,
    exec_spans: &[AttestSpan],
    map_spans: &[AddrSpan],
    reloc_specs: &[RelocSpec],
    patch_overlays: &[PatchOverlayEdit],
    patch_static_base: Option<u64>,
    allow_unverified: bool,
) -> Result<RemotePlacement, String> {
    if exec_spans.is_empty() {
        return Err("remote attestation requires at least one executable span (--exec-span)".into());
    }
    if exec_spans.len() > MAX_ATTEST_SPANS {
        return Err(format!("too many attestation spans (max {MAX_ATTEST_SPANS})"));
    }
    validate_reloc_specs(image_bytes.len(), reloc_specs)?;
    // Validate every local executable span strictly before issuing any RSP reads,
    // even when `allow_unverified` is enabled.
    let mut total_exec_bytes = 0u64;
    for span in exec_spans {
        if span.len == 0 {
            return Err("attestation span length must be nonzero".into());
        }
        let end = span
            .file_offset
            .checked_add(span.len)
            .ok_or("span file offset overflow")?;
        if end > image_bytes.len() as u64 {
            return Err(format!(
                "bound image span {:#x}..{end:#x} past end of image ({:#x})",
                span.file_offset,
                image_bytes.len()
            ));
        }
        total_exec_bytes = total_exec_bytes
            .checked_add(span.len)
            .ok_or("total executable span length overflow")?;
    }

    let mut libraries = Vec::new();
    let mut lib_base = None;
    if client.features.has_libraries
        && let Ok(Some(raw_xml)) = client.qxfer_read("libraries", "")
        && let Ok(text) = std::str::from_utf8(&raw_xml)
        && let Ok(libs) = parse_libraries_xml(text)
    {
        let image_name = image_path.file_name();
        for lib in libs {
            if lib_base.is_none()
                && image_name.is_some()
                && std::path::Path::new(&lib.name).file_name() == image_name
            {
                lib_base = Some(lib.segment_base);
            }
            libraries.push(lib);
        }
    }
    // Also gather SVR4 shared-library inventory strictly as unverified metadata
    // (never inserted into attested `objects: Vec<LoadedObject>`).
    if client.features.has_libraries_svr4
        && let Ok(Some(raw_xml)) = client.read_libraries_svr4()
        && let Ok(text) = std::str::from_utf8(&raw_xml)
        && let Ok(libs) = parse_libraries_svr4_xml(text)
    {
        for lib in libs {
            if !libraries.iter().any(|existing| existing == &lib) {
                libraries.push(lib);
            }
        }
    }
    let qoffset_base = if explicit_runtime_base.is_none() {
        match client.qoffsets()? {
            Some(Offsets::Reloc { text: Some(off), .. }) => static_base.checked_add(off),
            Some(Offsets::TextSeg { text_seg, .. }) => {
                let first_va = exec_spans[0].static_va;
                let slide = text_seg.wrapping_sub(first_va);
                Some(static_base.wrapping_add(slide))
            }
            Some(Offsets::Reloc { text: None, .. }) | None => None,
        }
    } else {
        None
    };
    let pie_header = parse_x86_64_pie_header(image_bytes);
    let auxv_base = if explicit_runtime_base.is_none()
        && qoffset_base.is_none()
        && let Some(ref hdr) = pie_header
        && client.features.has_auxv
    {
        match client.read_auxv_raw()? {
            Some(auxv_bytes) => pie_slide_from_auxv(hdr, &auxv_bytes).and_then(|slide| static_base.checked_add(slide)),
            None => None,
        }
    } else {
        None
    };
    // Prefer explicit base, then qOffsets, then auxv (PIE), then libraries.xml basename match.
    let runtime_base = match explicit_runtime_base
        .or(qoffset_base)
        .or(auxv_base)
        .or(lib_base)
    {
        Some(base) => base,
        None if pie_header.is_some() => {
            return Err("PIE runtime placement unknown; pass --runtime-base".into());
        }
        None => static_base,
    };
    let slide = runtime_base.wrapping_sub(static_base);

    let mut exec_spans_runtime = Vec::with_capacity(exec_spans.len());
    let mut reverify_spans = Vec::new();
    let keep_reverify = total_exec_bytes <= MAX_REVERIFY_BYTES;
    let mut verified_bytes = 0u64;
    let mut mismatch_detail: Option<String> = None;
    let mut covered_windows: Vec<(u64, u64)> = Vec::new();
    for span in exec_spans {
        let runtime_va = span.static_va.wrapping_add(slide);
        let mapped = AddrSpan::new(runtime_va, span.len).map_err(|e| e.to_string())?;
        exec_spans_runtime.push(mapped);

        // Verify head and tail (covering spans of 1..=8192 bytes completely).
        let head_len = (span.len as usize).min(MAX_ATTEST_SAMPLE_BYTES);
        covered_windows.push((span.static_va, span.static_va.saturating_add(head_len as u64)));
        match verify_sample(client, image_bytes, span.file_offset, runtime_va, head_len, reloc_specs, slide) {
            Ok(expected_bytes) => {
                verified_bytes = verified_bytes.saturating_add(head_len as u64);
                if keep_reverify {
                    let span_va = AddrSpan::new(runtime_va, head_len as u64).map_err(|e| e.to_string())?;
                    reverify_spans.push((span_va, expected_bytes));
                }
            }
            Err(SampleError::Mismatch(diag)) if allow_unverified => {
                if mismatch_detail.is_none() {
                    mismatch_detail = Some(diag);
                }
            }
            Err(SampleError::Mismatch(diag) | SampleError::Fatal(diag)) => return Err(diag),
        }
        if span.len as usize > MAX_ATTEST_SAMPLE_BYTES {
            let tail_len = (span.len as usize - MAX_ATTEST_SAMPLE_BYTES).min(MAX_ATTEST_SAMPLE_BYTES);
            let tail_off = span.len - tail_len as u64;
            let file_off = span.file_offset.checked_add(tail_off).ok_or("span file offset overflow")?;
            let va = runtime_va.checked_add(tail_off).ok_or("span runtime VA overflow")?;
            let tail_static = span.static_va.saturating_add(tail_off);
            covered_windows.push((tail_static, tail_static.saturating_add(tail_len as u64)));
            match verify_sample(client, image_bytes, file_off, va, tail_len, reloc_specs, slide) {
                Ok(expected_bytes) => {
                    verified_bytes = verified_bytes.saturating_add(tail_len as u64);
                    if keep_reverify {
                        let span_va = AddrSpan::new(va, tail_len as u64).map_err(|e| e.to_string())?;
                        reverify_spans.push((span_va, expected_bytes));
                    }
                }
                Err(SampleError::Mismatch(diag)) if allow_unverified => {
                    if mismatch_detail.is_none() {
                        mismatch_detail = Some(diag);
                    }
                }
                Err(SampleError::Mismatch(diag) | SampleError::Fatal(diag)) => return Err(diag),
            }
        }
    }
    // Explicitly verify any patch overlay bytes that fell outside the sampled
    // head/tail windows (e.g. middle of a >8 KiB executable section).
    covered_windows.sort_unstable();
    let patch_base = patch_static_base.unwrap_or(static_base);
    for edit in patch_overlays {
        let edit_span_va = if exec_spans.iter().any(|s| {
            let s_end = s.static_va.saturating_add(s.len);
            edit.static_va >= s.static_va
                && edit.static_va < s_end
                && edit.file_offset == s.file_offset.saturating_add(edit.static_va - s.static_va)
        }) {
            edit.static_va
        } else {
            edit.static_va
                .checked_sub(patch_base)
                .and_then(|rva| rva.checked_add(static_base))
                .ok_or("patch verify VA outside --patch-static-base")?
        };
        let mut cursor = edit_span_va;
        let edit_end = edit_span_va.saturating_add(edit.original.len() as u64);
        for &(win_lo, win_hi) in &covered_windows {
            if win_hi <= cursor {
                continue;
            }
            if win_lo >= edit_end {
                break;
            }
            if cursor < win_lo {
                let seg_len = (win_lo - cursor) as usize;
                let off = edit.file_offset.checked_add(cursor - edit_span_va).ok_or("patch verify offset overflow")?;
                let va = cursor.wrapping_add(slide);
                match verify_sample(client, image_bytes, off, va, seg_len, reloc_specs, slide) {
                    Ok(expected_bytes) => {
                        verified_bytes = verified_bytes.saturating_add(seg_len as u64);
                        if keep_reverify {
                            let span_va = AddrSpan::new(va, seg_len as u64).map_err(|e| e.to_string())?;
                            reverify_spans.push((span_va, expected_bytes));
                        }
                    }
                    Err(SampleError::Mismatch(diag)) if allow_unverified => {
                        if mismatch_detail.is_none() {
                            mismatch_detail = Some(diag);
                        }
                    }
                    Err(SampleError::Mismatch(diag) | SampleError::Fatal(diag)) => return Err(diag),
                }
            }
            cursor = cursor.max(win_hi);
        }
        if cursor < edit_end {
            let seg_len = (edit_end - cursor) as usize;
            let off = edit.file_offset.checked_add(cursor - edit_span_va).ok_or("patch verify offset overflow")?;
            let va = cursor.wrapping_add(slide);
            match verify_sample(client, image_bytes, off, va, seg_len, reloc_specs, slide) {
                Ok(expected_bytes) => {
                    verified_bytes = verified_bytes.saturating_add(seg_len as u64);
                    if keep_reverify {
                        let span_va = AddrSpan::new(va, seg_len as u64).map_err(|e| e.to_string())?;
                        reverify_spans.push((span_va, expected_bytes));
                    }
                }
                Err(SampleError::Mismatch(diag)) if allow_unverified => {
                    if mismatch_detail.is_none() {
                        mismatch_detail = Some(diag);
                    }
                }
                Err(SampleError::Mismatch(diag) | SampleError::Fatal(diag)) => return Err(diag),
            }
        }
    }
    let mapping_spans = if map_spans.is_empty() {
        exec_spans_runtime.clone()
    } else {
        map_spans
            .iter()
            .map(|s| AddrSpan::new(s.start.wrapping_add(slide), s.len).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?
    };

    // Fail closed if the main executable descriptor itself is invalid.
    // Unverified remote libraries are intentionally excluded from `objects` so they
    // never share a bogus all-zero digest in differential identity normalization.
    let mut objects = Vec::new();
    let main_obj = LoadedObject {
        id: ObjectId(0),
        digest: expected_sha1,
        runtime_base,
        spans: mapping_spans.clone(),
        name: image_path.file_name().and_then(|n| n.to_str()).map(str::to_string),
    };
    ir_protocol::insert_loaded_object(&mut objects, main_obj)
        .map_err(|e| format!("invalid main loaded object descriptor: {e}"))?;

    let placement = Placement {
        static_base,
        runtime_base,
        mapping_spans,
    };
    placement.validate().map_err(|e| e.to_string())?;
    let (evidence_level, detail) = if let Some(diag) = mismatch_detail {
        reverify_spans.clear();
        (EvidenceLevel::Unverified, Some(diag))
    } else if verified_bytes == total_exec_bytes {
        let note = if keep_reverify {
            format!("verified all {verified_bytes}/{total_exec_bytes} executable bytes at attach")
        } else {
            reverify_spans.clear();
            format!("verified all {verified_bytes}/{total_exec_bytes} executable bytes at attach (exceeds reverification cap)")
        };
        (EvidenceLevel::VerifiedAtStop, Some(note))
    } else {
        reverify_spans.clear();
        (
            EvidenceLevel::Sampled,
            Some(format!("sampled {verified_bytes}/{total_exec_bytes} executable bytes at attach")),
        )
    };
    let detail = detail.map(|mut d| {
        if !libraries.is_empty() {
            d.push_str(&format!("; unverified_libraries={}", libraries.len()));
        }
        truncate_attestation_detail(d)
    });
    let attestation = AttestationReport {
        evidence_level,
        code_generation: CodeGeneration::INITIAL,
        verified_bytes,
        total_exec_bytes,
        detail,
    };
    Ok(RemotePlacement {
        placement,
        exec_spans_runtime,
        reverify_spans,
        objects,
        libraries,
        attestation,
    })
}

fn expected_sample(
    image_bytes: &[u8],
    file_offset: u64,
    len: usize,
    reloc_specs: &[RelocSpec],
    slide: u64,
) -> Result<Vec<u8>, String> {
    let win_end = file_offset.checked_add(len as u64)
        .ok_or_else(|| format!("bound image offset {file_offset:#x} ({len}B) overflows"))?;
    if win_end > image_bytes.len() as u64 {
        return Err(format!("bound image offset {file_offset:#x} ({len}B) past end of image"));
    }
    let mut expected = image_bytes[file_offset as usize..win_end as usize].to_vec();
    if slide != 0 {
        for spec in reloc_specs {
            let reloc_off = spec.file_offset;
            let reloc_end = spec.checked_end(image_bytes.len())?;
            if reloc_off >= win_end || reloc_end <= file_offset {
                continue;
            }
            let word = match spec.orig_word {
                Some((word, _)) => word,
                None => {
                    let raw = &image_bytes[reloc_off as usize..reloc_end as usize];
                    u64::from_le_bytes(raw.try_into().expect("checked DIR64 word"))
                }
            };
            let patched = word.wrapping_add(slide).to_le_bytes();
            let lo = reloc_off.max(file_offset);
            let hi = reloc_end.min(win_end);
            expected[(lo - file_offset) as usize..(hi - file_offset) as usize]
                .copy_from_slice(&patched[(lo - reloc_off) as usize..(hi - reloc_off) as usize]);
        }
    }
    Ok(expected)
}

fn verify_sample(
    client: &mut RspClient,
    image_bytes: &[u8],
    file_offset: u64,
    runtime_va: u64,
    len: usize,
    reloc_specs: &[RelocSpec],
    slide: u64,
) -> Result<Vec<u8>, SampleError> {
    let expected = expected_sample(image_bytes, file_offset, len, reloc_specs, slide)
        .map_err(SampleError::Fatal)?;
    let actual = match client.read_memory_classified(runtime_va, len) {
        Ok(bytes) => bytes,
        Err(ReadMemError::StubError(e)) => {
            return Err(SampleError::Mismatch(format!(
                "remote attestation read failed at {runtime_va:#x} ({len}B): {e}"
            )));
        }
        Err(ReadMemError::Transport(e)) => {
            return Err(SampleError::Fatal(format!(
                "remote attestation transport error at {runtime_va:#x} ({len}B): {e}"
            )));
        }
    };
    compare_sample(runtime_va, &actual, &expected)?;
    Ok(expected)
}

fn compare_sample(runtime_va: u64, actual: &[u8], expected: &[u8]) -> Result<(), SampleError> {
    // A malformed read, unlike a synchronized byte mismatch, cannot be waived.
    if actual.len() != expected.len() {
        return Err(SampleError::Fatal(format!(
            "remote attestation read length mismatch at {runtime_va:#x}: expected {} bytes, got {}",
            expected.len(), actual.len()
        )));
    }
    if let Some(first_diff) = actual.iter().zip(expected).position(|(a, b)| a != b) {
        return Err(SampleError::Mismatch(format!(
            "remote executable bytes do not match bound image at {runtime_va:#x} (first mismatch at +{first_diff:#x}: remote={:#04x}, local={:#04x})",
            actual[first_diff], expected[first_diff]
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sample_checks_window_and_full_and_partial_dir64_extents() {
        let image = [0; 8];
        assert!(expected_sample(&image, u64::MAX, 1, &[], 0).is_err_and(|e| e.contains("overflows")));
        for spec in [
            RelocSpec { file_offset: u64::MAX - 7, orig_word: None },
            RelocSpec { file_offset: u64::MAX - 2, orig_word: Some((0, 3)) },
        ] {
            assert!(expected_sample(&image, 0, 4, &[spec], 1)
                .is_err_and(|e| e.contains("DIR64") && e.contains("overflows")));
        }
        let partial = RelocSpec { file_offset: 5, orig_word: Some((0xffff, 3)) };
        assert_eq!(expected_sample(&image, 6, 2, &[partial], 1).expect("carry across sample boundary"), [0, 1]);
    }

    #[test]
    fn sample_distinguishes_wrong_read_length_from_a_byte_mismatch() {
        let expected = [0x11, 0x22];
        for actual in [&[][..], &[0x11], &[0x11, 0x22, 0x33]] {
            let Err(SampleError::Fatal(detail)) = compare_sample(0x4000, actual, &expected) else {
                panic!("malformed read must not be waivable");
            };
            assert!(detail.contains(&format!("0x4000: expected 2 bytes, got {}", actual.len())), "{detail}");
        }
        let Err(SampleError::Mismatch(detail)) = compare_sample(0x4000, &[0x11, 0x33], &expected) else {
            panic!("expected a byte mismatch");
        };
        assert!(detail.contains("+0x1: remote=0x33, local=0x22"), "{detail}");
    }
}
