//! Mandatory remote executable-byte attestation before IRPB `Hello`.
use std::{fs::File, io::Read};

use ir_protocol::{
    AddrSpan, AttestationReport, CodeGeneration, EvidenceLevel, ImageDigest, LoadedObject,
    ObjectId, Placement, image_sha1, truncate_attestation_detail,
};

use crate::{
    rsp::{Offsets, ReadMemError, RspClient},
    xml::{XmlLibrary, parse_libraries_xml},
};

pub const MAX_ATTEST_SAMPLE_BYTES: usize = 4096;
pub const MAX_ATTEST_SPANS: usize = 64;
pub const MAX_RELOC_OFFSETS: usize = 65_536;
pub const MAX_REVERIFY_BYTES: u64 = 512 * 1024;
const MAX_IMAGE_BYTES: u64 = 512 << 20;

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
        let backed = match spec.orig_word {
            Some((_, n)) if (1..=8).contains(&n) => u64::from(n),
            Some((_, n)) => return Err(format!("DIR64 relocation backed_len {n} out of range 1..=8 at {off:#x}")),
            None => 8,
        };
        let end = off
            .checked_add(backed)
            .ok_or_else(|| format!("DIR64 relocation offset {off:#x} overflows"))?;
        if end > image_len as u64 {
            return Err(format!("DIR64 relocation offset {off:#x} past end of image"));
        }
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
    // Prefer explicit base, then qOffsets, then libraries.xml basename match.
    let runtime_base = explicit_runtime_base
        .or(qoffset_base)
        .or(lib_base)
        .unwrap_or(static_base);
    let slide = runtime_base.wrapping_sub(static_base);

    let mut exec_spans_runtime = Vec::with_capacity(exec_spans.len());
    let mut reverify_spans = Vec::new();
    let keep_reverify = total_exec_bytes <= MAX_REVERIFY_BYTES;
    let mut verified_bytes = 0u64;
    let mut mismatch_detail: Option<String> = None;
    for span in exec_spans {
        let runtime_va = span.static_va.wrapping_add(slide);
        let mapped = AddrSpan::new(runtime_va, span.len).map_err(|e| e.to_string())?;
        exec_spans_runtime.push(mapped);

        // Verify head and tail (covering spans of 1..=8192 bytes completely).
        let head_len = (span.len as usize).min(MAX_ATTEST_SAMPLE_BYTES);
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
        (EvidenceLevel::Unverified, Some(truncate_attestation_detail(diag)))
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

fn verify_sample(
    client: &mut RspClient,
    image_bytes: &[u8],
    file_offset: u64,
    runtime_va: u64,
    len: usize,
    reloc_specs: &[RelocSpec],
    slide: u64,
) -> Result<Vec<u8>, SampleError> {
    let start = usize::try_from(file_offset)
        .map_err(|_| SampleError::Fatal(format!("bound image offset {file_offset:#x} out of range")))?;
    let end = start
        .checked_add(len)
        .ok_or_else(|| SampleError::Fatal(format!("bound image offset {file_offset:#x} ({len}B) overflows")))?;
    let expected_slice = image_bytes
        .get(start..end)
        .ok_or_else(|| SampleError::Fatal(format!("bound image offset {file_offset:#x} ({len}B) past end of image")))?;
    let mut expected = expected_slice.to_vec();
    if slide != 0 && !reloc_specs.is_empty() {
        let win_end = file_offset + len as u64;
        for spec in reloc_specs {
            let reloc_off = spec.file_offset;
            let (word, backed_len) = match spec.orig_word {
                Some((w, n)) => (w, u64::from(n)),
                None => {
                    let raw = image_bytes
                        .get(reloc_off as usize..(reloc_off + 8) as usize)
                        .ok_or_else(|| SampleError::Fatal(format!("DIR64 relocation offset {reloc_off:#x} past end of image")))?;
                    (u64::from_le_bytes(raw.try_into().expect("8 bytes")), 8)
                }
            };
            let reloc_end = reloc_off + backed_len;
            if reloc_off >= win_end || reloc_end <= file_offset {
                continue;
            }
            let patched = word.wrapping_add(slide).to_le_bytes();
            let lo = reloc_off.max(file_offset);
            let hi = reloc_end.min(win_end);
            expected[(lo - file_offset) as usize..(hi - file_offset) as usize]
                .copy_from_slice(&patched[(lo - reloc_off) as usize..(hi - reloc_off) as usize]);
        }
    }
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
    if actual != expected {
        let first_diff = actual
            .iter()
            .zip(&expected)
            .position(|(a, b)| a != b)
            .unwrap_or(0);
        return Err(SampleError::Mismatch(format!(
            "remote executable bytes do not match bound image at {runtime_va:#x} (first mismatch at +{first_diff:#x}: remote={:#04x}, local={:#04x})",
            actual[first_diff], expected[first_diff]
        )));
    }
    Ok(expected)
}
