//! Mandatory remote executable-byte attestation before IRPB `Hello`.
use std::{fs::File, io::Read};

use ir_protocol::{AddrSpan, ImageDigest, LoadedObject, ObjectId, Placement, image_sha1};

use crate::{
    rsp::{Offsets, RspClient},
    xml::{XmlLibrary, parse_libraries_xml},
};

pub const MAX_ATTEST_SAMPLE_BYTES: usize = 4096;
pub const MAX_ATTEST_SPANS: usize = 64;
const MAX_IMAGE_BYTES: u64 = 512 << 20;

/// Describes an immutable executable segment inside the local image file.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AttestSpan {
    pub file_offset: u64,
    pub static_va: u64,
    pub len: u64,
}

#[derive(Clone, Debug)]
pub struct RemotePlacement {
    pub placement: Placement,
    /// Verified executable spans in runtime VA coordinates (for probe admission).
    pub exec_spans_runtime: Vec<AddrSpan>,
    /// Loaded objects with verified content digests (main executable only unless a
    /// remote library's digest is independently verified).
    pub objects: Vec<LoadedObject>,
    /// Unverified remote library entries reported by `libraries.xml` (kept out of
    /// `LoadedObject` identity normalization so distinct libraries never collide).
    pub libraries: Vec<XmlLibrary>,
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
    if exec_spans.is_empty() {
        return Err("remote attestation requires at least one executable span (--exec-span)".into());
    }
    if exec_spans.len() > MAX_ATTEST_SPANS {
        return Err(format!("too many attestation spans (max {MAX_ATTEST_SPANS})"));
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
    for span in exec_spans {
        if span.len == 0 {
            return Err("attestation span length must be nonzero".into());
        }
        let runtime_va = span.static_va.wrapping_add(slide);
        let mapped = AddrSpan::new(runtime_va, span.len).map_err(|e| e.to_string())?;
        exec_spans_runtime.push(mapped);

        // Verify head and tail (covering spans of 4097..=8192 bytes completely).
        let head_len = (span.len as usize).min(MAX_ATTEST_SAMPLE_BYTES);
        verify_sample(client, image_bytes, span.file_offset, runtime_va, head_len)?;
        if span.len as usize > MAX_ATTEST_SAMPLE_BYTES {
            let tail_len = (span.len as usize - MAX_ATTEST_SAMPLE_BYTES).min(MAX_ATTEST_SAMPLE_BYTES);
            let tail_off = span.len - tail_len as u64;
            verify_sample(
                client,
                image_bytes,
                span.file_offset.checked_add(tail_off).ok_or("span file offset overflow")?,
                runtime_va.checked_add(tail_off).ok_or("span runtime VA overflow")?,
                tail_len,
            )?;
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
    Ok(RemotePlacement {
        placement,
        exec_spans_runtime,
        objects,
        libraries,
    })
}

fn verify_sample(
    client: &mut RspClient,
    image_bytes: &[u8],
    file_offset: u64,
    runtime_va: u64,
    len: usize,
) -> Result<(), String> {
    let start = usize::try_from(file_offset)
        .map_err(|_| format!("bound image offset {file_offset:#x} out of range"))?;
    let end = start
        .checked_add(len)
        .ok_or_else(|| format!("bound image offset {file_offset:#x} ({len}B) overflows"))?;
    let expected = image_bytes
        .get(start..end)
        .ok_or_else(|| format!("bound image offset {file_offset:#x} ({len}B) past end of image"))?;
    let actual = client
        .read_memory(runtime_va, len)
        .map_err(|e| format!("remote attestation read failed at {runtime_va:#x} ({len}B): {e}"))?;
    if actual != expected {
        let first_diff = actual
            .iter()
            .zip(expected)
            .position(|(a, b)| a != b)
            .unwrap_or(0);
        return Err(format!(
            "remote executable bytes do not match bound image at {runtime_va:#x} (first mismatch at +{first_diff:#x}: remote={:#04x}, local={:#04x})",
            actual[first_diff], expected[first_diff]
        ));
    }
    Ok(())
}
