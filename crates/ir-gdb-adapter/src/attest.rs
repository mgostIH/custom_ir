//! Mandatory remote executable-byte attestation before IRPB `Hello`.
use std::{fs::File, io::{Read, Seek, SeekFrom}};

use ir_protocol::{AddrSpan, ImageDigest, LoadedObject, ObjectId, Placement, image_sha1};

use crate::{rsp::RspClient, xml::parse_libraries_xml};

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
    pub objects: Vec<LoadedObject>,
}

/// Compute SHA-1 of the bound local image file with a strict 512 MiB cap.
pub fn file_sha1(path: &std::path::Path) -> Result<(ImageDigest, u64), String> {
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
    Ok((ImageDigest(image_sha1(&buf)), buf.len() as u64))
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
    if spans.is_empty() {
        return Err("remote attestation requires at least one executable span (--exec-span)".into());
    }
    if spans.len() > MAX_ATTEST_SPANS {
        return Err(format!("too many attestation spans (max {MAX_ATTEST_SPANS})"));
    }
    let mut objects = Vec::new();
    let mut lib_base = None;
    if client.features.has_libraries
        && let Ok(Some(raw_xml)) = client.qxfer_read("libraries", "")
        && let Ok(text) = std::str::from_utf8(&raw_xml)
        && let Ok(libs) = parse_libraries_xml(text)
    {
        let image_name = image_path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        for (i, lib) in libs.into_iter().enumerate() {
            if lib_base.is_none() && !image_name.is_empty() && lib.name.ends_with(image_name) {
                lib_base = Some(lib.segment_base);
            }
            if let Ok(span) = AddrSpan::new(lib.segment_base, 1) {
                objects.push(LoadedObject {
                    id: ObjectId((i + 1) as u32),
                    digest: ImageDigest([0u8; 20]),
                    runtime_base: lib.segment_base,
                    spans: vec![span],
                    name: Some(lib.name),
                });
            }
        }
    }
    let qoffset_base = if explicit_runtime_base.is_none() {
        client
            .qoffsets()?
            .and_then(|[text, _]| text)
            .and_then(|off| static_base.checked_add(off))
    } else {
        None
    };
    let runtime_base = explicit_runtime_base
        .or(lib_base)
        .or(qoffset_base)
        .unwrap_or(static_base);
    let slide = runtime_base.wrapping_sub(static_base);

    let mut file = File::open(image_path)
        .map_err(|e| format!("opening bound image {}: {e}", image_path.display()))?;
    let mut mapping_spans = Vec::with_capacity(spans.len());
    for span in spans {
        if span.len == 0 {
            return Err("attestation span length must be nonzero".into());
        }
        let runtime_va = span.static_va.wrapping_add(slide);
        let mapped = AddrSpan::new(runtime_va, span.len).map_err(|e| e.to_string())?;
        mapping_spans.push(mapped);

        // Verify start (and tail when larger than one sample) against live stub memory.
        let head_len = (span.len as usize).min(MAX_ATTEST_SAMPLE_BYTES);
        verify_sample(client, &mut file, span.file_offset, runtime_va, head_len)?;
        if span.len as usize > MAX_ATTEST_SAMPLE_BYTES * 2 {
            let tail_off = span.len - MAX_ATTEST_SAMPLE_BYTES as u64;
            verify_sample(
                client,
                &mut file,
                span.file_offset.checked_add(tail_off).ok_or("span file offset overflow")?,
                runtime_va.checked_add(tail_off).ok_or("span runtime VA overflow")?,
                MAX_ATTEST_SAMPLE_BYTES,
            )?;
        }
    }
    // Keep only objects whose spans don't collide with the main image or each other.
    let mut filtered_objects = Vec::new();
    let main_obj = LoadedObject {
        id: ObjectId(0),
        digest: expected_sha1,
        runtime_base,
        spans: mapping_spans.clone(),
        name: image_path.file_name().and_then(|n| n.to_str()).map(str::to_string),
    };
    let _ = ir_protocol::insert_loaded_object(&mut filtered_objects, main_obj);
    for mut obj in objects {
        obj.id = ObjectId(filtered_objects.len() as u32);
        let _ = ir_protocol::insert_loaded_object(&mut filtered_objects, obj);
    }

    let placement = Placement {
        static_base,
        runtime_base,
        mapping_spans,
    };
    placement.validate().map_err(|e| e.to_string())?;
    Ok(RemotePlacement {
        placement,
        objects: filtered_objects,
    })
}

fn verify_sample(
    client: &mut RspClient,
    file: &mut File,
    file_offset: u64,
    runtime_va: u64,
    len: usize,
) -> Result<(), String> {
    let mut expected = vec![0u8; len];
    file.seek(SeekFrom::Start(file_offset))
        .map_err(|e| format!("seeking bound image offset {file_offset:#x}: {e}"))?;
    file.read_exact(&mut expected)
        .map_err(|e| format!("reading bound image offset {file_offset:#x} ({len}B): {e}"))?;
    let actual = client
        .read_memory(runtime_va, len)
        .map_err(|e| format!("remote attestation read failed at {runtime_va:#x} ({len}B): {e}"))?;
    if actual != expected {
        let first_diff = actual
            .iter()
            .zip(&expected)
            .position(|(a, b)| a != b)
            .unwrap_or(0);
        return Err(format!(
            "remote executable bytes do not match bound image at {runtime_va:#x} (first mismatch at +{first_diff:#x}: remote={:#04x}, local={:#04x})",
            actual[first_diff], expected[first_diff]
        ));
    }
    Ok(())
}
