//! QIDX v7: little-endian prefix, contiguous JSON bodies, and a checked
//! directory at EOF. The directory is JSON metadata followed by fixed-size
//! (end offset, SHA-256) entries, one per function in PC order.
//!
//! The cache is an integrity-checked derivative, not an authenticated input.
//! Bump the format byte if the wire layout or cached stats output changes.
use std::{
    collections::BTreeMap,
    fs::File,
    io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write},
    path::Path,
};

use ir_analysis::project::Annotations;
use serde::{Deserialize, Serialize};

use super::sha256::{DigestReader, digest, digest_parts};
use crate::{CURRENT_SCHEMA_VERSION, FunctionSummary, Header, Index, MAX_INDEX_BYTES, MAX_RECORD_BYTES, ObjectName, driver::HardwareNames, query::workspace::Selectors};

const MAGIC: [u8; 8] = *b"IRQIDX\x07\0";
pub(super) const PREFIX_LEN: u64 = 8 + 4 + 8 + 32 + 32;
const ROW_ENTRY_LEN: usize = 8 + 32;
const MAX_DIRECTORY_BYTES: usize = 256 << 20;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Directory {
    header: Header,
    annotations: Annotations,
    objects: Vec<ObjectName>,
    selectors: Selectors,
    stats: String,
}

struct Row {
    end: u64,
    digest: [u8; 32],
}

pub(super) struct Snapshot {
    pub(super) index: Index,
    pub(super) stats: String,
    pub(super) selectors: Selectors,
    rows: Vec<Row>,
    cache: File,
    archive: File,
    archive_digest: [u8; 32],
    decoded: BTreeMap<usize, FunctionSummary>,
    buffer: Vec<u8>,
    full: Option<Index>,
}

impl Snapshot {
    pub(super) fn open(source: &Path, cache: &Path) -> Result<Self, String> {
        let archive = regular_archive(source)?;
        let cache_file = File::open(cache).map_err(|e| format!("{}: {e}", cache.display()))?;
        Self::read(archive, cache_file).map_err(|e| format!("{}: {e}", cache.display()))
    }

    fn read(mut archive: File, mut cache: File) -> io::Result<Self> {
        let magic = read_array::<8>(&mut cache)?;
        if magic != MAGIC {
            if magic[..6] == MAGIC[..6] && magic[7] == 0 {
                return Err(invalid(format!("not a supported query cache: format {} (expected {})", magic[6], MAGIC[6])));
            }
            return Err(invalid("not a supported query cache"));
        }
        let version = u32::from_le_bytes(read_array(&mut cache)?);
        crate::check_schema_version(version).map_err(invalid)?;
        let offset = u64::from_le_bytes(read_array(&mut cache)?);
        let archive_digest = read_array(&mut cache)?;
        let dir_digest = read_array(&mut cache)?;
        let length = cache.metadata()?.len().checked_sub(offset).and_then(|n| usize::try_from(n).ok())
            .filter(|n| (8..=MAX_DIRECTORY_BYTES).contains(n))
            .filter(|_| (PREFIX_LEN..=PREFIX_LEN + MAX_INDEX_BYTES as u64).contains(&offset))
            .ok_or_else(|| invalid("invalid query directory offset or size"))?;
        let mut reader = DigestReader::new(&mut archive);
        let source_metadata = {
            let mut input = BufReader::new(&mut reader);
            let header = Index::read_header(&mut input);
            // Fingerprint the entire raw archive, but decode only its header.
            io::copy(&mut input, &mut io::sink())?;
            header
        };
        if reader.finish() != archive_digest { return Err(invalid("query cache source SHA-256 mismatch")); }
        let (source_version, source_header) = source_metadata.map_err(invalid)?;
        cache.seek(SeekFrom::Start(offset))?;
        let mut bytes = vec![0; length];
        cache.read_exact(&mut bytes)?;
        if digest_parts([archive_digest.as_slice(), &bytes]) != dir_digest {
            return Err(invalid("query directory SHA-256 mismatch"));
        }
        let (size, bytes) = bytes.split_first_chunk().ok_or_else(|| invalid("missing query directory size"))?;
        let json_size = usize::try_from(u64::from_le_bytes(*size)).map_err(invalid)?;
        let (json, rows) = bytes.split_at_checked(json_size).ok_or_else(|| invalid("invalid query metadata size"))?;
        let Directory { header: cache_header, annotations, objects, selectors, stats } = serde_json::from_slice(json)?;
        source_header.semantic_contract.validate().map_err(invalid)?;
        if version != source_version || cache_header.semantic_contract != source_header.semantic_contract {
            return Err(invalid("query cache directory header disagrees with source archive"));
        }
        selectors.validate().map_err(invalid)?;
        let (rows, extra) = rows.as_chunks::<ROW_ENTRY_LEN>();
        if !extra.is_empty() || rows.len() != selectors.body_count() { return Err(invalid("query directory row count mismatch")); }
        let mut previous = PREFIX_LEN;
        let rows: Vec<_> = rows.iter().map(|bytes| {
            let (end, digest) = bytes.split_first_chunk().expect("fixed query row directory entry");
            let end = u64::from_le_bytes(*end);
            if end <= previous || end - previous > MAX_RECORD_BYTES as u64 || end > offset {
                return Err(invalid("invalid query body extent"));
            }
            previous = end;
            Ok(Row { end, digest: digest.try_into().expect("fixed record digest size") })
        }).collect::<io::Result<_>>()?;
        if previous != offset { return Err(invalid("query body extents do not reach the directory")); }
        let index = Index { header: source_header, annotations, objects, version, ..Default::default() };
        Ok(Self { index, stats, selectors, rows, cache, archive, archive_digest, decoded: BTreeMap::new(), buffer: Vec::new(), full: None })
    }

    pub(super) fn write(source: &Path, output: &Path) -> Result<(), String> {
        if output.symlink_metadata().is_ok() { return Err(format!("{}: output already exists", output.display())); }
        let mut file = regular_archive(source)?;
        let (index, fingerprint) = read_archive(&mut file).map_err(|e| format!("{}: {e}", source.display()))?;
        let parent = output.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
        let write = || -> io::Result<()> {
            let mut tmp = tempfile::NamedTempFile::new_in(parent)?;
            {
                let mut out = BufWriter::new(tmp.as_file_mut());
                write_snapshot(index, fingerprint, &mut out)?;
                out.flush()?;
            }
            tmp.persist_noclobber(output).map_err(|e| e.error)?;
            Ok(())
        };
        write().map_err(|e| format!("{}: {e}", output.display()))
    }

    pub(super) fn full_index(&mut self) -> Result<&Index, String> {
        if self.full.is_none() {
            let (index, digest) = read_archive(&mut self.archive)?;
            if digest != self.archive_digest { return Err("query cache source SHA-256 mismatch during full load".into()); }
            self.full = Some(index);
        }
        Ok(self.full.as_ref().expect("loaded full index"))
    }

    pub(super) fn query_function(
        &mut self, value: &str, hardware: Option<HardwareNames<'_>>, json: bool, out: &mut impl Write,
    ) -> Result<(), String> {
        let entry = self.selectors.select(&self.index, value)?;
        let body = if let Some(slot) = self.selectors.body_slot(entry) {
            use std::collections::btree_map::Entry;
            let record = match self.decoded.entry(slot) {
                Entry::Occupied(row) => row.into_mut(),
                Entry::Vacant(row) => {
                    let start = slot.checked_sub(1).map_or(PREFIX_LEN, |prev| self.rows[prev].end);
                    let Row { end, digest: expected } = self.rows[slot];
                    let mut read = || -> io::Result<FunctionSummary> {
                        self.cache.seek(SeekFrom::Start(start))?;
                        self.buffer.resize((end - start) as usize, 0);
                        self.cache.read_exact(&mut self.buffer)?;
                        if digest(&self.buffer) != expected { return Err(invalid("query body SHA-256 mismatch")); }
                        let body: FunctionSummary = serde_json::from_slice(&self.buffer)?;
                        if (body.name.as_str(), body.entry) != self.selectors.body(slot) {
                            return Err(invalid("query body identity does not match directory"));
                        }
                        body.validate_row(&self.index.header).map_err(invalid)?;
                        Ok(body)
                    };
                    row.insert(read().map_err(|e| format!("{entry}: {e}"))?)
                }
            };
            Some(&*record)
        } else { None };
        self.selectors.render_function(&self.index, entry, body, hardware, json, out)
    }
}

fn write_snapshot(index: Index, fingerprint: [u8; 32], out: &mut (impl Write + Seek)) -> io::Result<()> {
    let (selectors, ordinals) = Selectors::build(&index);
    let mut stats = Vec::new();
    index.query("--stats", None, &mut stats).map_err(invalid)?;
    out.write_all(&[0; PREFIX_LEN as usize])?;
    let mut buffer = Vec::new();
    let mut offset = PREFIX_LEN;
    let mut rows = Vec::with_capacity(ordinals.len() * ROW_ENTRY_LEN);
    for ordinal in ordinals {
        buffer.clear();
        serde_json::to_writer(&mut buffer, &index.functions[ordinal])?;
        offset += buffer.len() as u64;
        if buffer.len() > MAX_RECORD_BYTES || offset > PREFIX_LEN + MAX_INDEX_BYTES as u64 {
            return Err(invalid("query cache body bytes exceed archive limits"));
        }
        out.write_all(&buffer)?;
        rows.extend_from_slice(&offset.to_le_bytes());
        rows.extend_from_slice(&digest(&buffer));
    }
    let directory = Directory {
        header: index.header, annotations: index.annotations, objects: index.objects, selectors,
        stats: String::from_utf8(stats).map_err(invalid)?,
    };
    buffer.clear();
    buffer.extend_from_slice(&[0; 8]);
    serde_json::to_writer(&mut buffer, &directory)?;
    let json_size = (buffer.len() - 8) as u64;
    buffer[..8].copy_from_slice(&json_size.to_le_bytes());
    buffer.extend_from_slice(&rows);
    if buffer.len() > MAX_DIRECTORY_BYTES { return Err(invalid("query directory exceeds byte limit")); }
    out.write_all(&buffer)?;
    out.seek(SeekFrom::Start(0))?;
    out.write_all(&MAGIC)?;
    out.write_all(&CURRENT_SCHEMA_VERSION.to_le_bytes())?;
    out.write_all(&offset.to_le_bytes())?;
    out.write_all(&fingerprint)?;
    out.write_all(&digest_parts([fingerprint.as_slice(), &buffer]))
}

fn regular_archive(path: &Path) -> Result<File, String> {
    let open = || -> io::Result<File> {
        let not_regular = || invalid("query cache source must be a regular file");
        if !path.metadata()?.is_file() { return Err(not_regular()); }
        let file = File::open(path)?;
        if !file.metadata()?.is_file() { return Err(not_regular()); }
        Ok(file)
    };
    open().map_err(|e| format!("{}: {e}", path.display()))
}

fn read_archive(file: &mut File) -> Result<(Index, [u8; 32]), String> {
    file.rewind().map_err(|e| e.to_string())?;
    let mut reader = DigestReader::new(file);
    let index = Index::read(BufReader::new(&mut reader))?;
    Ok((index, reader.finish()))
}

fn invalid(error: impl std::fmt::Display) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error.to_string())
}

fn read_array<const N: usize>(file: &mut File) -> io::Result<[u8; N]> {
    let mut array = [0; N];
    file.read_exact(&mut array)?;
    Ok(array)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::WorkspaceSession;

    #[test]
    fn query_cache_v1_is_rejected_even_for_a_v17_archive() -> Result<(), Box<dyn std::error::Error>> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let index = Index {
            header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()), contracts: vec![] },
            ..Default::default()
        };
        index.write(File::create(&source)?)?;
        WorkspaceSession::write_query_cache(&source, &cache)?;
        WorkspaceSession::open_with_cache(&source, &cache)?;

        // Only the format byte changes; the archive schema and digests still match.
        File::options().write(true).open(&cache)?.write_all(b"IRQIDX\x01\0")?;
        let error = WorkspaceSession::open_with_cache(&source, &cache).err().expect("old cache format");
        assert!(error.contains("not a supported query cache"), "{error}");
        Ok(())
    }

    #[test]
    fn cache_with_matching_digests_cannot_override_the_source_header() -> Result<(), Box<dyn std::error::Error>> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let mut index = Index {
            header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()), contracts: vec![] },
            ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        index.header.semantic_contract.assumptions.assume_aligned_loads = true;
        write_snapshot(index, digest(&archive), &mut File::create(&cache)?)?;
        let error = WorkspaceSession::open_with_cache(&source, &cache).err().expect("mismatched header rejected");
        assert!(error.contains("directory header disagrees with source archive"), "{error}");
        Ok(())
    }

    #[test]
    fn targeted_linked_rows_check_slot_geometry_and_target_window() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{Pc, whole::LinkedLibrary};
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let mut contract = crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
        contract.linked_exports.push(LinkedLibrary {
            name: "dependency".into(), sha1: "b".repeat(40), exports_sha256: "c".repeat(64), bound: 1, declared: false,
            placement: ir_analysis::effects::Placement { start: 0, end: 0x1000, window: 0x2000 },
        });
        let entry = Pc(0, 0x1000);
        let index = Index {
            header: Header { semantic_contract: contract, contracts: vec![] },
            functions: vec![FunctionSummary { entry, name: "entry".into(), blocks: 1, ..Default::default() }],
            ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        let linked = Pc(0, 0x2100);
        for exports in [false, true] {
            for (offset, targets, valid) in [
                (8, vec![linked], true), (-8, vec![linked], false), (4, vec![linked], false),
                (1024, vec![linked], false), (8, vec![], false), (8, vec![Pc(0, 0x3000)], false),
                (8, vec![Pc(0, 0x2008)], false), (8, vec![Pc(0, 0x200f)], false), (8, vec![Pc(0, 0x2010)], true),
            ] {
                let mut forged = index.clone();
                let mut evidence = crate::IndirectEvidence {
                    slot: Some(crate::DispatchSlot { offset, vptr: Some(0) }),
                    conditions: crate::CodePtrConditions { linked_library: true, ..Default::default() },
                    ..Default::default()
                };
                if exports {
                    let stamp = ir_analysis::codeptr::flow::Stamp { returned: true, register: 0, offset: 0, table: 0x2000,
                        writer: linked, store: linked, stack_frame: false, open_call_preservation: false };
                    evidence.linked_exports.push(crate::LinkedStamp { binding: entry, entry: linked, stamp });
                } else { evidence.linked_table = Some(0x2000); }
                forged.functions[0].indirect_sites = Some(vec![crate::IndirectRecord {
                    block: Some(0), source: Some(entry), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
                    completeness: crate::Completeness::Corroborated, location: None, targets, reason: None, evidence,
                }]);
                write_snapshot(forged, digest(&archive), &mut File::create(&cache)?)?;
                let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
                let mut out = Vec::new();
                let result = session.query("--function", Some("entry"), &mut out);
                if valid { result?; } else {
                    let error = result.expect_err("malformed linked site");
                    assert!(error.contains("invalid linked") && out.is_empty(), "{error}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn matching_digests_do_not_make_an_invalid_row_valid() -> Result<(), Box<dyn std::error::Error>> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let index = Index {
            header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()), contracts: vec![] },
            functions: vec![FunctionSummary { entry: ir_analysis::Pc(0, 0x1000), name: "entry".into(), ..Default::default() }],
            ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        let fingerprint = digest(&archive);
        // The body and directory digests match. A targeted query must
        // still reject impossible linked evidence without opening all rows.
        for completeness in [crate::Completeness::Exhaustive, crate::Completeness::Corroborated] {
            let mut forged = index.clone();
            let row = &mut forged.functions[0];
            let entry = row.entry;
            let stamp = ir_analysis::codeptr::flow::Stamp { returned: true, register: 0, offset: 0, table: 0x2000,
                writer: entry, store: entry, stack_frame: false, open_call_preservation: false };
            row.blocks = 1;
            row.indirect_sites = Some(vec![crate::IndirectRecord {
                block: Some(0), source: Some(entry), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
                completeness, location: None, targets: vec![entry], reason: None,
                evidence: crate::IndirectEvidence {
                    linked_exports: vec![crate::LinkedStamp { binding: entry, entry, stamp }],
                    conditions: crate::CodePtrConditions { linked_library: true, ..Default::default() },
                    slot: Some(crate::DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default()
                },
            }]);
            write_snapshot(forged, fingerprint, &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            let mut out = Vec::new();
            let error = session.query("--function", Some("entry"), &mut out).expect_err("invalid cached witness");
            assert!(error.contains("invalid linked export witness") && out.is_empty(), "{error}");
        }
        for (invalid_geometry, expected) in [(false, "proved-receipt mark"), (true, "invalid address or access width")] {
            let mut index = index.clone();
            let row = &mut index.functions[0];
            if invalid_geometry {
                row.blocks = 1;
                row.ops = 1;
                row.delegated_accesses.push(crate::DelegatedAccess {
                    access: crate::Access { width: 8, address_bits: 64, arithmetic: "native".into(), ..Default::default() },
                    block: 0, callee: row.entry, leaf: row.entry, leaf_site: (0, 0), leaf_source: None,
                });
            } else {
                row.proved_receipt_here = true;
            }
            let mut cursor = io::Cursor::new(Vec::new());
            write_snapshot(index, fingerprint, &mut cursor)?;
            let mut bytes = cursor.into_inner();
            if invalid_geometry {
                // Change only the body, then repair both digests. The cache's
                // stats builder would reject this form before writing it.
                let directory = usize::try_from(u64::from_le_bytes(bytes[12..20].try_into()?))?;
                let body = &mut bytes[PREFIX_LEN as usize..directory];
                let valid = b"\"address_bits\":64";
                let start = body.windows(valid.len()).position(|field| field == valid).expect("fixture address width");
                body[start + valid.len() - 1] = b'5';
                let body_digest = digest(body);
                let row_digest = bytes.len() - body_digest.len(); // sole row's directory entry
                bytes[row_digest..].copy_from_slice(&body_digest);
                let dir_digest = digest_parts([fingerprint.as_slice(), &bytes[directory..]]);
                bytes[PREFIX_LEN as usize - dir_digest.len()..PREFIX_LEN as usize].copy_from_slice(&dir_digest);
            }
            std::fs::write(&cache, bytes)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            for _ in 0..2 {
                let mut out = Vec::new();
                let error = session.query("--function", Some("entry"), &mut out).expect_err("invalid cached row");
                assert!(error.contains(expected) && out.is_empty(), "{error}");
            }
        }
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn cached_session_rejects_non_regular_archives_before_hashing() {
        let source = Path::new("/dev/null");
        let placeholder = Path::new("/dev/null/unused");
        let error = WorkspaceSession::open_with_cache(source, placeholder).err().expect("device opened");
        assert!(error.contains("regular file"), "{error}");
        let error = WorkspaceSession::write_query_cache(source, placeholder).expect_err("device cached");
        assert!(error.contains("regular file"), "{error}");
    }
}
