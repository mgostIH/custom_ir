//! QIDX v15: little-endian prefix, contiguous JSON bodies, and a checked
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

use arch_common::sha256::{DigestReader, digest, digest_parts};
use crate::query::{QueryOptions, dependencies::Graph};
use crate::{CURRENT_SCHEMA_VERSION, PublishedSummary, Header, Index, MAX_INDEX_BYTES, MAX_RECORD_BYTES, ObjectName, driver::HardwareNames, query::workspace::Selectors};

const MAGIC: [u8; 8] = [b'I', b'R', b'Q', b'I', b'D', b'X', crate::QIDX_VERSION as u8, 0];
pub(super) const PREFIX_LEN: u64 = 84;
const ROW_ENTRY_LEN: usize = 40;
const MAX_DIRECTORY_BYTES: usize = 256 << 20;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Directory {
    header: Header,
    annotations: Annotations,
    objects: Vec<ObjectName>,
    selectors: Selectors,
    dependencies: Graph,
    stats: crate::query::StatsSummary,
    slots: Vec<(u64, u16, crate::Pc)>,
    linked_dispatch: Vec<crate::DispatchTable>,
}

struct Row {
    end: u64,
    digest: [u8; 32],
}

struct ValidatedParts {
    index: Index,
    stats: crate::query::StatsSummary,
    selectors: Selectors,
    dependencies: Graph,
    authority: crate::SourceAuthority,
    rows: Vec<Row>,
    slots: Vec<(u64, u16, crate::Pc)>,
    windows: crate::LinkedWindows,
    imports: std::collections::BTreeSet<crate::Pc>,
    archive_digest: [u8; 32],
    certified: bool,
}

pub(super) struct Snapshot {
    pub(super) index: Index,
    pub(super) stats: crate::query::StatsSummary,
    pub(super) selectors: Selectors,
    dependencies: Graph,
    authority: crate::SourceAuthority,
    rows: Vec<Row>,
    slots: Vec<(u64, u16, crate::Pc)>,
    windows: crate::LinkedWindows,
    imports: std::collections::BTreeSet<crate::Pc>,
    cache: File,
    archive: File,
    archive_digest: [u8; 32],
    certified: bool,
    decoded: BTreeMap<usize, PublishedSummary>,
    proved: std::collections::BTreeSet<usize>,
    buffer: Vec<u8>,
    full: Option<Index>,
}

#[allow(clippy::too_many_arguments)]
fn decode_row_with<C: Read + Seek>(
    index: &Index,
    selectors: &Selectors,
    dependencies: &Graph,
    authority: &crate::SourceAuthority,
    rows: &[Row],
    slots: &[(u64, u16, crate::Pc)],
    windows: &crate::LinkedWindows,
    cache: &mut C,
    decoded: &mut BTreeMap<usize, PublishedSummary>,
    buffer: &mut Vec<u8>,
    slot: usize,
) -> io::Result<()> {
    if let std::collections::btree_map::Entry::Vacant(row) = decoded.entry(slot) {
        let start = slot.checked_sub(1).map_or(PREFIX_LEN, |prev| rows[prev].end);
        let Row { end, digest: expected } = rows[slot];
        cache.seek(SeekFrom::Start(start))?;
        buffer.resize((end - start) as usize, 0);
        cache.read_exact(buffer)?;
        if digest(buffer) != expected { return Err(invalid("query body SHA-256 mismatch")); }
        let body: PublishedSummary = serde_json::from_slice(buffer)?;
        if (body.name.as_str(), body.entry) != selectors.body(slot) {
            return Err(invalid("query body identity does not match directory"));
        }
        let by_entry = &authority.by_entry;
        if by_entry.get(&body.entry) != Some(&body.authority()) {
            return Err(invalid("query body disagrees with source read authority"));
        }
        body.validate_row(&index.header).map_err(invalid)?;
        body.validate_static_closure(|pc| by_entry.get(&pc).is_some_and(|a| a.is_restricted())).map_err(invalid)?;
        dependencies.check(slot, &body).map_err(invalid)?;
        dependencies.numeric.check(&body, &index.header, |pc| selectors.body_slot(pc).is_some()).map_err(invalid)?;
        body.validate_linked_row(&index.linked_dispatch, windows).map_err(invalid)?;
        if body.slot_claims(&index.header).any(|claim| slots.binary_search(&claim).is_err()) {
            return Err(invalid("query body disagrees with immutable slot directory"));
        }
        row.insert(body);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn decode_closure_with<C: Read + Seek>(
    index: &Index,
    selectors: &Selectors,
    dependencies: &Graph,
    authority: &crate::SourceAuthority,
    rows: &[Row],
    slots: &[(u64, u16, crate::Pc)],
    windows: &crate::LinkedWindows,
    imports: &std::collections::BTreeSet<crate::Pc>,
    cache: &mut C,
    decoded: &mut BTreeMap<usize, PublishedSummary>,
    proved: &mut std::collections::BTreeSet<usize>,
    buffer: &mut Vec<u8>,
    slot: usize,
) -> io::Result<()> {
    if proved.contains(&slot) { return Ok(()); }
    let mut pending = vec![slot];
    let mut closure = std::collections::BTreeSet::new();
    let mut registry = false;
    while let Some(i) = pending.pop() {
        if proved.contains(&i) || !closure.insert(i) { continue; }
        decode_row_with(index, selectors, dependencies, authority, rows, slots, windows, cache, decoded, buffer, i)?;
        let row = &decoded[&i];
        if !registry && !row.joined().registry_checks.is_empty() {
            registry = true;
            pending.extend(0..rows.len());
        }
        let mut add = |pc| {
            if let Some(j) = selectors.body_slot(pc) && !closure.contains(&j) && !proved.contains(&j) {
                pending.push(j);
            }
        };
        row.proof_dependencies(&mut add);
        for loss in &row.joined().flow_losses { add(loss.owner); }
        for site in row.joined().indirect_sites.iter().flatten() {
            if let Some((writer, _)) = site.fresh_writer() { add(writer); }
            site.ownership_dependencies(&mut add);
        }
        for d in &row.local().delegated_accesses {
            add(d.callee);
            for hop in &d.tail { add(hop.0); }
        }
        if !row.globals_opaque() { row.global_callees().for_each(add); }
    }
    if registry { crate::ownership::validate_catalog(decoded.values()).map_err(invalid)?; }
    let lookup = |pc| decoded.get(&selectors.body_slot(pc)?);
    for i in &closure {
        let row = &decoded[i];
        row.validate_global_closure(&index.header.semantic_contract.memory_regions,
            row.global_callees().map(|pc| Some(&lookup(pc)?.joined().transitive_globals))).map_err(invalid)?;
        row.validate_witnesses(&index.header, imports, lookup).map_err(invalid)?;
        row.validate_delegations(lookup).map_err(invalid)?;
    }
    proved.append(&mut closure);
    Ok(())
}

// Export records live in the source archive, not the QIDX directory.
// Decode the same witnesses as full admission, including publication
// steps that are not consumed by a local indirect transfer.
#[allow(clippy::too_many_arguments)]
fn validate_exports_with<C: Read + Seek>(
    index: &Index,
    selectors: &Selectors,
    dependencies: &Graph,
    authority: &crate::SourceAuthority,
    rows: &[Row],
    slots: &[(u64, u16, crate::Pc)],
    windows: &crate::LinkedWindows,
    imports: &std::collections::BTreeSet<crate::Pc>,
    cache: &mut C,
    decoded: &mut BTreeMap<usize, PublishedSummary>,
    proved: &mut std::collections::BTreeSet<usize>,
    buffer: &mut Vec<u8>,
) -> Result<(), String> {
    let Some(table) = index.exports.as_ref() else { return Ok(()) };
    let mut required = std::collections::BTreeSet::new();
    let images = index.header.semantic_contract.linked_exports.iter()
        .map(|lib| lib.sha1.parse::<ir_analysis::model::SourceImage>()).collect::<Result<std::collections::BTreeSet<_>, _>>()?;
    for t in &table.tables { required.extend(t.targets.iter().copied()); }
    if index.header.semantic_contract.admission.split_views_sha256.is_some() {
        required.extend(table.symbols.iter().filter(|s| s.summary.is_some()).filter_map(|s| s.entry));
    }
    for summary in table.symbols.iter().filter_map(|s| s.summary.as_ref()) {
        summary.validate_witness_sources(|image| images.contains(&image))?;
        let Some(flow) = &summary.flow else { continue };
        required.insert(flow.entry);
        required.extend(flow.stamps.iter().map(|s| s.writer));
        if let Some(e) = flow.fresh.as_ref().and_then(|f| f.fresh_except_escaped_to.as_ref()) {
            required.extend(e.publications.iter().map(|p| p.writer));
            for step in &e.calls { required.insert(step.caller); required.insert(step.callee); }
        }
    }
    for entry in required {
        if let Some(i) = selectors.body_slot(entry) {
            decode_closure_with(
                index, selectors, dependencies, authority, rows, slots, windows, imports,
                cache, decoded, proved, buffer, i,
            )
            .map_err(|e| e.to_string())?;
        }
    }
    let entries = decoded.values().map(|r| (r.entry, r)).collect();
    index.exports.as_ref().expect("exports").validate(&entries, &index.linked_dispatch, &index.header)
}

impl Snapshot {
    pub(super) fn open(source: &Path, cache: &Path) -> Result<Self, String> {
        let archive = regular_archive(source)?;
        let cache_file = File::open(cache).map_err(|e| format!("{}: {e}", cache.display()))?;
        Self::read(archive, cache_file).map_err(|e| format!("{}: {e}", cache.display()))
    }

    pub(super) fn validate_bytes(archive: &[u8], cache: &[u8]) -> Result<(), String> {
        let mut a = io::Cursor::new(archive);
        let mut c = io::Cursor::new(cache);
        let parts = Self::read_parts(&mut a, &mut c, cache.len() as u64)
            .map_err(|e| e.to_string())?;
        let mut decoded = BTreeMap::new();
        let mut proved = std::collections::BTreeSet::new();
        let mut buffer = Vec::new();
        validate_exports_with(
            &parts.index,
            &parts.selectors,
            &parts.dependencies,
            &parts.authority,
            &parts.rows,
            &parts.slots,
            &parts.windows,
            &parts.imports,
            &mut c,
            &mut decoded,
            &mut proved,
            &mut buffer,
        )
    }

    fn read(mut archive: File, mut cache: File) -> io::Result<Self> {
        let cache_len = cache.metadata()?.len();
        let parts = Self::read_parts(&mut archive, &mut cache, cache_len)?;
        let mut decoded = BTreeMap::new();
        let mut proved = std::collections::BTreeSet::new();
        let mut buffer = Vec::new();
        validate_exports_with(
            &parts.index,
            &parts.selectors,
            &parts.dependencies,
            &parts.authority,
            &parts.rows,
            &parts.slots,
            &parts.windows,
            &parts.imports,
            &mut cache,
            &mut decoded,
            &mut proved,
            &mut buffer,
        )
        .map_err(invalid)?;
        Ok(Self {
            index: parts.index,
            stats: parts.stats,
            selectors: parts.selectors,
            dependencies: parts.dependencies,
            authority: parts.authority,
            rows: parts.rows,
            slots: parts.slots,
            windows: parts.windows,
            imports: parts.imports,
            cache,
            archive,
            archive_digest: parts.archive_digest,
            certified: parts.certified,
            decoded,
            proved,
            buffer,
            full: None,
        })
    }

    fn read_parts<A: Read, C: Read + Seek>(
        archive: &mut A,
        cache: &mut C,
        cache_len: u64,
    ) -> io::Result<ValidatedParts> {
        let magic = read_array::<8>(cache)?;
        if magic != MAGIC {
            if magic[..6] == MAGIC[..6] && magic[7] == 0 {
                return Err(invalid(format!("not a supported query cache: format {} (expected {})", magic[6], MAGIC[6])));
            }
            return Err(invalid("not a supported query cache: magic mismatch"));
        }
        let version = u32::from_le_bytes(read_array(cache)?);
        crate::check_schema_version(version).map_err(invalid)?;
        let offset = u64::from_le_bytes(read_array(cache)?);
        let archive_digest = read_array(cache)?;
        let dir_digest = read_array(cache)?;
        let length = cache_len.checked_sub(offset).and_then(|n| usize::try_from(n).ok())
            .filter(|n| (8..=MAX_DIRECTORY_BYTES).contains(n))
            .filter(|_| (PREFIX_LEN..=PREFIX_LEN + MAX_INDEX_BYTES as u64).contains(&offset))
            .ok_or_else(|| invalid("invalid query directory offset or size"))?;
        let mut reader = DigestReader::new(archive);
        let source_metadata = {
            let mut input = BufReader::new(&mut reader);
            let header = Index::read_metadata(&mut input);
            // Fingerprint the entire raw archive, decoding only binding metadata.
            io::copy(&mut input, &mut io::sink())?;
            header
        };
        if reader.finish() != archive_digest { return Err(invalid("query cache source SHA-256 mismatch")); }
        let (index,query_digest,crate::SourceRows { authority, mut bodies }) = source_metadata.map_err(invalid)?;
        cache.seek(SeekFrom::Start(offset))?;
        let mut bytes = vec![0; length];
        cache.read_exact(&mut bytes)?;
        if digest_parts([archive_digest.as_slice(), &bytes]) != dir_digest {
            return Err(invalid("query directory SHA-256 mismatch"));
        }
        let (size, bytes) = bytes.split_first_chunk().ok_or_else(|| invalid("missing query directory size"))?;
        let json_size = usize::try_from(u64::from_le_bytes(*size)).map_err(invalid)?;
        let (json, rows) = bytes.split_at_checked(json_size).ok_or_else(|| invalid("invalid query metadata size"))?;
        let Directory { header: cache_header, annotations, objects, selectors, dependencies, stats, slots, linked_dispatch } = serde_json::from_slice(json)?;
        dependencies.validate(selectors.body_count()).map_err(invalid)?;
        dependencies.numeric.validate_admission(&index.header).map_err(invalid)?;
        let certified = annotations == index.annotations && objects == index.objects
            && dependencies.certificate(&selectors,&index,&stats,&slots) == query_digest;
        Index::validate_slots(&slots, Index::slot_word_bytes(&index.header)).map_err(invalid)?;
        if linked_dispatch.iter().any(|t| t.targets.iter().enumerate()
            .any(|(i, &pc)| slots.binary_search(&(t.base, i as u16, pc)).is_err())) {
            return Err(invalid("linked dispatch disagrees with immutable slot directory"));
        }
        index.validate_directory().map_err(invalid)?;
        if version != index.version || cache_header.semantic_contract != index.header.semantic_contract {
            return Err(invalid("query cache directory header disagrees with source archive"));
        }
        selectors.validate().map_err(invalid)?;
        if index.linked_dispatch != linked_dispatch { return Err(invalid("linked tables disagree with source archive")); }
        let windows = index.validate_linked_layout().map_err(invalid)?;
        if !windows.0.is_empty() {
            for i in 0..selectors.body_count() { windows.validate_entry(selectors.body(i).1).map_err(invalid)?; }
        }
        selectors.validate_sources(&index, &mut bodies).map_err(invalid)?;
        let by_entry = &authority.by_entry;
        // Check the reverse closure even for a directory-only query. No
        // transitive decode is needed for an opaque caller's global footprint.
        let mut witnessed = std::collections::BTreeSet::new();
        for (&entry, authority) in by_entry {
            if !authority.is_restricted() { continue; }
            let slot = selectors.body_slot(entry).ok_or_else(|| invalid("missing static-only executable row"))?;
            for i in dependencies.callers(slot) {
                let caller = selectors.body(dependencies.caller_slot(i)).1;
                if by_entry[&caller].is_restricted() { continue; }
                if !by_entry[&caller].is_opaque() { return Err(invalid("missing static-only executable dependency")); }
                witnessed.insert(caller);
            }
        }
        if witnessed.len() != by_entry.values().filter(|a| a.is_opaque()).count() { return Err(invalid("unwitnessed opaque call boundary")); }
        if by_entry.values().any(|a| a.is_restricted()) {
            crate::validate_static_components(selectors.body_count(),
                |slot| dependencies.callers(slot).map(|edge| dependencies.caller_slot(edge)),
                |slot| by_entry[&selectors.body(slot).1]).map_err(invalid)?;
        }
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
        index.validate_aliases(&windows, |pc| selectors.body_slot(pc).is_some()).map_err(invalid)?;
        if index.header.semantic_contract.linked_captured_helpers.iter().any(|h| selectors.body_slot(h.binding).is_some()) {
            return Err(invalid("linked captured helper binding collides with a local function"));
        }
        let imports = index.objects.iter().filter_map(ObjectName::import_entry).collect();
        Ok(ValidatedParts {
            index,
            stats,
            selectors,
            dependencies,
            authority,
            rows,
            slots,
            windows,
            imports,
            archive_digest,
            certified,
        })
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

    // Decoding and proving are separate states: a cycle can use a decoded
    // row for lookup, but cannot mark it valid before its whole closure passes.
    fn decode(&mut self, slot: usize) -> io::Result<()> {
        decode_closure_with(
            &self.index,
            &self.selectors,
            &self.dependencies,
            &self.authority,
            &self.rows,
            &self.slots,
            &self.windows,
            &self.imports,
            &mut self.cache,
            &mut self.decoded,
            &mut self.proved,
            &mut self.buffer,
            slot,
        )
    }

    pub(super) fn require_certificate(&self) -> Result<(),String> {
        if !self.certified { return Err("query directory disagrees with source archive".into()); }
        Ok(())
    }

    fn selection(&mut self, value: &str, data_evidence: bool) -> Result<(&Index, &Selectors, &Graph), String> {
        self.require_certificate()?;
        let index = if data_evidence || self.selectors.needs_call_evidence(&self.index, value) {
            self.full_index()?;
            self.full.as_ref().expect("loaded full index")
        } else { &self.index };
        Ok((index, &self.selectors, &self.dependencies))
    }

    pub(super) fn query_dependencies(&mut self, value: &str, options: QueryOptions<'_>, out: &mut impl Write) -> Result<(), String> {
        let target = value.strip_prefix("fn:").unwrap_or(value);
        let (target, _) = crate::query::split_register_suffix(target);
        // QIDX's function directory cannot disambiguate a short pointer
        // from a native data coordinate observed only in a function body.
        let needs_data = self.index.needs_data_evidence(value);
        let reg_slot = {
            let (index, selectors, _) = self.selection(target, needs_data)?;
            let (subj, reg_sel) = crate::query::parse_register_subject(index, value)?;
            if reg_sel.is_some() {
                let entry = selectors.select_exact_first(index, options.overlay, subj.strip_prefix("fn:").unwrap_or(subj))?;
                selectors.body_slot(entry)
            } else {
                None
            }
        };
        if let Some(slot) = reg_slot {
            self.decode(slot).map_err(|e| e.to_string())?;
        }
        let index = if needs_data || self.selectors.needs_call_evidence(&self.index, target) {
            self.full.as_ref().expect("loaded full index")
        } else {
            &self.index
        };
        let selectors = &self.selectors;
        let dependencies = &self.dependencies;
        let decoded = &self.decoded;
        let roots = dependencies.roots_with_inputs(index, selectors, value, options, |entry| {
            selectors.body_slot(entry)
                .and_then(|slot| decoded.get(&slot))
                .or_else(|| index.functions.iter().find(|f| f.entry == entry))
                .map(|f| f.local().inputs.as_slice())
        })?;
        for slot in roots.root_slots() { self.decode(slot).map_err(|e| e.to_string())?; }
        let plan = self.dependencies.expand(&self.index, roots, options, |i| &self.decoded[&i])?;
        for slot in plan.slots() { self.decode(slot).map_err(|e| e.to_string())?; }
        plan.render(|i| &self.decoded[&i],value,options,out)
    }

    fn validate_ranges(&mut self, slot: usize) -> Result<(),String> {
        let root = &self.decoded[&slot];
        if !self.dependencies.numeric.enabled || root.joined().caller_arguments.is_empty() && root.joined().caller_ranges.is_none() { return Ok(()); }
        let (_,abi) = crate::query::register_model(&self.index.header).ok_or("missing numeric ABI")?;
        let mut rows = std::collections::BTreeSet::from([slot]);
        let mut claims = std::collections::BTreeSet::from([(slot,None)]);
        let mut pending = vec![(slot,None)];
        while let Some((target,lane)) = pending.pop() {
            for edge in self.dependencies.callers(target) {
                let caller = self.dependencies.caller_slot(edge);
                if rows.insert(caller) { self.decode(caller).map_err(|e| e.to_string())?; }
                if caller == slot { continue; } // all lanes of the root are already requested
                crate::numeric::forwarding_inputs(&self.decoded[&caller],&self.decoded[&target],lane,abi,|r| {
                    let claim = (caller,Some(r));
                    if claims.insert(claim) { pending.push(claim); }
                });
            }
        }
        crate::numeric::validate_projections(rows.iter().map(|i| &self.decoded[i]),
            claims.iter().map(|(i,lane)| (&self.decoded[i],*lane)),abi,&self.dependencies.numeric.exposed)
    }

    pub(super) fn query_function(
        &mut self, value: &str, hardware: Option<HardwareNames<'_>>, format: crate::query::workspace::FunctionFormat, out: &mut impl Write,
    ) -> Result<(), String> {
        let (index, selectors, _) = self.selection(value, false)?;
        let entry = selectors.select(index, value)?;
        let slot = self.selectors.body_slot(entry);
        let linked_missing = if slot.is_none() && format != crate::query::workspace::FunctionFormat::Json
            && self.index.header.semantic_contract.library_for(entry.1).is_some()
            && !self.index.linked_dispatch.iter().any(|t| t.targets.contains(&entry))
        {
            let mut found = false;
            for i in 0..self.selectors.body_count() {
                self.decode(i).map_err(|e| format!("{entry}: {e}"))?;
                if self.decoded[&i].joined().calls.iter().any(|e| e.kind == crate::EdgeKind::IndirectLinked && e.target == entry) {
                    found = true;
                    break;
                }
            }
            found
        } else { false };
        let body = if let Some(slot) = slot {
            self.decode(slot).map_err(|e| format!("{entry}: {e}"))?;
            self.validate_ranges(slot)?;
            Ok(&self.decoded[&slot])
        } else { Err(linked_missing) };
        self.selectors.render_function(&self.index, entry, body, hardware, format, out)
    }
}

fn write_snapshot(index: Index, fingerprint: [u8; 32], out: &mut (impl Write + Seek)) -> io::Result<()> {
    let row_bytes = index.functions.len().checked_mul(ROW_ENTRY_LEN).filter(|n| *n <= MAX_DIRECTORY_BYTES - 8)
        .ok_or_else(|| invalid("query directory exceeds byte limit"))?;
    let (selectors, ordinals) = Selectors::build(&index);
    let stats = index.stats_summary().map_err(invalid)?;
    out.write_all(&[0; PREFIX_LEN as usize])?;
    let mut buffer = Vec::new();
    let mut offset = PREFIX_LEN;
    let mut rows = Vec::with_capacity(row_bytes);
    let dependencies = Graph::build(&index,&ordinals);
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
        slots: index.slot_inventory(),
        dependencies,
        linked_dispatch: index.linked_dispatch,
        header: index.header, annotations: index.annotations, objects: index.objects, selectors,
        stats,
    };
    buffer.clear();
    buffer.extend_from_slice(&[0; 8]);
    struct Bounded<'a>(&'a mut Vec<u8>,usize);
    impl Write for Bounded<'_> {
        fn write(&mut self, data:&[u8]) -> io::Result<usize> {
            if data.len() > self.1 - self.0.len() { return Err(invalid("query directory exceeds byte limit")); }
            self.0.extend_from_slice(data);
            Ok(data.len())
        }
        fn flush(&mut self) -> io::Result<()> { Ok(()) }
    }
    serde_json::to_writer(Bounded(&mut buffer, MAX_DIRECTORY_BYTES-row_bytes), &directory)?;
    let json_size = (buffer.len() - 8) as u64;
    buffer[..8].copy_from_slice(&json_size.to_le_bytes());
    buffer.extend_from_slice(&rows);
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

fn read_array<const N: usize>(file: &mut impl Read) -> io::Result<[u8; N]> {
    let mut array = [0; N];
    file.read_exact(&mut array)?;
    Ok(array)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::WorkspaceSession;

    mod semantic_matrix;

    #[test]
    fn both_readers_check_each_forwarding_owner_and_leaf() -> Result<(), Box<dyn std::error::Error>> {
        use crate::Pc;
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let mut index = crate::tests::delegation_fixture();
        let mut edge = index.functions[0].joined().calls[0].clone();
        edge.source = Pc(0, 0x210);
        edge.target = index.functions[2].entry;
        index.functions[1].edit_joined().calls.push(edge);
        index.functions[1].edit_call_facts().direct[0].2 = Some(Pc(0,0x210));
        index.functions[1].edit_identity().blocks = 2;
        let caller = &mut index.functions[0];
        caller.edit_local().delegated_accesses.truncate(1);
        caller.edit_local().delegated_accesses[0].tail[0].2 = Some(Pc(0, 0x210));
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        for case in 0..=7 {
            let mut altered = index.clone();
            let path = &mut altered.functions[0].edit_local().delegated_accesses[0];
            match case {
                0 => (),
                1 => path.tail[0].2 = Some(Pc(0, 0x110)), // valid only for the first caller
                2 => path.tail[0].1 = 1,
                3 => path.tail.insert(0, (path.callee, 0, None)),
                4 => path.access.source = Some(Pc(0, 0x210)),
                5 => path.leaf_site.1 = 4,
                7 => { path.tail[0].1 = 1; path.tail[0].2 = None; }
                _ => path.block = 2,
            }
            let text = std::str::from_utf8(&archive)?.replace(&serde_json::to_string(&index.functions[0])?,
                &serde_json::to_string(&altered.functions[0])?);
            let decoded = Index::read(text.as_bytes());
            assert_eq!(decoded.is_ok(), case == 0, "archive case {case}: {:?}", decoded.err());
            write_snapshot(altered, digest(&archive), &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            let result = session.query("--function", Some("Caller"), &mut Vec::new());
            assert_eq!(result.is_ok(), case == 0, "QIDX case {case}: {result:?}");
        }
        Ok(())
    }

    #[test]
    fn archive_and_targeted_reads_reject_corrupt_numeric_and_flow_rows() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{FieldDep,FieldRef,Mutation,RegisterFact,ReturnRange};
        let temp = tempfile::tempdir()?;
        let source = temp.path().join("archive");
        let cache = temp.path().join("cache");
        let fact = RegisterFact::new(0,ir_analysis::value::AbsVal::constant(ir_core::ast::Width::B32,7)).expect("scalar");
        let row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().name = "value".into();
            fixture.edit_identity().entry = ir_analysis::Pc(0,0x1000);
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 1;
            fixture.edit_transfers().returns = vec![fact];
            fixture.edit_transfers().return_range = Some(ReturnRange { registers:vec![fact],link_mode:None });
            fixture.edit_local().inputs = vec![0];
            fixture.edit_joined().unknown_callers = true;
            fixture.edit_joined().caller_ranges = Some(crate::CallerRanges { sites:1,callers_closed:false,registers:vec![fact] });
            fixture.edit_joined().caller_arguments = vec![crate::CallerArgument { register:0,sites:1,value:Some(fact),constants:vec![7],
                origins:Vec::new(),origins_truncated:false,constants_truncated:false,nonconstant_sites:0 }];
            fixture.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            fixture.edit_local().accesses = vec![crate::Access { site:Some((0,0)),width:32,address_bits:32,base:0x2000,write:true,..Default::default() }];
            fixture.edit_local().field_deps = vec![FieldDep { write:FieldRef::Global(0),read:None,effect:Mutation::ConstWrite,amount:7 }];
            fixture
        };
        let mut caller = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().name = "caller".into();
            fixture.edit_identity().entry = ir_analysis::Pc(0,0x1800);
            fixture.edit_identity().blocks = 1;
            fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            *fixture.edit_call_observations() = vec![(0,row.entry,0,Some(fact))];
            fixture
        };
        let caller_entry = caller.entry;
        caller.edit_call_facts().direct.push((0,row.entry,Some(caller_entry)));
        caller.edit_joined().calls.push(crate::CallEdge { target:row.entry,source:caller_entry,kind:crate::EdgeKind::Direct,
            reads:None,location:None,args:vec![crate::CallSiteArg {register:0,value:crate::CallArgValue::Const {v:7}}] });
        let index = Index { header: Header { semantic_contract:crate::SemanticContract::new(&"a".repeat(40),"gba",arch_common::abi::AAPCS.name,Default::default()),..Default::default() },
            functions:vec![row,caller],..Default::default() };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source,&archive)?;
        for mutation in 0..10 {
            let mut changed = index.clone();
            let f = &mut changed.functions[0];
            match mutation {
                0 => {}
                1 => f.edit_transfers().return_range.as_mut().expect("fact").registers[0].unsigned = (8,7),
                2 => f.edit_local().field_deps[0].effect = Mutation::AffineDec,
                3 => f.edit_local().field_deps.extend_from_within(..1),
                4 => f.edit_local().field_deps[0].amount = 1 << 32,
                5 => f.edit_joined().caller_ranges.as_mut().expect("caller").registers[0].known_zero = 1,
                6 => f.edit_joined().caller_ranges.as_mut().expect("caller").callers_closed = true,
                8 => { f.edit_joined().caller_ranges.as_mut().expect("caller").callers_closed = true; f.edit_joined().unknown_callers = false; }
                9 => f.edit_local().field_deps.clear(),
                _ => f.edit_joined().caller_ranges.as_mut().expect("caller").sites = 2,
            }
            let bytes = std::str::from_utf8(&archive)?.replace(&serde_json::to_string(&index.functions[0])?,&serde_json::to_string(f)?);
            assert_eq!(Index::read(bytes.as_bytes()).is_ok(),mutation == 0);
            write_snapshot(changed,digest(&archive),&mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
            for (q,v) in [("--function","value"),("--field-deps","0x2000")] {
                let mut out = Vec::new();
                assert_eq!(session.query(q,Some(v),&mut out).is_ok(),mutation == 0);
                assert_eq!(out.is_empty(),mutation != 0);
            }
        }
        Ok(())
    }

    #[test]
    fn repaired_directory_checksum_cannot_replace_stats() -> Result<(),Box<dyn std::error::Error>> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let index = crate::tests::delegation_fixture();
        index.write(File::create(&source)?)?;
        WorkspaceSession::write_query_cache(&source,&cache)?;
        {
            let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
            let mut expected = Vec::new();
            index.query("--stats",None,&mut expected)?;
            let mut actual = Vec::new();
            session.query("--stats",None,&mut actual)?;
            assert_eq!(actual,expected);
            let crate::session::Backing::Seekable(s) = &session.backing else { unreachable!() };
            assert!(s.full.is_none() && s.decoded.is_empty());
        }
        let mut bytes = std::fs::read(&cache)?;
        let offset = u64::from_le_bytes(bytes[12..20].try_into()?) as usize;
        let marker = b"\"stats\":{\"functions\":";
        let at = bytes[offset..].windows(marker.len()).position(|s| s == marker).expect("stats");
        bytes[offset + at + marker.len()] = b'9';
        let checksum = digest_parts([&bytes[20..52],&bytes[offset..]]);
        bytes[52..84].copy_from_slice(&checksum);
        std::fs::write(&cache,bytes)?;
        let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
        let mut out = Vec::new();
        assert!(session.query("--stats",None,&mut out).expect_err("uncertified stats").contains("source archive"));
        assert!(out.is_empty());
        Ok(())
    }

    #[test]
    fn repaired_directory_checksum_cannot_omit_an_adjacency() -> Result<(),Box<dyn std::error::Error>> {
        let tmp = tempfile::tempdir()?;
        let source = tmp.path().join("source");
        let cache = tmp.path().join("cache");
        let mut index = crate::tests::delegation_fixture();
        let f = &mut index.functions[0];
        f.edit_local().accesses.push(crate::Access { site:Some((0,0)),width:32,address_bits:32,base:0x2000,write:true,
            ..Default::default() });
        f.edit_identity().blocks = f.blocks.max(1);
        f.edit_identity().ops = f.ops.max(1);
        f.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
        f.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
        f.edit_local().field_deps.push(crate::FieldDep { write:crate::FieldRef::Global(1),read:None,effect:crate::Mutation::Zero,amount:0 });
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        std::fs::write(&source,&bytes)?;
        let fingerprint = digest(&bytes);
        let mut cursor = io::Cursor::new(Vec::new());
        write_snapshot(index,fingerprint,&mut cursor)?;
        let mut buf = cursor.into_inner();
        let offset = u64::from_le_bytes(buf[12..20].try_into()?) as usize;
        let len = u64::from_le_bytes(buf[offset..offset+8].try_into()?) as usize;
        let range = offset+8..offset+8+len;
        let mut metadata:serde_json::Value = serde_json::from_slice(&buf[range.clone()])?;
        metadata["dependencies"]["links"].as_array_mut().expect("graph").pop().expect("link");
        let json = serde_json::to_vec(&metadata)?;
        buf[offset..offset+8].copy_from_slice(&(json.len() as u64).to_le_bytes());
        buf.splice(range,json);
        let checksum = digest_parts([fingerprint.as_slice(),&buf[offset..]]);
        buf[52..84].copy_from_slice(&checksum);
        std::fs::write(&cache,buf)?;
        let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
        assert!(session.query("--field-deps",Some("0x2000"),&mut Vec::new()).is_err());
        Ok(())
    }

    #[test]
    fn noncanonical_object_order_round_trips_through_the_query_cache() -> Result<(),Box<dyn std::error::Error>> {
        let tmp = tempfile::tempdir()?;
        let source = tmp.path().join("source");
        let cache = tmp.path().join("cache");
        let mut index = crate::tests::delegation_fixture();
        index.objects.push(ObjectName { base:0x800,size:4,name:"Last".into(),..Default::default() });
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        let text = std::str::from_utf8(&archive)?;
        let mut lines: Vec<_> = text.lines().collect();
        let first = lines.iter().position(|line| line.contains("\"Pointer\"")).expect("first object");
        let last = lines.iter().position(|line| line.contains("\"Last\"")).expect("second object");
        lines.swap(first,last);
        let text = lines.join("\n") + "\n";
        std::fs::write(&source,&text)?;
        let reordered = Index::read(text.as_bytes())?;
        assert!(!reordered.objects.is_sorted());
        WorkspaceSession::write_query_cache(&source,&cache)?;
        let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
        for (flag,name) in [("--function","Caller"),("--field-deps","Pointer")] {
            let mut expected = Vec::new();
            reordered.query(flag,Some(name),&mut expected)?;
            let mut actual = Vec::new();
            session.query(flag,Some(name),&mut actual)?;
            assert_eq!(actual,expected);
        }
        Ok(())
    }

    #[test]
    fn repaired_directory_cannot_redirect_even_an_empty_named_plan() -> Result<(),Box<dyn std::error::Error>> {
        let tmp = tempfile::tempdir()?;
        let source = tmp.path().join("source");
        let cache = tmp.path().join("cache");
        let mut index = crate::tests::delegation_fixture();
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source,&archive)?;
        let fingerprint = digest(&archive);
        // No adjacency for this object at either address. A checksum repair
        // cannot allow a forged name to select an empty set of witnesses.
        index.objects.iter_mut().find(|o| o.name == "Pointer").expect("named object").base = 0x800;
        write_snapshot(index,fingerprint,&mut File::create(&cache)?)?;
        let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
        let mut output = Vec::new();
        let err = session.query("--field-deps",Some("Pointer"),&mut output).expect_err("redirected selector");
        assert!(err.contains("source archive") && output.is_empty(),"{err}");
        Ok(())
    }

    #[test]
    fn both_readers_validate_field_and_guard_geometry() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{FieldGuard, ParamField, Pc};
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let index = Index {
            header: Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name,
                Default::default()), contracts: vec![] },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000);
                fixture.edit_identity().name = "field".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 3;
                fixture.edit_local().inputs = vec![0, 1];
                fixture.edit_joined().method_slots = vec![(0x5000, 0)];
                fixture.edit_local().field_deps = vec![crate::FieldDep { write:crate::FieldRef::Parameter(0),read:None,effect:crate::Mutation::Zero,amount:0 }];
                fixture.edit_local().param_fields = vec![ParamField { site: (1, 0), register: 0, offset: 4, width: 32, write: true,
                    arithmetic: Default::default(),
                    source: None, type_hint: None, guarded: false,
                    guards: vec![FieldGuard { block: 0, register: 1, width: 8, equal: true, value: 7 }] }];
                fixture
            }], ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        for mutation in 0..=11 {
            let mut altered = index.clone();
            let f = &mut altered.functions[0];
            match mutation {
                0 => {}
                1 => f.edit_local().param_fields[0].width = 0,
                2 => f.edit_local().param_fields[0].site.0 = 2,
                3 => f.edit_local().param_fields[0].guards[0].value = 256,
                4 => f.edit_local().param_fields[0].guards[0].register = 0,
                5 => f.edit_local().param_fields.extend_from_within(..1),
                6 => f.edit_joined().method_slots[0].1 = 128,
                7 => f.edit_joined().method_slots[0].0 = 3,
                8 => {
                    f.edit_identity().ops = 4;
                    f.edit_local().param_fields[0].site.1 = 3;
                    let mut other = f.local().param_fields[0].clone();
                    other.site.0 = 0;
                    other.guards.clear();
                    f.edit_local().param_fields.insert(0, other);
                }
                9..=11 => {
                    f.edit_local().input_types.insert(0, crate::PortType { scalar: crate::PortScalar::Pointer,
                        shape: Some(crate::ShapeRef(0)), ..Default::default() });
                    f.edit_local().shapes = vec![crate::Shape {
                        fields: vec![crate::ShapeFieldGroup::Field(crate::ShapeField {
                            offset: 0, width: 32, reads: Vec::new(),
                            writes: vec![crate::PortType { scalar: crate::PortScalar::Pointer, ..Default::default() }],
                        })],
                        ..Default::default()
                    }];
                    let entry = f.entry;
                    f.edit_joined().receiver_stamps.push(ir_analysis::codeptr::flow::Stamp {
                        register: 0, table: 0x5000, writer: entry, store: entry, returned: false,
                        offset: 0, stack_frame: false, open_call_preservation: false,
                    });
                    f.edit_joined().method_slots.clear();
                    f.edit_local().param_fields.clear();
                    f.edit_local().field_deps.clear();
                    match mutation {
                        9 => f.fixture_failure("failed".into()),
                        10 => f.edit_local().unmodeled_here = true,
                        _ => f.edit_local().inputs.clear(),
                    }
                }
                _ => unreachable!(),
            }
            let body = serde_json::to_string(f)?;
            let bytes = std::str::from_utf8(&archive)?.replace(&serde_json::to_string(&index.functions[0])?, &body);
            let read = Index::read(bytes.as_bytes());
            assert_eq!(read.is_ok(), mutation == 0, "archive mutation {mutation}");
            write_snapshot(altered, digest(&archive), &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            let mut out = Vec::new();
            let result = session.query("--function", Some("field"), &mut out);
            assert_eq!(result.is_ok(), mutation == 0, "QIDX mutation {mutation}: {result:?}");
            if mutation == 0 {
                let crate::session::Backing::Seekable(s) = &session.backing else { unreachable!() };
                assert!(s.full.is_none());
                assert_eq!(s.decoded.len(),1);
                assert_eq!(s.decoded[&0], index.functions[0]);
                assert_eq!(read?.functions, index.functions);
            } else { assert!(out.is_empty()); }
        }
        let mut forged = index.clone();
        let mut other = forged.functions[0].clone();
        other.edit_identity().entry.1 += 4;
        forged.functions.push(other);
        let mut valid = forged.clone();
        valid.functions[1].edit_joined().method_slots[0].1 = 1;
        let mut bytes = vec![];
        valid.write(&mut bytes)?;
        let altered = std::str::from_utf8(&bytes)?.replace(&serde_json::to_string(&valid.functions[1])?,
            &serde_json::to_string(&forged.functions[1])?);
        assert!(Index::read(altered.as_bytes()).expect_err("conflicting archive slot").contains("slot owners"));
        assert!(forged.write(Vec::new()).expect_err("conflicting slot").contains("slot owners"));
        write_snapshot(forged, digest(&archive), &mut File::create(&cache)?)?;
        assert!(WorkspaceSession::open_with_cache(&source, &cache).is_err());
        let mut unknown = index.clone();
        unknown.header.semantic_contract.abi = "unknown".into();
        assert!(unknown.functions[0].validate_row(&unknown.header).is_err());
        // A body cannot create its own ABI by claiming arbitrary input lanes.
        let body = serde_json::to_string(&unknown.functions[0])?;
        unknown.functions[0].edit_local().param_fields.clear();
        unknown.functions[0].edit_local().field_deps.clear();
        unknown.functions[0].edit_joined().method_slots.clear();
        let mut clean = Vec::new();
        unknown.write(&mut clean)?;
        let altered = std::str::from_utf8(&clean)?.replace(&serde_json::to_string(&unknown.functions[0])?, &body);
        assert!(Index::read(altered.as_bytes()).is_err());
        std::fs::write(&source, &clean)?;
        unknown.functions[0] = index.functions[0].clone();
        write_snapshot(unknown, digest(&clean), &mut File::create(&cache)?)?;
        let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
        assert!(session.query("--function", Some("field"), &mut Vec::new()).is_err());
        Ok(())
    }

    #[test]
    fn rejects_every_older_cache_for_a_current_archive() -> Result<(), Box<dyn std::error::Error>> {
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
        for version in 0..MAGIC[6] {
            let mut older = MAGIC;
            older[6] = version;
            File::options().write(true).open(&cache)?.write_all(&older)?;
            let error = WorkspaceSession::open_with_cache(&source, &cache).err().expect("old cache format");
            assert!(error.contains("not a supported query cache"), "v{version}: {error}");
        }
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
    fn archive_and_targeted_reads_bind_fresh_writers_and_exports() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{CodePtrConditions, DispatchSlot, FieldWriter, FreshStore, LinkedStamp, Pc};
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let (caller, writer, allocator, target) = (Pc(0, 0x1000), Pc(0, 0x2100), Pc(0, 0x2200), Pc(0, 0x2300));
        let store = FreshStore { block: 1, instruction: 1, source: Pc(0, 0x2110), table: 0x2400, receiver_offset: 0 };
        let origin = ir_analysis::memory::Freshness { allocator, bits: 64, register: 0, min_bytes: 32,
            aliases: 0, depth: 1, nullable: true, fresh_unaliased: true, fresh_except_escaped_to: None };
        for linked in [false, true] {
            let mut index = Index::default();
            let header = &mut index.header.semantic_contract;
            *header = crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
            let conditions = CodePtrConditions { declared_body: true, fresh_unaliased: true, stack_frame: true,
                linked_library: linked, ..Default::default() };
            let mut evidence = crate::IndirectEvidence { fresh: Some(origin.clone()), conditions,
                slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default() };
            if linked {
                header.linked_exports.push(crate::whole::LinkedLibrary { name: "dependency".into(), declared: true,
                    sha1: "b".repeat(40), exports_sha256: "c".repeat(64), bound: 1,
                    placement: ir_analysis::effects::Placement { start: 0, end: 0x1000, window: 0x2000 } });
                let link = LinkedStamp { binding: Pc(0, 0x1100), entry: Pc(0, 0x2050), stamp: ir_analysis::codeptr::flow::Stamp {
                    returned: true, register: 0, offset: 0, table: store.table, writer, store: store.source,
                    stack_frame: true, open_call_preservation: false } };
                index.objects.push(ObjectName { base: link.binding.1, size: 0, name: "dependency!factory".into(),
                    provenance: Some(crate::ObjectProvenance::PeImport) });
                let mut placed = origin.clone();
                placed.fresh_except_escaped_to = Some(Box::new(ir_analysis::memory::ConfinedEscape {
                    derived_access_only_through_load: true,
                    publications: vec![ir_analysis::memory::Publication { cell: 0x2800, buffer_offset: None, writer, store: store.source,
                        block: 1, instruction: 2, bits: 64 }],
                    slots_preserved: vec![0], calls: vec![],
                }));
                evidence.fresh = Some(placed.clone());
                header.linked_factories.push((link, placed));
                evidence.linked_exports.push(link);
                index.linked_dispatch.push(crate::DispatchTable { base: store.table, bits: 64, big_endian: false, targets: vec![target] });
                index.linked_dispatch_entries.push(target);
            } else {
                header.declared.push(crate::EntryIdentity { entry: allocator, sha1: "b".repeat(40) });
                header.allocators.push((allocator, ir_analysis::project::Allocation::Allocate {
                    bytes: 1, count: None, result: 0, nullable: true, zeroed: false, exclusive: true }));
                header.memory_regions.push(crate::GlobalRegion { start: 0x2800, end: 0x2900 });
                let publication = ir_analysis::memory::Publication { cell: 0x2800, buffer_offset: None, writer, store: Pc(0,0x2118),
                    block: 1, instruction: 2, bits: 64 };
                let step = ir_analysis::memory::PreservationStep { caller: writer, block: 1, source: Pc(0,0x2120),
                    callee: target, regions: 1, basis: ir_analysis::memory::Preservation::CheckedElementUses };
                let next = ir_analysis::memory::PreservationStep { block: 2, source: Pc(0,0x2128), ..step };
                let escape = ir_analysis::memory::ConfinedEscape { derived_access_only_through_load: true,
                    publications: vec![publication], slots_preserved: vec![0,24], calls: vec![step, next] };
                let witness = crate::ownership::CheckedUses { step, publications: escape.publications.clone(),
                    slots: escape.slots_preserved.clone() };
                evidence.fresh.as_mut().expect("origin").fresh_except_escaped_to = Some(Box::new(escape));
                let access = crate::Access { base: 0x2800, width:64, address_bits:64,
                    write:true, source:Some(publication.store), site: Some((1,2)), ..Default::default() };
                let span = crate::GlobalSpan::ExactRange { start:0x2800, end:0x2808 };
                let writes = crate::GlobalFootprint { writes:vec![span], reads:vec![] };
                let reads = crate::GlobalFootprint { reads:vec![span], writes:vec![] };
                let mut publisher = {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = writer;
                    fixture.edit_identity().name = "writer".into();
                    fixture.edit_identity().blocks = 3;
                    fixture.edit_identity().ops = 5;
                    fixture.edit_joined().fresh_stores = vec![store];
                    fixture.edit_joined().publication_stores = vec![publication];
                    fixture.edit_local().field_deps = vec![crate::FieldDep { write: crate::FieldRef::Global(0), read: None, effect: crate::Mutation::Computed, amount: 0 }];
                    fixture.edit_joined().checked_uses = vec![witness.clone(), crate::ownership::CheckedUses { step: next, ..witness }];
                    fixture.edit_local().accesses = vec![access.clone()];
                    fixture.edit_joined().direct_globals = writes;
                    fixture.edit_joined().transitive_globals = crate::GlobalFootprint {
                        reads:vec![span], writes:vec![span] };
                    fixture
                };
                for call in [step, next] {
                    publisher.edit_joined().calls.push(crate::CallEdge { target, source:call.source, kind:crate::EdgeKind::Direct, location:None,
                        reads:None, args:Vec::new() });
                    publisher.edit_call_facts().direct.push((call.block, target, Some(call.source)));
                }
                index.functions.push(publisher);
                index.functions.push({
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = target;
                    fixture.edit_identity().name = "helper".into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 2;
                    fixture.edit_joined().direct_globals = reads.clone();
                    fixture.edit_joined().transitive_globals = reads;
                    fixture.edit_local().accesses = vec![crate::Access { write:false, source:Some(target), site: Some((0,0)), ..access }];
                    fixture
                });
                evidence.writers.push(FieldWriter { function: writer, block: store.block, instruction: store.instruction,
                    source: Some(store.source), base: store.table, stride: 0, count: Some(1), parameter: None, target, conditions });
            }
            index.functions.insert(0, {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = caller;
                fixture.edit_identity().name = "caller".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                fixture.edit_machine().declared = true;
                fixture.edit_local().linked_library = linked;
                fixture.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord {
                    block: Some(0), source: Some(caller), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::Field,
                    completeness: crate::Completeness::Corroborated, location: None, targets: vec![target], evidence,
                    reason: Some(crate::IndirectReason::FreshObjectDeclaredContract) }]);
                fixture
            });
            let site = &index.functions[0].joined().indirect_sites.as_ref().expect("caller")[0];
            index.functions[0].edit_joined().confined_loads = vec![site.confined_load(caller).expect("checked load")];
            if linked {
                let mut buffer = index.clone();
                let escape = buffer.header.semantic_contract.linked_factories[0].1.fresh_except_escaped_to.as_mut().expect("escape");
                escape.publications[0].buffer_offset = Some(8);
                escape.calls.push(ir_analysis::memory::PreservationStep { caller:writer, block:1, source:Pc(0,0x2118), callee:target,
                    regions:1, basis:ir_analysis::memory::Preservation::CheckedElementUses });
                for valid in [true, false] {
                    let origin = &mut buffer.header.semantic_contract.linked_factories[0].1;
                    if !valid {
                        origin.fresh_except_escaped_to.as_mut().expect("escape").calls[0].basis = ir_analysis::memory::Preservation::DisjointGlobals;
                    }
                    let row = &mut buffer.functions[0];
                    let site = &mut row.edit_joined().indirect_sites.as_mut().expect("reader")[0];
                    site.evidence.fresh = Some(origin.clone());
                    row.edit_joined().confined_loads[0] = site.confined_load(caller).expect("buffer");
                    let result = buffer.write(Vec::new());
                    assert_eq!(result.is_ok(), valid, "{result:?}");
                }
            }
            if !linked {
                // Both calls to the installer execute the very same helper
                // instruction, with different offsets into the allocation.
                let mut shared = index.clone();
                let mut second = shared.functions[0].joined().indirect_sites.as_ref().expect("caller")[0].clone();
                second.source = Some(Pc(0, 0x1010));
                second.block = Some(1);
                second.evidence.slot.as_mut().expect("slot").vptr = Some(24);
                shared.functions[0].edit_identity().blocks = 2;
                shared.functions[0].edit_joined().confined_loads.push(second.confined_load(caller).expect("secondary"));
                shared.functions[0].edit_joined().indirect_sites.as_mut().expect("caller").push(second);
                shared.functions[1].edit_joined().fresh_stores.push(FreshStore { receiver_offset: 24, ..store });
                let mut bytes = Vec::new();
                shared.write(&mut bytes)?;
                assert_eq!(Index::read(bytes.as_slice())?.functions[1].joined().fresh_stores, shared.functions[1].joined().fresh_stores);
                shared.functions[1].edit_joined().fresh_stores[1].receiver_offset = 0;
                shared.functions[1].edit_joined().fresh_stores[1].table += 8;
                assert!(shared.write(Vec::new()).is_err());

                // The second table was rejected by export admission. The
                // remaining stamp must still use the original two-call proof.
                let mut filtered = index.clone();
                let original = filtered.functions[0].joined().indirect_sites.as_ref().expect("sites")[0].evidence.fresh.clone();
                filtered.functions[1].edit_machine().declared = true;
                let mut summary = ir_analysis::effects::ExportSummary::opaque_declared(&arch_common::abi::WIN64);
                let stamp = ir_analysis::codeptr::flow::Stamp { returned: true, register: 0, offset: 0, table: store.table,
                    writer, store: store.source, stack_frame: true, open_call_preservation: false };
                let mut flow = ir_analysis::codeptr::flow::ExportFlow { entry: writer, extents: vec![], fresh: original,
                    installed: None,
                    stamps: vec![stamp, ir_analysis::codeptr::flow::Stamp { offset: 24, table: 0x2500, ..stamp }] };
                filtered.functions[1].edit_joined().confined_return = Some(Box::new(crate::ownership::ConfinedReturn {
                    origin: flow.fresh.clone().expect("origin"), stamps: flow.stamps.clone(),
                }));
                flow.stamps.retain(|s| s.table == store.table);
                flow.sync_preserved_slots();
                summary.flow = Some(Box::new(flow));
                filtered.exports = Some(crate::ExportTable { image: (0x1000,0x3000), summaries_included: true,
                    tables: vec![crate::DispatchTable { base: store.table, bits: 64, big_endian: false, targets: vec![target] }],
                    symbols: vec![crate::Export { name: Some("factory".into()), ordinal: None, entry: Some(writer),
                        summary: Some(summary), forward: None }] });
                let mut bytes = Vec::new();
                filtered.write(&mut bytes)?;
                assert_eq!(Index::read(bytes.as_slice())?.exports, filtered.exports);
                let mut substituted = filtered.clone();
                let exports = substituted.exports.as_mut().expect("exports");
                exports.tables.push(crate::DispatchTable { base: 0x2500, ..exports.tables[0].clone() });
                exports.symbols[0].summary.as_mut().expect("factory").flow.as_mut().expect("flow").stamps[0].table = 0x2500;
                assert!(substituted.write(Vec::new()).expect_err("substituted admitted table")
                    .contains("invalid linked flow entry, witness or table"));
                for case in 0..3 {
                    let mut malformed = filtered.clone();
                    let stamps = &mut malformed.functions[1].edit_joined().confined_return.as_mut().expect("return").stamps;
                    match case {
                        0 => stamps.swap(0, 1),
                        1 => stamps[1] = stamps[0],
                        _ => stamps[1].returned = false,
                    }
                    assert!(malformed.write(Vec::new()).is_err());
                }
                filtered.functions[1].edit_joined().confined_return.as_mut().expect("return").origin
                    .fresh_except_escaped_to.as_mut().expect("escape").calls.swap(0, 1);
                assert!(filtered.write(Vec::new()).is_err());
            }
            let mut archive = Vec::new();
            index.write(&mut archive)?;
            std::fs::write(&source, &archive)?;
            if linked {
                let mut dangling = index.clone();
                dangling.objects[0].base += 16;
                assert!(dangling.write(Vec::new()).expect_err("dangling binding").to_string().contains("no import record"));
                write_snapshot(dangling, digest(&archive), &mut File::create(&cache)?)?;
                // The source still has a valid import. The cache's redirected
                // import now fails the source projection check at open.
                let error = WorkspaceSession::open_with_cache(&source, &cache).err().expect("dangling cached binding");
                assert!(error.contains("selector names disagree with source archive"), "{error}");
            }
            if linked {
                for mutation in 0..5 {
                    let mut contract = index.header.semantic_contract.clone();
                    let (link, origin) = &mut contract.linked_factories[0];
                    match mutation {
                        0 => origin.aliases = 1 << origin.register,
                        1 => { origin.register = 63; link.stamp.register = 63; }
                        2 => origin.bits = 32,
                        3 => origin.fresh_except_escaped_to.as_mut().expect("escape").slots_preserved.push(24),
                        _ => {
                            origin.min_bytes = 136;
                            origin.fresh_except_escaped_to = None;
                            let (link, origin) = (*link, origin.clone());
                            contract.linked_factories.extend((1..=16).map(|i| (LinkedStamp {
                                stamp: ir_analysis::codeptr::flow::Stamp { offset: i*8, ..link.stamp }, ..link
                            }, origin.clone())));
                        }
                    }
                    assert!(contract.validate(&index.objects).is_err(), "linked header {mutation}");
                }
            }
            for mutation in 0..=if linked { 6 } else { 27 } {
                let mut altered = index.clone();
                let evidence = &mut altered.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].evidence;
                match (linked, mutation) {
                    (_, 0) => {}
                    (_, 1) => evidence.conditions.stack_frame = false,
                    (true, 2) => evidence.linked_exports[0].binding.1 += 16,
                    (true, 3) => evidence.linked_exports[0].entry.1 += 8,
                    (true, 4) => evidence.fresh.as_mut().expect("origin").allocator.1 += 16,
                    (true, 5) => evidence.fresh.as_mut().expect("origin").fresh_except_escaped_to.as_mut().expect("escape").publications[0].cell += 8,
                    (true, _) => evidence.fresh.as_mut().expect("origin").fresh_except_escaped_to.as_mut().expect("escape").slots_preserved.clear(),
                    (false, 2) => evidence.writers[0].function.1 += 1,
                    (false, 3) => evidence.writers[0].block = 0,
                    (false, 4) => evidence.writers[0].instruction = 2,
                    (false, 5) => evidence.writers[0].source = Some(writer),
                    (false, 6) => evidence.writers[0].stride = 8,
                    (false, 7) => evidence.writers[0].count = None,
                    (false, 8) => evidence.writers[0].parameter = Some(1),
                    (false, 9) => evidence.scan_incomplete = true,
                    (false, 10) => altered.functions[1].edit_identity().ops = 1,
                    (false, 11) => {
                        altered.functions[1].edit_local().unmodeled = true;
                        altered.functions[1].edit_machine().effects.host_observer = true;
                        altered.functions[1].edit_machine().effects.arch_host_observer = true;
                    }
                    (false, 12) => altered.functions[1].edit_local().unmodeled_here = true,
                    (false, 13) => evidence.slot.as_mut().expect("slot").vptr = Some(24),
                    (false, 14) => altered.functions[1].edit_joined().checked_uses.clear(),
                    (false, 15) => altered.functions[1].edit_joined().publication_stores.clear(),
                    (false, 16) => altered.functions[1].edit_call_facts().direct[0].0 = 0,
                    (false, 24) => evidence.fresh.as_mut().expect("fresh").fresh_except_escaped_to = None,
                    (false, _) => {
                        let e = evidence.fresh.as_mut().expect("fresh").fresh_except_escaped_to.as_mut().expect("escape");
                        match mutation {
                            17 => e.derived_access_only_through_load = false,
                            18 => e.publications[0].store.1 += 1,
                            19 => e.publications[0].instruction += 1,
                            20 => e.publications[0].bits = 32,
                            21 => e.calls[0].block = 0,
                            22 => e.calls[0].source.1 += 1,
                            23 => e.calls[0].basis = ir_analysis::memory::Preservation::DisjointGlobals,
                            25 => e.calls.clear(),
                            26 => { e.calls.remove(0); }
                            _ => e.calls.swap(0, 1),
                        }
                    }
                }
                let valid = mutation == 0;
                assert_eq!(altered.write(Vec::new()).is_ok(), valid, "archive: {linked} {mutation}");
                write_snapshot(altered, digest(&archive), &mut File::create(&cache)?)?;
                let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
                for _ in 0..2 {
                    let mut out = Vec::new();
                    let result = session.query("--function", Some("caller"), &mut out);
                    assert_eq!(result.is_ok(), valid, "cache: {linked} {mutation} {result:?}");
                    assert_eq!(out.is_empty(), !valid);
                }
            }
        }
        Ok(())
    }

    // Keep the body and source-side certificate in agreement when testing
    // the independent semantic validators, including deliberately bad rows.
    fn replace_first(archive:&[u8], original:&Index, changed:&Index) -> Result<String,Box<dyn std::error::Error>> {
        Ok(std::str::from_utf8(archive)?
            .replacen(&serde_json::to_string(&original.functions[0])?,&serde_json::to_string(&changed.functions[0])?,1)
            .replacen(&original.query_digest(1)?,&changed.query_digest(1)?,1))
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
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = entry;
                fixture.edit_identity().name = "entry".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                fixture
            }],
            linked_dispatch: vec![crate::DispatchTable { base: 0x2000, bits: 64, big_endian: false,
                targets: vec![Pc(0, 0x2110), Pc(0, 0x2100)] }],
            linked_dispatch_entries: vec![Pc(0, 0x2100), Pc(0, 0x2110)],
            ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        // The archive admits exports before the independent witness record.
        let mut exporting = index.clone();
        exporting.exports = Some(crate::ExportTable {
            image: (4096, 8192), summaries_included: false, symbols: vec![], tables: vec![],
        });
        let reordered = std::str::from_utf8(&archive)?.replace(&index.query_digest(1)?, &exporting.query_digest(1)?)
            .replace(r#"{"kind":"linked_dispatch"#,
            "{\"kind\":\"exports\",\"image\":[4096,8192],\"summaries_included\":false,\"symbols\":0,\"tables\":[]}\n{\"kind\":\"linked_dispatch");
        let reordered_path = dir.path().join("reordered");
        std::fs::write(&reordered_path,reordered)?;
        WorkspaceSession::write_query_cache(&reordered_path,&cache)?;
        WorkspaceSession::open_with_cache(&reordered_path,&cache)?;
        let mut o32 = index.clone();
        let contract = &mut o32.header.semantic_contract;
        contract.isa = "mips".into();
        contract.abi = arch_common::abi::O32.name.into();
        o32.linked_dispatch[0].bits = 32;
        o32.linked_dispatch[0].big_endian = true;
        o32.functions[0].edit_joined().indirect_sites = Some(vec![crate::IndirectRecord {
            block: Some(0), source: Some(entry), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
            completeness: crate::Completeness::Corroborated, location: None, targets: vec![Pc(0,0x2100)], reason: None,
            evidence: crate::IndirectEvidence { linked_table:Some(0x2000), slot:Some(crate::DispatchSlot { offset:4, vptr:Some(0) }),
                conditions: crate::CodePtrConditions { linked_library:true, ..Default::default() }, ..Default::default() },
        }]);
        o32.validate(1)?;
        let linked = Pc(0, 0x2100);
        let mut collision = index.clone();
        collision.functions[0].edit_identity().entry = linked;
        for premise in [false, true] {
            collision.functions[0].edit_local().linked_library = premise;
            assert!(collision.validate(1).is_err_and(|e| e.contains("linked-library window")));
            write_snapshot(collision.clone(), digest(&archive), &mut File::create(&cache)?)?;
            assert!(WorkspaceSession::open_with_cache(&source,&cache).is_err_and(|e| e.contains("linked-library window")));
        }
        let mut overlap = index.clone();
        overlap.linked_dispatch[0].targets[1] = Pc(0,0x2008);
        overlap.linked_dispatch_entries[0] = Pc(0,0x2008);
        assert!(overlap.validate(1).is_err());
        write_snapshot(overlap, digest(&archive), &mut File::create(&cache)?)?;
        assert!(WorkspaceSession::open_with_cache(&source,&cache).is_err());
        let mut fabricated = index.clone();
        fabricated.linked_dispatch[0].targets[1] = Pc(0,0x2200);
        write_snapshot(fabricated, digest(&archive), &mut File::create(&cache)?)?;
        assert!(WorkspaceSession::open_with_cache(&source,&cache).is_err());
        let mut outside = index.clone();
        outside.functions[0].edit_local().linked_library = true;
        outside.functions[0].edit_out_writes().push(crate::OutWrite { register: 1, return_min_bytes: None,
            offset: 0, bits: 64, big_endian: false, value: None, places: vec![], dispatch_table: Some(0x3000) });
        assert!(outside.validate(1).is_err());
        write_snapshot(outside, digest(&archive), &mut File::create(&cache)?)?;
        let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
        assert!(session.query("--function",Some("entry"),&mut Vec::new()).is_err());
        for exports in [false, true] {
            for (offset, targets, valid) in [
                (8, vec![linked], true), (-8, vec![linked], false), (4, vec![linked], false),
                (1024, vec![linked], false), (8, vec![], false), (8, vec![Pc(0, 0x3000)], false),
                (8, vec![Pc(0, 0x2008)], false), (8, vec![Pc(0, 0x200f)], false), (8, vec![Pc(0, 0x2010)], false),
                (8, vec![Pc(0, 0x2110)], false), (0, vec![Pc(0, 0x2110)], true), (16, vec![linked], false),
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
                forged.functions[0].edit_joined().indirect_sites = Some(vec![crate::IndirectRecord {
                    block: Some(0), source: Some(entry), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
                    completeness: crate::Completeness::Corroborated, location: None, targets, reason: None, evidence,
                }]);
                let text = replace_first(&archive,&index,&forged)?;
                std::fs::write(&source,&text)?;
                write_snapshot(forged, digest(text.as_bytes()), &mut File::create(&cache)?)?;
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
    fn closed_registry_binds_disjoint_rows_on_archive_and_targeted_reads() -> Result<(), Box<dyn std::error::Error>> {
        use crate::{FieldBase, FieldKey, Pc, WriterAccounting, WriterCoverage, ownership::{CallbackStore, RegistryCheck}};
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let (reader, target, other) = (Pc(0, 0x100), Pc(0, 0x200), Pc(0, 0x300));
        let field = FieldKey { base: FieldBase::GlobalBase(0x4000), byte_offset: 0 };
        let site = crate::IndirectRecord { source: Some(reader), block: Some(0), kind: crate::SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Field, location: Some(0x4000), completeness: crate::Completeness::Corroborated,
            reason: Some(crate::IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride), targets: vec![target],
            evidence: crate::IndirectEvidence {
                conditions: crate::CodePtrConditions { initial_data_section: true, ..Default::default() },
                writer_accounting: Some(WriterAccounting { field, installation: None,
                    coverage: WriterCoverage::ClosedImageObserved { initializer: Some(target) } }), ..Default::default()
            } };
        let check = RegistryCheck { block: 0, source: reader, cell: 0x4000, initializer: Some(target), writers: vec![] };
        let mut index = Index::default();
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
        index.header.semantic_contract.memory_regions.push(crate::GlobalRegion { start: 0x4000, end: 0x6000 });
        let writes = crate::GlobalFootprint { reads: vec![], writes: vec![crate::GlobalSpan::ExactRange {
            start: 0x5000, end: 0x5008 }] };
        index.functions = vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = reader;
                fixture.edit_identity().name = "reader".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 1;
                fixture.edit_joined().registry_checks = vec![check];
                fixture.edit_joined().indirect_sites = Some(vec![site]);
                fixture.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = target;
                fixture.edit_identity().name = "target".into();
                fixture.edit_identity().blocks = 1;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = other;
                fixture.edit_identity().name = "other".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().direct_globals = writes.clone();
                fixture.edit_joined().transitive_globals = writes;
                fixture.edit_local().accesses = vec![crate::Access { base: 0x5000, width: 64, address_bits: 64,
                    write: true, source: Some(other), ..Default::default() }];
                fixture
            },
        ];
        index.functions[0].edit_joined().registry_catalog = crate::ownership::catalog_digest(index.functions.iter()).map(Box::new);
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        for case in 0..4 {
            let mut altered = index.clone();
            let row = &mut altered.functions[2];
            match case {
                0 => {}
                1 => row.edit_joined().callback_stores.push(CallbackStore::Write { block: 0, instruction: 0, source: Some(other), field, target: other,
                    parameter: None, conditions: Default::default() }),
                2 => row.edit_local().accesses[0].source = Some(Pc(0, 0x301)),
                _ => {
                    row.edit_joined().direct_globals.writes.insert(0, crate::GlobalSpan::ExactRange { start: 0x4000, end: 0x4008 });
                    row.edit_joined().transitive_globals = row.joined().direct_globals.clone();
                }
            }
            row.validate_row(&index.header)?;
            let row_json = serde_json::to_string(row)?;
            let text = std::str::from_utf8(&archive)?
                .replace(&index.query_digest(1)?, &altered.query_digest(1)?)
                .replace(&serde_json::to_string(&index.functions[2])?, &row_json);
            let forged = dir.path().join(format!("forged-{case}"));
            std::fs::write(&forged, &text)?;
            let decoded = Index::read(text.as_bytes());
            write_snapshot(altered, digest(text.as_bytes()), &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&forged, &cache)?;
            let result = session.query("--function", Some("reader"), &mut Vec::new());
            if case == 0 {
                decoded?;
                result?;
            } else {
                for error in [decoded.expect_err("bad archive"), result.expect_err("bad QIDX")] {
                    assert!(error.contains("closed registry catalog mismatch"), "case {case}: {error}");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn archive_and_targeted_queries_reject_incomplete_global_closures() -> Result<(), Box<dyn std::error::Error>> {
        let dir = tempfile::tempdir()?;
        let source = dir.path().join("archive");
        let cache = dir.path().join("cache");
        let mut index = crate::tests::delegation_fixture();
        let span = crate::GlobalSpan::ExactRange { start: 10, end: 14 };
        for row in &mut index.functions {
            row.edit_joined().direct_globals = Default::default();
            row.edit_joined().transitive_globals = Default::default();
            row.edit_local().delegated_accesses.clear();
        }
        index.functions[0].edit_local().accesses = vec![crate::Access { base: 10, address_bits: 32, width: 32, ..Default::default() }];
        index.functions[0].edit_joined().direct_globals = crate::GlobalFootprint { reads: vec![span], writes: vec![] };
        index.functions[0].edit_joined().transitive_globals = index.functions[0].joined().direct_globals.clone();
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        for case in 0..12 {
            let mut altered = index.clone();
            let row = &mut altered.functions[0];
            match case {
                9..=11 => {
                    let load = ir_analysis::Pc(0, 0x104);
                    row.edit_local().accesses = vec![crate::Access { source: Some(load), stride: 4, bounds: Some((0, 2)),
                        index_kind: Some(crate::AccessIndexKind::Value), local_guard_upper: Some(2), ..row.local().accesses[0].clone() }];
                    row.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord { source: Some(ir_analysis::Pc(0, 0x118)),
                        block: None, kind: crate::SiteKind::IndirectJump, origin: crate::SiteOrigin::Table, location: Some(10),
                        completeness: crate::Completeness::Open, reason: None, targets: vec![], evidence: crate::IndirectEvidence {
                            load_source: Some(if case == 10 { ir_analysis::Pc(0, 0x108) } else { load }), ..Default::default()
                        } }]);
                    if case == 11 { let accesses = &mut row.edit_local().accesses; accesses.push(crate::Access { base: 20, ..accesses[0].clone() }); }
                    row.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
                    row.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                }
                8 => {
                    let mut via = crate::tests::delegation_fixture().functions[0].edit_local().delegated_accesses.remove(0);
                    via.access = crate::Access { source: via.access.source, stride: 4, bounds: Some((0, 2)),
                        index_kind: Some(crate::AccessIndexKind::Value), local_guard_upper: Some(2), ..row.local().accesses[0].clone() };
                    row.edit_local().delegated_accesses.push(via);
                    row.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
                }
                7 => row.edit_local().accesses[0].write = true,
                6 => row.edit_joined().direct_globals.reads.clear(),
                5 => { row.edit_joined().direct_globals.reads.clear(); row.edit_joined().transitive_globals.reads.clear(); }
                4 => row.edit_local().unlisted.frame[1] = 1,
                0 => row.edit_joined().transitive_globals.reads.clear(),
                1 => row.edit_machine().effects.unknown_call = true,
                2 => row.edit_joined().calls[0].kind = crate::EdgeKind::DirectExternal,
                _ => {
                    row.edit_joined().transitive_globals.reads = vec![crate::GlobalSpan::UnknownGlobal];
                    row.edit_joined().transitive_globals.writes = vec![crate::GlobalSpan::UnknownGlobal];
                }
            }
            let text = replace_first(&archive,&index,&altered)?;
            let decoded = Index::read(text.as_bytes());
            assert_eq!(decoded.is_ok(), matches!(case, 3 | 9), "archive case {case}: {:?}", decoded.err());
            std::fs::write(&source,&text)?;
            write_snapshot(altered, digest(text.as_bytes()), &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            let result = session.query("--function", Some("Caller"), &mut Vec::new());
            assert_eq!(result.is_ok(), matches!(case, 3 | 9), "QIDX case {case}: {result:?}");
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
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = ir_analysis::Pc(0, 0x1000);
                fixture.edit_identity().name = "entry".into();
                fixture
            }],
            ..Default::default()
        };
        let mut archive = Vec::new();
        index.write(&mut archive)?;
        std::fs::write(&source, &archive)?;
        // The body and directory digests match. A targeted query must
        // still reject impossible linked evidence without opening all rows.
        for completeness in [crate::Completeness::Exhaustive, crate::Completeness::Corroborated] {
            let mut forged = index.clone();
            let row = &mut forged.functions[0];
            let entry = row.entry;
            row.edit_joined().transitive_globals = crate::GlobalFootprint { reads: vec![crate::GlobalSpan::UnknownGlobal], writes: vec![crate::GlobalSpan::UnknownGlobal] };
            let stamp = ir_analysis::codeptr::flow::Stamp { returned: true, register: 0, offset: 0, table: 0x2000,
                writer: entry, store: entry, stack_frame: false, open_call_preservation: false };
            row.edit_identity().blocks = 1;
            row.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord {
                block: Some(0), source: Some(entry), kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
                completeness, location: None, targets: vec![entry], reason: None,
                evidence: crate::IndirectEvidence {
                    linked_exports: vec![crate::LinkedStamp { binding: entry, entry, stamp }],
                    conditions: crate::CodePtrConditions { linked_library: true, ..Default::default() },
                    slot: Some(crate::DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default()
                },
            }]);
            let text = replace_first(&archive,&index,&forged)?;
            std::fs::write(&source,&text)?;
            write_snapshot(forged, digest(text.as_bytes()), &mut File::create(&cache)?)?;
            let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
            let mut out = Vec::new();
            let error = session.query("--function", Some("entry"), &mut out).expect_err("invalid cached witness");
            assert!(error.contains("invalid linked export witness") && out.is_empty(), "{error}");
        }
        for (invalid_geometry, expected) in [(false, "proved-receipt mark"), (true, "invalid address or access width")] {
            let mut altered = index.clone();
            let row = &mut altered.functions[0];
            if invalid_geometry {
                row.edit_identity().blocks = 1;
                row.edit_identity().ops = 1;
                row.edit_joined().transitive_globals.reads.push(crate::GlobalSpan::UnknownGlobal);
                let entry = row.entry;
                row.edit_local().delegated_accesses.push(crate::DelegatedAccess {
                    access: crate::Access { width: 8, address_bits: 64, ..Default::default() },
                    block: 0, callee: entry, leaf: entry, leaf_site: (0, 0), leaf_source: None,
                    leaf_field: None, tail: Vec::new(),
                });
            } else {
                row.edit_joined().proved_receipt_here = true;
            }
            let text = replace_first(&archive,&index,&altered)?;
            std::fs::write(&source,&text)?;
            let fingerprint = digest(text.as_bytes());
            let mut cursor = io::Cursor::new(Vec::new());
            write_snapshot(altered, fingerprint, &mut cursor)?;
            let mut bytes = cursor.into_inner();
            if invalid_geometry {
                // Change only the body, then repair both digests. The cache's
                // stats builder would reject this form before writing it.
                let directory = usize::try_from(u64::from_le_bytes(bytes[12..20].try_into()?))?;
                let body = &mut bytes[PREFIX_LEN as usize..directory];
                let mut forged: PublishedSummary = serde_json::from_slice(body)?;
                forged.edit_local().delegated_accesses[0].access.address_bits = 65;
                body.copy_from_slice(&serde_json::to_vec(&forged)?);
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
