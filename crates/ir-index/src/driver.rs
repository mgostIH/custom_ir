//! Shared index file/argument boundary for the GBA and N64 inspectors. Query mode never decodes code.
use super::{Index, WorkspaceSession, query::{Direction, QueryOptions, WitnessOptions, service, supports_json}};
use crate::query::{MAX_QUERY_HOPS, MAX_TOUCH_LANDMARKS, QueryRequest};
use crate::HardwareLookup;
use ir_analysis::project::{Annotations, FunctionAnnotation, Project};
use ir_core::io::{PinnedOutput, WritePolicy};
use crate::whole::RunProfile;

/// Read-only hook invoked per `--xrefs` query inside [`IndexOptions::run_bound_query_with_xrefs`].
/// Receives a borrowed [`crate::LiteralJoinIndex`] instead of `&mut WorkspaceSession` so callers
/// cannot replace a generation-pinned archive.
pub type XrefEnricher<'a> =
    dyn FnMut(&crate::LiteralJoinIndex, u64, Option<ir_analysis::Pc>, Vec<u8>, bool, usize, &mut dyn Write) -> Result<(), String> + 'a;
use flate2::{Compression, write::GzEncoder};
use serde::Serialize;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs::{self, File},
    io::{BufReader, Write},
    path::{Path, PathBuf},
    sync::{Arc, Mutex, PoisonError, atomic::{AtomicUsize, Ordering}},
    time::Instant,
};

/// Uncompressed bytes per gzip member. The index is a sequence of members,
/// each compressed on its own (at once, when threads allow): the stream is
/// the same whatever the thread count, and any gzip reader takes it whole.
const GZIP_MEMBER_BYTES: usize = 4 << 20;

/// Writes what it is given to `out` as gzip members of [`GZIP_MEMBER_BYTES`]
/// each (the last one shorter), holding at most `jobs` (at most 16) members'
/// input at once and compressing them on that many threads. [`Self::finish`]
/// writes the rest.
struct GzipMembers<'w, W: Write> {
    out: &'w mut W,
    jobs: usize,
    pending: Vec<u8>,
    written: bool,
}

impl<'w, W: Write> GzipMembers<'w, W> {
    fn new(out: &'w mut W, jobs: usize) -> Self {
        Self { out, jobs: jobs.clamp(1, 16), pending: Vec::new(), written: false }
    }

    /// Compress and write the pending whole members, or with `last` all of
    /// it (an empty stream still gets one member).
    fn drain(&mut self, last: bool) -> std::io::Result<()> {
        let whole = if last { self.pending.len() } else { self.pending.len() / GZIP_MEMBER_BYTES * GZIP_MEMBER_BYTES };
        if whole == 0 && (!last || self.written) {
            return Ok(());
        }
        let compress = |chunk: &[u8]| {
            let mut encoder = GzEncoder::new(Vec::with_capacity(chunk.len() / 4), Compression::default());
            encoder.write_all(chunk).and_then(|()| encoder.finish())
        };
        let chunks: Vec<&[u8]> = if whole == 0 { vec![&[]] } else { self.pending[..whole].chunks(GZIP_MEMBER_BYTES).collect() };
        let done: Vec<Mutex<Option<_>>> = chunks.iter().map(|_| Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        let work = || loop {
            let k = next.fetch_add(1, Ordering::Relaxed);
            let Some(chunk) = chunks.get(k) else { break };
            let member = compress(chunk);
            *done[k].lock().unwrap_or_else(PoisonError::into_inner) = Some(member);
        };
        std::thread::scope(|scope| {
            for _ in 1..self.jobs.min(chunks.len()) {
                if crate::worker_thread().spawn_scoped(scope, work).is_err() {
                    break;
                }
            }
            work();
        });
        for (chunk, slot) in chunks.iter().zip(done) {
            let member = match slot.into_inner().unwrap_or_else(PoisonError::into_inner) {
                Some(member) => member,
                None => compress(chunk),
            }?;
            self.out.write_all(&member)?;
        }
        self.written = true;
        self.pending.drain(..whole);
        Ok(())
    }

    fn finish(mut self) -> Result<(), String> {
        self.drain(true).map_err(|e| e.to_string())
    }
}

impl<W: Write> Write for GzipMembers<'_, W> {
    /// Takes only what fits the batch, so at most `jobs` members' input is
    /// held at once however large one write is.
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let batch = self.jobs * GZIP_MEMBER_BYTES;
        let take = bytes.len().min(batch - self.pending.len());
        self.pending.extend_from_slice(&bytes[..take]);
        if self.pending.len() == batch {
            self.drain(false)?;
        }
        Ok(take)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Query flags shared by `--query-index FILE` and `custom-ir query INDEX`.
macro_rules! query_usage {
    () => {
        "
  Index queries and filters:
    TARGET is a function name, 0xPC[/ctxN] or NAME@0xPC[/ctxN].
    SELECTOR is a global name or hex address, including known hardware names.
    Global and table queries also accept START..END (exclusive) or START..=END.
    Offsets are signed hexadecimal bytes, e.g. +0x10 or -0x8. Counts are decimal.

  Overview and function lookup:
    --stats                  Summarize the index. Add --top-globals [N] for a ranking.
    --top-globals [N]        Rank objects by observations (default 20). Pointer-cell
                             storage and pointee observations share a row.
    --list-functions         List indexed functions by entry address.
    --find PATTERN           Match a case-insensitive substring in function, object
                             and RTTI names, including demangled names.
    --function TARGET        Show signature, effects, accesses and analysis failure.
    --address PC | --symbol NAME
                             Look up by entry or symbol; --address also shows
                             overlay notes for globals without a function there.
    --verbose                Expand sites in text function lookups only.
    --failures               Group failed analyses by outcome and reason.
    --unknown-causes         Rank local memory causes and open indirect-site reasons.
    --explain-unknown TARGET Show local causes and direct-call paths to their roots.

  Calls and references:
    --callers TARGET         Show recorded incoming calls.
    --callees TARGET         Show outgoing calls; --include-local adds non-call transfers.
    --call-sites TARGET      List known direct call sites and recorded argument values.
    --call-paths FROM TO     Find shortest proved direct-call chains and their sites.
    --transitive-effects TARGET
                             Follow proved direct calls to effects and touched objects.
    --max-depth N            Limit call depth (default 8 for --call-paths,
                             unlimited for --transitive-effects).
    --xrefs TARGET           Find references to a function, object or address.
      --exact-only           Omit non-exact indexed references, including possible
                             strided overlaps. Image candidates remain separate.
    --refs-from TARGET       List addresses referenced by this function.

  Global memory:
    --who-touches SELECTOR   Find functions that read or write the selected bytes.
    --global-struct SELECTOR Show observed fields and access examples.
      --include-possible     Add possible strided overlaps and unknown addresses
                             anchored at the selection.
      --selector-breakdown   Show constant selectors at known direct callers.
                             Required for --who-touches JSON; not exhaustive.
      --offset +0xN          Match field starts relative to the selection, or to
                             the loaded pointer for pointee fields.
      --reads-only | --writes-only   Restrict accesses (default both).

  Fields and dependencies:
    SUBJECT is a global, table or function. Use global:NAME or fn:NAME to resolve
    ambiguity. Append :rN or a register name such as :rcx to select a function input.
    --layout SUBJECT         Show fields, type hints, readers and writers.
    --field-accesses SUBJECT List access sites; accepts --offset and read/write filters.
    --field-writers SUBJECT  Same as --field-accesses with --writes-only.
    --field-search +0xN      Search all functions at this offset; accepts read/write filters.
      --width BITS           Match one access width (1 to 65535; default any).
      --evidence all|sites|shapes
                             Show parameter-relative sites, inferred type shapes
                             or both (default all). Shapes are not access sites.
    --field-deps SUBJECT     Trace field values. Use --offset to select a field;
                             possible unbounded matches are reported separately.
      --direction backward|forward   Trace writes to inputs (default) or reads to uses.
      --effect any|decrease|increase|zero   Keep paths to matching updates (default any).
      --hops N               Follow up to N dependencies (default 1, maximum 16).
    --touches LANDMARK       Repeat to find functions reaching every landmark via
                             direct calls. Use a function, global, range or SUBJECT+0xN.
      --hops N               Limit calls per landmark (default 2; 0 for local matches).

  Indirect transfers:
    --indirect-sites [TARGET] Show all recorded sites or just one function's sites.
      --open-only            Keep sites with open target sets only.
      --slot +0xN            Match a dispatch slot's byte offset.
      --vptr +0xN            Match the receiver's table-pointer byte offset.
    --indirect-tables [SELECTOR]
                             Find dispatch tables, fields and slots by base or slot address.
    --table-entries SELECTOR Show retained slots and targets by table base or range.
    --open-breakdown         Group open sites by recorded evidence.
      --by-loss              Group by transfer, where tracking stopped and budget.

  Output:
    --format text|json       Default text. Text only: --callers, --callees, --call-paths,
                             --transitive-effects and --unknown-causes. Each query writes
                             its own result; JSON --stats includes its --top-globals.
    --limit N                Page size for --indirect-sites (JSON default 50),
                             --field-search and --table-entries (JSON default 100).
                             Text shows all except unretained table placements (20).
                             For --open-breakdown this means --witness-limit instead.
    --result-offset N        Skip N rows (default 0) in each paged list separately,
                             including sites vs shapes and retained vs unretained slots.
    --witness-limit N        Cap examples, not result rows (0 hides examples). Defaults:
                             3: --who-touches, --global-struct, --indirect-sites,
                                --indirect-tables and --table-entries
                             5: --failures, --call-paths, --open-breakdown and --xrefs
                                (possible overlaps and navigation examples)
                            12: --transitive-effects
    --all-witnesses          Remove the example limit instead of setting it."
    };
}

pub const USAGE: &str = concat!(
    "--project DIR                 Matched image manifest, entries, hints and annotations; under its contract\n                                \
    declared-callee-contracts, facts/contracts.jsonl declares bodies the index\n                                \
    analyzes in place of the lifted ones (rows resting on them: declared-contract)\n  \
    --index-all --index-out FILE  Build a deterministic whole-image summary (canonical L1)\n  \
    --index-private-stack-values  Assume aligned byte RAM for private stack selector loads: in guarded L2, and in\n                                \
    callee effect summaries for call-site constants or ranges (their users: guarded-effects)\n  \
    --profile-out FILE            Separate timing profile, never part of index identity\n  \
    --index-reusable              Also record what each SCC's analysis left behind, for --reuse-index\n  \
    --reuse-index FILE            Replay FILE's records for SCCs whose inputs digest the same (records too);\n                                \
    the index is the one the same build without FILE writes\n  \
    --jobs N                      Analyze independent call-graph components on N threads (default 1; 0: one per\n                                \
    available CPU); the index is byte-identical for every N\n  \
    --query-index FILE            Query an existing snapshot, without lifting or loading a ROM\n",
    query_usage!(),
);

/// The query flags alone, as nested under `--query-index FILE` in [`USAGE`].
pub const QUERY_USAGE: &str = query_usage!();

/// The bodies `project` declares in place of lifted ones, for a machine
/// whose calling convention is `abi` and whose registers `width` describes.
/// With any, `contracts` gains the header contract their rows rest on and,
/// per body, its entry and the evidence the project gives for it. Fails
/// where a body standing in for a callee cannot model the ABI's return.
pub fn declared_bodies(
    project: Option<&Project>, abi: &arch_common::Abi<'_>,
    width: &dyn Fn(ir_core::ast::RegId) -> Option<ir_core::ast::Width>, contracts: &mut Vec<String>,
) -> Result<std::collections::BTreeMap<ir_core::provenance::Address, ir_core::ast::Function>, String> {
    let Some(project) = project else { return Ok(Default::default()) };
    let bodies = project.declared_bodies(abi, width)?;
    if !bodies.is_empty() {
        contracts.push(crate::whole::DECLARED_BODY_CONTRACT.to_owned());
        contracts.extend(project.contracts.iter().map(|(&entry, contract)| {
            format!("{}{}: {}", crate::whole::DECLARED_BODY_PREFIX, ir_analysis::Pc::from(entry), contract.evidence)
        }));
    }
    Ok(bodies)
}

/// Heap lifetime premises attached to explicitly admitted project declarations.
pub fn declared_allocators(project: Option<&Project>) -> std::collections::BTreeMap<
    ir_core::provenance::Address, ir_analysis::project::contracts::Allocation,
> {
    project.into_iter().flat_map(|project| &project.contracts)
        .filter_map(|(&address, contract)| Some((address, contract.allocator?))).collect()
}

/// Identify admitted bodies by semantics, not by their evidence labels.
pub fn declaration_identities(
    bodies: &std::collections::BTreeMap<ir_core::provenance::Address, ir_core::ast::Function>,
    allocators: &std::collections::BTreeMap<ir_core::provenance::Address, ir_analysis::project::contracts::Allocation>,
) -> Vec<crate::EntryIdentity> {
    bodies.iter().map(|(&entry, body)| {
        let text = format!("{body}\n{:?}", allocators.get(&entry));
        let sha1 = arch_common::image_sha1(text.as_bytes()).iter().map(|byte| format!("{byte:02x}")).collect();
        crate::EntryIdentity { entry: entry.into(), sha1 }
    }).collect()
}

/// Fails, before an index build, where `header` with the project's
/// annotations could not be written.
pub fn header_preflight(header: &super::Header, project: Option<&Project>) -> Result<(), String> {
    if project.is_some_and(|p| p.receipt_package.is_some()) {
        return Err(format!("Schema V{} cannot persist receipt-assisted analysis; use an original-body project for indexing", crate::CURRENT_SCHEMA_VERSION));
    }
    Index::header_fits(header, &annotations(project), 0)
}

/// Persist entry names as project assertions even when an ELF name is also present.
pub fn annotations(project: Option<&Project>) -> Annotations {
    let Some(project) = project else {
        return Annotations::default();
    };
    let mut annotations = project.annotations.clone();
    let named: BTreeSet<_> = annotations.functions.iter().map(|a| a.address).collect();
    annotations.functions.extend(
        project
            .entries
            .iter()
            .filter(|(at, _)| !named.contains(&(**at).into()))
            .map(|(&at, name)| FunctionAnnotation {
                address: at.into(),
                name: name.clone(),
            }),
    );
    annotations.functions.sort_unstable_by_key(|a| a.address);
    annotations
}

/// Optional architecture names. Neither callback contributes analysis facts.
#[derive(Clone, Copy)]
pub struct HardwareNames<'a> {
    pub label: &'a HardwareLookup<'a>,
    /// Resolve an exact register name to its absolute start address and byte width.
    pub resolve_register: &'a dyn Fn(&str) -> Option<(u64, u64)>,
}

/// An unconfigured destination may be resolved at publication. Once configured,
/// the pin is single-use across all clones, even when its write fails.
#[derive(Clone, Debug, Default)]
pub struct OutputPin(Option<Arc<Mutex<Option<PinnedOutput>>>>);

impl From<PinnedOutput> for OutputPin {
    fn from(pin: PinnedOutput) -> Self {
        Self(Some(Arc::new(Mutex::new(Some(pin)))))
    }
}

impl OutputPin {
    fn acquire(&self, path: &Path) -> Result<PinnedOutput, String> {
        match &self.0 {
            None => PinnedOutput::prepare(path, WritePolicy::Replace),
            Some(slot) => slot.lock().unwrap_or_else(PoisonError::into_inner).take()
                .ok_or_else(|| format!("{}: pinned output already consumed", path.display())),
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct IndexOptions {
    pub project: Option<PathBuf>,
    pub index_out: Option<PathBuf>,
    pub profile_out: Option<PathBuf>,
    pub pinned_index_out: OutputPin,
    pub pinned_profile_out: OutputPin,
    pub query_index: Option<PathBuf>,
    pub max_functions_explicit: bool,
    private_stack_values: bool,
    queries: Vec<(String, Option<String>)>,
    call_paths: Vec<(String, String)>,
    pub(crate) include_local: bool,
    pub(crate) witnesses: WitnessOptions,
    pub(crate) max_depth: Option<usize>,
    hops: Option<usize>,
    dep_direction: Option<&'static str>,
    dep_effect: Option<&'static str>,
    landmarks: Vec<String>,
    /// `--format json` with a query that supports structured output.
    json: bool,
    /// `--verbose` with `--function`/`--address`/`--symbol` text queries.
    verbose: bool,
    stats_top_globals: Option<usize>,
    /// `--index-reusable`: record what each component leaves behind.
    reusable: bool,
    /// `--reuse-index FILE`: an earlier build's records to replay.
    reuse_index: Option<PathBuf>,
    /// `--jobs N`: worker threads for an index build (0: available parallelism).
    jobs: Option<usize>,
}

/// The records a build writes and the earlier ones it may replay.
pub struct Reuse {
    /// The tool and global contracts the records hold under, when the build records any.
    pub fingerprint: Option<String>,
    /// The earlier build's records (`--reuse-index`).
    pub old: Option<ReplayInput>,
}

/// The archive is independent of discovery. Decode and validate it once, even
/// when a budget fallback retries the build or a leaf pass needs the same file.
#[derive(Debug)]
pub struct ReplayInput {
    path: PathBuf,
    file: File,
    isa: arch_common::Isa,
    abi: arch_common::target::AbiId,
    records: std::sync::OnceLock<Result<crate::ReuseTable, String>>,
}

impl ReplayInput {
    pub fn load(&self, jobs: usize) -> Result<&crate::ReuseTable, String> {
        self.records.get_or_init(|| {
            let file = &self.path;
            let index = Index::read_with_jobs(BufReader::new(&self.file), jobs)
                .map_err(|e| format!("{}: {e}", file.display()))?;
            // The archive reader validates each artifact in isolation. Check
            // its declared target before dropping the header and exposing SCCs.
            let source = &index.header.semantic_contract;
            if source.isa != self.isa.as_str() || source.abi != self.abi.as_str() {
                return Err(format!("{}: replay archive indexed for {}/{}, expected {}/{}",
                    file.display(), source.isa, source.abi, self.isa, self.abi));
            }
            index.reuse.ok_or_else(|| format!("{}: the index holds no reuse records (build it with --index-reusable or --replay)", file.display()))
        }).as_ref().map_err(Clone::clone)
    }
}

/// Microseconds in image admission, per-instruction lifting and linking/canonicalization.
/// The latter two are subsets of whole::RunProfile's discovery wall time, not extra stages.
#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct DriverTiming {
    pub load_us: u64,
    pub decode_us: u64,
    pub canonical_us: u64,
}

impl TryFrom<QueryRequest> for IndexOptions {
    type Error = String;

    fn try_from(request: QueryRequest) -> Result<Self, Self::Error> {
        let mut options = Self::default();
        let mut limit_flag = None;
        let check_selector = |flag: &str, value: &str| {
            service::query_value(flag, value)?;
            Ok::<_, String>(value.to_owned())
        };
        match request {
            QueryRequest::Stats { top_globals } => {
                options.queries.push(("--stats".into(), None));
                options.stats_top_globals = top_globals;
            }
            QueryRequest::Find { pattern } => {
                // Typed substring search intentionally treats leading `--` as a literal pattern.
                options.queries.push(("--find".into(), Some(pattern)));
            }
            QueryRequest::Function { selector, verbose } => {
                options.queries.push(("--function".into(), Some(check_selector("--function", &selector)?)));
                options.verbose = verbose;
            }
            QueryRequest::FieldDeps { selector, offset, direction, effect, hops } => {
                let selector = check_selector("--field-deps", &selector)?;
                options.witnesses.offset = offset.as_deref().map(service::query_offset).transpose()?;
                options.dep_direction = direction.as_deref().map(service::dep_direction).transpose()?;
                options.dep_effect = effect.as_deref().map(service::dep_effect).transpose()?;
                options.hops = hops;
                options.queries.push(("--field-deps".into(), Some(selector)));
            }
            QueryRequest::FieldAccesses { selector, offset, reads_only, writes_only } => {
                let selector = check_selector("--field-accesses", &selector)?;
                options.witnesses.offset = offset.as_deref().map(service::query_offset).transpose()?;
                options.witnesses.direction = service::access_direction(reads_only, writes_only)?;
                options.queries.push(("--field-accesses".into(), Some(selector)));
            }
            QueryRequest::FieldSearch { offset, width, reads_only, writes_only, evidence, limit, result_offset } => {
                options.witnesses.offset = Some(service::query_offset(&offset)?);
                options.witnesses.field_width = width.map(service::check_width).transpose()?;
                options.witnesses.direction = service::access_direction(reads_only, writes_only)?;
                if let Some(ev) = evidence.as_deref() {
                    options.witnesses.field_evidence = crate::query::FieldEvidence::parse(ev)?;
                }
                options.witnesses.result_limit = limit;
                options.witnesses.result_offset = result_offset;
                options.queries.push(("--field-search".into(), Some(offset)));
            }
            QueryRequest::Layout { selector } => {
                options.queries.push(("--layout".into(), Some(check_selector("--layout", &selector)?)));
            }
            QueryRequest::Touches { landmarks, hops } => {
                // A bound request has a tighter budget than the human CLI.
                if !(1..=MAX_TOUCH_LANDMARKS).contains(&landmarks.len()) || hops.is_some_and(|h| h > MAX_QUERY_HOPS) {
                    return Err(format!("expected 1..={MAX_TOUCH_LANDMARKS} landmarks and at most {MAX_QUERY_HOPS} hops"));
                }
                for landmark in &landmarks { service::touch_landmark(service::query_value("--touches", landmark)?)?; }
                let mut landmarks = landmarks.into_iter();
                options.queries.push(("--touches".into(), landmarks.next()));
                options.landmarks = landmarks.collect();
                options.hops = hops;
            }
            QueryRequest::Callers { selector, include_possible, witness_limit } => {
                options.queries.push(("--callers".into(), Some(check_selector("--callers", &selector)?)));
                options.witnesses.include_possible = include_possible;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::Callees { selector, include_local, include_possible, witness_limit } => {
                options.queries.push(("--callees".into(), Some(check_selector("--callees", &selector)?)));
                options.include_local = include_local;
                options.witnesses.include_possible = include_possible;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::CallSites { selector } => {
                options.queries.push(("--call-sites".into(), Some(check_selector("--call-sites", &selector)?)));
            }
            QueryRequest::CallPaths { from, to, max_depth, witness_limit } => {
                let from = check_selector("--call-paths", &from)?;
                let to = check_selector("--call-paths", &to)?;
                options.call_paths.push((from, to));
                options.queries.push(("--call-paths".into(), None));
                options.max_depth = max_depth;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::IndirectSites { selector, open_only, slot, vptr, limit, result_offset, witness_limit } => {
                if let Some(s) = &selector { service::query_value("--indirect-sites", s)?; }
                options.queries.push(("--indirect-sites".into(), selector));
                options.witnesses.open_only = open_only;
                options.witnesses.slot = slot.as_deref().map(|s| service::signed_displacement("--slot", s)).transpose()?;
                options.witnesses.vptr = vptr.as_deref().map(|v| service::signed_displacement("--vptr", v)).transpose()?;
                options.witnesses.result_limit = limit;
                options.witnesses.result_offset = result_offset;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::IndirectTables { selector, witness_limit } => {
                if let Some(s) = &selector { service::query_value("--indirect-tables", s)?; }
                options.queries.push(("--indirect-tables".into(), selector));
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::TableEntries { selector, limit, result_offset, witness_limit } => {
                options.queries.push(("--table-entries".into(), Some(check_selector("--table-entries", &selector)?)));
                options.witnesses.result_limit = limit;
                options.witnesses.result_offset = result_offset;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::OpenBreakdown { by_loss, witness_limit } => {
                options.queries.push(("--open-breakdown".into(), None));
                options.witnesses.by_loss = by_loss;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::WhoTouches { selector, reads_only, writes_only, offset, include_possible, selector_breakdown, witness_limit } => {
                options.queries.push(("--who-touches".into(), Some(check_selector("--who-touches", &selector)?)));
                options.witnesses.direction = service::access_direction(reads_only, writes_only)?;
                options.witnesses.offset = offset.as_deref().map(service::query_offset).transpose()?;
                options.witnesses.include_possible = include_possible;
                options.witnesses.selector_breakdown = selector_breakdown;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::GlobalStruct { selector, reads_only, writes_only, offset, include_possible, selector_breakdown, witness_limit } => {
                options.queries.push(("--global-struct".into(), Some(check_selector("--global-struct", &selector)?)));
                options.witnesses.direction = service::access_direction(reads_only, writes_only)?;
                options.witnesses.offset = offset.as_deref().map(service::query_offset).transpose()?;
                options.witnesses.include_possible = include_possible;
                options.witnesses.selector_breakdown = selector_breakdown;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::TopGlobals { count } => {
                options.queries.push(("--top-globals".into(), count.map(|c| c.to_string())));
            }
            QueryRequest::Address { selector } => {
                options.queries.push(("--address".into(), Some(check_selector("--address", &selector)?)));
            }
            QueryRequest::Symbol { selector } => {
                options.queries.push(("--symbol".into(), Some(check_selector("--symbol", &selector)?)));
            }
            QueryRequest::UnknownCauses => {
                options.queries.push(("--unknown-causes".into(), None));
            }
            QueryRequest::ExplainUnknown { selector, witness_limit } => {
                options.queries.push(("--explain-unknown".into(), Some(check_selector("--explain-unknown", &selector)?)));
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::TransitiveEffects { selector, max_depth, witness_limit } => {
                options.queries.push(("--transitive-effects".into(), Some(check_selector("--transitive-effects", &selector)?)));
                options.max_depth = max_depth;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::Failures { witness_limit } => {
                options.queries.push(("--failures".into(), None));
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::Xrefs { selector, exact_only, witness_limit } => {
                options.queries.push(("--xrefs".into(), Some(check_selector("--xrefs", &selector)?)));
                options.witnesses.exact_only = exact_only;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::RefsFrom { selector, preview, witness_limit } => {
                options.queries.push(("--refs-from".into(), Some(check_selector("--refs-from", &selector)?)));
                options.witnesses.preview = preview;
                options.witnesses.limit = witness_limit;
                limit_flag = witness_limit.map(|_| "--witness-limit");
            }
            QueryRequest::ListFunctions => {
                options.queries.push(("--list-functions".into(), None));
            }
        }
        options.validate_query_filters(limit_flag)?;
        Ok(options)
    }
}

/// Build controls independent of command-line parsing and query selection.
#[derive(Clone, Copy, Debug)]
pub struct BuildSettings {
    pub jobs: usize,
    pub sample_memory: bool,
    pub private_stack_values: bool,
}

impl BuildSettings {
    pub fn build_options<'a>(
        &self, frame: ir_analysis::frame::FrameContract, contracts: &mut Vec<String>,
    ) -> Result<crate::whole::BuildOptions<'a>, String> {
        if frame == ir_analysis::frame::FrameContract::AbiPrivateLocals {
            contracts.push(ir_analysis::frame::PROLOGUE_SPILL_CONTRACT.to_owned());
        }
        if self.private_stack_values {
            if frame != ir_analysis::frame::FrameContract::AbiPrivateLocals {
                return Err("--index-private-stack-values requires ABI-private frame isolation".into());
            }
            contracts.push(crate::whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned());
        }
        Ok(crate::whole::BuildOptions {
            frame_contract: frame, sample_memory: self.sample_memory, private_stack_values: self.private_stack_values,
            jobs: self.jobs,
            ..Default::default()
        })
    }

}

/// Record reusable SCCs on a cold build or read and validate an earlier archive.
#[derive(Clone, Debug, Default)]
pub enum Replay {
    #[default]
    Disabled,
    Record,
    From(PathBuf),
}

impl Replay {
    pub fn prepare(&self, header: &crate::Header) -> Result<Reuse, String> {
        prepare_reuse(header, match self {
            Self::Disabled => return Ok(Reuse {fingerprint: None, old: None}),
            Self::Record => None,
            Self::From(path) => Some(path.as_path()),
        })
    }
}

fn prepare_reuse(header: &crate::Header, previous: Option<&Path>) -> Result<Reuse, String> {
    let exe = std::env::current_exe().and_then(|exe| exe.canonicalize()).map_err(|e| format!("reuse fingerprint: {e}"))?;
    let meta = fs::metadata(&exe).map_err(|e| format!("{}: {e}", exe.display()))?;
    let modified = meta.modified().ok().and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok()).map(|time| time.as_nanos());
    #[cfg(unix)]
    let file = { use std::os::unix::fs::MetadataExt; (meta.dev(), meta.ino()) };
    #[cfg(not(unix))]
    let file = ();
    let semantic = &header.semantic_contract;
    // Keep native path bytes distinct even when both paths would render
    // with the same replacement characters. Hex is only the archive key.
    let digest = crate::session::sha256::serialized((
        "custom-ir-reuse-contract-v1",
        (exe.as_os_str().as_encoded_bytes(), meta.len(), modified, file),
        (&semantic.isa, &semantic.abi, semantic.execution_mode, semantic.view, semantic.placement,
            semantic.assumptions, semantic.admission.code_sha256, semantic.admission.split_views_sha256,
            semantic.assumptions.observation_descriptor()),
    ));
    let mut fingerprint = String::with_capacity(2 * digest.len());
    for byte in digest {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        fingerprint.push(char::from(HEX[usize::from(byte >> 4)]));
        fingerprint.push(char::from(HEX[usize::from(byte & 15)]));
    }
    // Bind the file before starting discovery, not on the reader thread.
    let old = previous.map(|path| {
        let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok::<_, String>(ReplayInput {
            path: path.to_owned(), file,
            isa: semantic.isa.parse()?, abi: semantic.abi.parse()?,
            records: std::sync::OnceLock::new(),
        })
    }).transpose()?;
    Ok(Reuse { fingerprint: Some(fingerprint), old })
}

/// V34 records, uncompressed or split into reproducible independent gzip members.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArchiveFormat { JsonLines, Gzip }

impl ArchiveFormat {
    pub fn for_path(path: &Path) -> Self {
        if path.extension().is_some_and(|ext| ext == "jsonl") { Self::JsonLines } else { Self::Gzip }
    }

    pub fn write(self, index: &Index, out: &mut impl Write, jobs: usize) -> Result<(), String> {
        match self {
            Self::JsonLines => index.write_with_jobs(out, jobs),
            Self::Gzip => {
                let mut members = GzipMembers::new(out, jobs);
                index.write_with_jobs(&mut members, jobs)?;
                members.finish()
            }
        }
    }
}

/// Census of fitted, published rows; compute before replacing the previous archive.
pub struct ProfileCensus {
    global_counts: super::globals::Counts,
    global_synthesis_us: u128,
}

impl ProfileCensus {
    pub fn measure(index: &Index, jobs: usize) -> Result<Self, String> {
        let start = Instant::now();
        let published = index.fitted_with_jobs(jobs);
        let layouts = super::globals::synthesize(&published)?;
        let global_counts = super::globals::counts(&layouts);
        Ok(Self { global_counts, global_synthesis_us: start.elapsed().as_micros() })
    }

    pub fn write(self, out: &mut impl Write, run: &RunProfile, driver: DriverTiming, serialization: std::time::Duration) -> Result<(), String> {
        #[derive(Serialize)]
        struct Profile<'a> {
            run: &'a RunProfile,
            driver: DriverTiming,
            serialization_us: u128,
            global_synthesis_us: u128,
            global_counts: super::globals::Counts,
        }

        serde_json::to_writer(out, &Profile { run, driver, serialization_us: serialization.as_micros(),
            global_counts: self.global_counts, global_synthesis_us: self.global_synthesis_us })
            .map_err(|e| e.to_string())
    }
}

impl IndexOptions {
    pub fn build_options<'a>(
        &self, frame: ir_analysis::frame::FrameContract, contracts: &mut Vec<String>,
    ) -> Result<crate::whole::BuildOptions<'a>, String> {
        BuildSettings { jobs: self.jobs(), sample_memory: self.profile_out.is_some(),
            private_stack_values: self.private_stack_values }.build_options(frame, contracts)
    }

    /// Worker threads the build uses: `--jobs`, 0 meaning one per available CPU.
    pub fn jobs(&self) -> usize {
        match self.jobs {
            None => 1,
            Some(0) => std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get),
            Some(n) => n,
        }
    }

    /// The fingerprint covers the executable and whole-build semantics.
    /// Image content and per-entry declarations, receipts, and linked
    /// summaries are checked by the SCC input digests, not invalidated globally.
    pub fn reuse(&self, header: &crate::Header) -> Result<Reuse, String> {
        if !self.reusable && self.reuse_index.is_none() {
            return Ok(Reuse { fingerprint: None, old: None });
        }
        prepare_reuse(header, self.reuse_index.as_deref())
    }

    /// Leave architecture-specific arguments intact, including non-UTF8 ROM paths.
    pub fn peel_os(
        args: impl IntoIterator<Item = OsString>,
    ) -> Result<(Self, Vec<OsString>), String> {
        Self::default().peel_impl(args, true)
    }

    fn peel_impl(
        self, args: impl IntoIterator<Item = OsString>, allow_live_report: bool,
    ) -> Result<(Self, Vec<OsString>), String> {
        let mut result = self;
        let mut rest = Vec::new();
        let mut build = false;
        let mut symbols = Vec::new();
        let mut limit_flag = None;
        let mut args = args.into_iter().peekable();
        while let Some(arg) = args.next() {
            let flag = arg.to_str().unwrap_or("");
            let mut value = || {
                args.next()
                    .filter(|v| service::is_query_value(&v.to_string_lossy()))
                    .ok_or_else(|| format!("{flag} requires a value"))
            };
            match flag {
                "--" => {
                    rest.push(arg);
                    rest.extend(args);
                    break;
                }
                "--index-all" => {
                    if std::mem::replace(&mut build, true) {
                        return Err("repeated --index-all".into());
                    }
                }
                "--index-private-stack-values" => {
                    if std::mem::replace(&mut result.private_stack_values, true) {
                        return Err("repeated --index-private-stack-values".into());
                    }
                }
                "--index-reusable" => {
                    if std::mem::replace(&mut result.reusable, true) {
                        return Err("repeated --index-reusable".into());
                    }
                }
                "--jobs" => {
                    let text = value()?;
                    let jobs = text.to_str().and_then(|text| text.parse::<usize>().ok())
                        .ok_or_else(|| format!("--jobs expects a nonnegative decimal thread count, not {text:?}"))?;
                    if result.jobs.replace(jobs).is_some() {
                        return Err("repeated --jobs".into());
                    }
                }
                "--project" | "--index-out" | "--profile-out" | "--query-index" | "--reuse-index" => {
                    let slot = match flag {
                        "--project" => &mut result.project,
                        "--index-out" => &mut result.index_out,
                        "--profile-out" => &mut result.profile_out,
                        "--reuse-index" => &mut result.reuse_index,
                        _ => &mut result.query_index,
                    };
                    if slot.replace(value()?.into()).is_some() {
                        return Err(format!("repeated {flag}"));
                    }
                }
                "--stats" | "--failures" | "--unknown-causes" | "--list-functions" | "--open-breakdown" =>
                    result.queries.push((flag.into(), None)),
                "--open-only" => result.witnesses.open_only = true,
                "--exact-only" => result.witnesses.exact_only = true,
                "--preview" => result.witnesses.preview = true,
                "--slot" => {
                    let slot = service::signed_displacement("--slot", value()?.to_str().unwrap_or_default())?;
                    if result.witnesses.slot.replace(slot).is_some() { return Err("repeated --slot".into()); }
                }
                "--vptr" => {
                    let vptr = service::signed_displacement("--vptr", value()?.to_str().unwrap_or_default())?;
                    if result.witnesses.vptr.replace(vptr).is_some() { return Err("repeated --vptr".into()); }
                }
                "--width" => {
                    let bits = value()?.to_str().and_then(|s| s.parse::<u16>().ok())
                        .ok_or("--width expects a positive bit width such as 8, 16, 32, or 64")?;
                    let width = service::check_width(bits)?;
                    if result.witnesses.field_width.replace(width).is_some() { return Err("repeated --width".into()); }
                }
                "--evidence" => {
                    let ev = crate::query::FieldEvidence::parse(value()?.to_str().unwrap_or_default())?;
                    result.witnesses.field_evidence = ev;
                }
                "--result-offset" => {
                    let ro = value()?.to_str().and_then(|s| s.parse::<usize>().ok())
                        .ok_or("--result-offset expects a nonnegative decimal offset")?;
                    if result.witnesses.result_offset.replace(ro).is_some() {
                        return Err("repeated --result-offset".into());
                    }
                }
                "--field-search" => {
                    let raw = value()?.into_string().map_err(|_| "--field-search requires UTF-8")?;
                    let offset = service::query_offset(&raw)?;
                    if result.witnesses.offset.replace(offset).is_some() {
                        return Err("repeated --field-search / --offset".into());
                    }
                    result.queries.push((flag.into(), Some(raw)));
                }
                "--table-entries" => {
                    let target = value()?.into_string().map_err(|_| "--table-entries requires UTF-8")?;
                    result.queries.push((flag.into(), Some(target)));
                }
                "--indirect-tables" | "--indirect-sites" => {
                    let selector = if args.peek().is_some_and(|next| !next.to_string_lossy().starts_with('-')) {
                        Some(args.next().expect("peeked selector").into_string().map_err(|_| format!("{flag} requires UTF-8"))?)
                    } else { None };
                    result.queries.push((flag.into(), selector));
                }
                "--call-paths" => {
                    let mut end = || value()?.into_string().map_err(|_| format!("{flag} requires UTF-8"));
                    let (from, to) = (end()?, end()?);
                    result.call_paths.push((from, to));
                    result.queries.push((flag.into(), None));
                }
                "--touches" => {
                    let landmark = value()?.into_string().map_err(|_| "--touches requires UTF-8")?;
                    service::touch_landmark(&landmark)?;
                    if result.queries.iter().any(|(q, _)| q == flag) { result.landmarks.push(landmark); }
                    else { result.queries.push((flag.into(), Some(landmark))); }
                }
                "--direction" => {
                    let direction = service::dep_direction(value()?.to_str().unwrap_or_default())?;
                    if result.dep_direction.replace(direction).is_some() { return Err("repeated --direction".into()); }
                }
                "--effect" => {
                    let effect = service::dep_effect(value()?.to_str().unwrap_or_default())?;
                    if result.dep_effect.replace(effect).is_some() { return Err("repeated --effect".into()); }
                }
                "--hops" => {
                    let hops = value()?.to_str().and_then(|s| s.parse().ok()).ok_or("--hops expects a nonnegative decimal depth")?;
                    if result.hops.replace(hops).is_some() { return Err("repeated --hops".into()); }
                }
                "--max-depth" => {
                    let depth = value()?.to_str().and_then(|s| s.parse().ok())
                        .ok_or("--max-depth expects a nonnegative decimal call depth")?;
                    if result.max_depth.replace(depth).is_some() {
                        return Err(format!("repeated {flag}"));
                    }
                }
                "--symbol" => {
                    let name = value()?;
                    symbols.push((rest.len(), result.queries.len()));
                    rest.extend([arg, name]);
                }
                "--top-globals" => {
                    let count = if args.peek().is_some_and(|next| !next.to_string_lossy().starts_with('-')) {
                        Some(args.next().expect("peeked limit").into_string().map_err(|_| "--top-globals requires a decimal limit")?)
                    } else { None };
                    result.queries.push((flag.into(), count));
                }
                "--who-touches" | "--global-struct" | "--callers" | "--callees"
                | "--field-accesses" | "--field-writers" | "--field-deps" | "--layout"
                | "--find" | "--function" | "--address" | "--transitive-effects" | "--explain-unknown"
                | "--xrefs" | "--refs-from" | "--call-sites" => {
                    let query = value()?
                        .into_string()
                        .map_err(|_| format!("{flag} requires UTF-8"))?;
                    let flag = if flag == "--field-writers" {
                        if result.witnesses.direction != Direction::Any {
                            return Err("--field-writers already specifies --writes-only".into());
                        }
                        result.witnesses.direction = Direction::Writes;
                        "--field-accesses"
                    } else { flag };
                    result.queries.push((flag.into(), Some(query)));
                }
                "--include-local" => {
                    if std::mem::replace(&mut result.include_local, true) {
                        return Err("repeated --include-local".into());
                    }
                }
                "--all-witnesses" | "--include-possible" | "--selector-breakdown" | "--by-loss" => {
                    let slot = match flag {
                        "--all-witnesses" => &mut result.witnesses.all,
                        "--include-possible" => &mut result.witnesses.include_possible,
                        "--by-loss" => &mut result.witnesses.by_loss,
                        _ => &mut result.witnesses.selector_breakdown,
                    };
                    if std::mem::replace(slot, true) {
                        return Err(format!("repeated {flag}"));
                    }
                }
                "--reads-only" | "--writes-only" => {
                    let direction = if flag == "--reads-only" { Direction::Reads } else { Direction::Writes };
                    if result.witnesses.direction == direction {
                        return Err(format!("repeated {flag}"));
                    }
                    let previous = result.witnesses.direction;
                    result.witnesses.direction = service::access_direction(
                        direction == Direction::Reads || previous == Direction::Reads,
                        direction == Direction::Writes || previous == Direction::Writes,
                    )?;
                }
                "--limit" => {
                    let parsed = value()?.to_str().and_then(|s| s.parse().ok())
                        .ok_or("--limit expects a nonnegative decimal limit")?;
                    if result.witnesses.result_limit.replace(parsed).is_some() {
                        return Err("repeated --limit".into());
                    }
                }
                "--witness-limit" => {
                    let parsed = value()?.to_str().and_then(|s| s.parse().ok())
                        .ok_or("--witness-limit expects a nonnegative decimal limit")?;
                    if result.witnesses.limit.replace(parsed).is_some() {
                        return Err("repeated --witness-limit".into());
                    }
                    limit_flag = Some("--witness-limit");
                }
                "--offset" => {
                    let offset = service::query_offset(value()?.to_str().unwrap_or_default())?;
                    if result.witnesses.offset.replace(offset).is_some() {
                        return Err(format!("repeated {flag}"));
                    }
                }
                _ => {
                    result.max_functions_explicit |= flag == "--max-functions";
                    rest.push(arg);
                }
            }
        }
        // A live root-only listing uses the snapshot for presentation, not as the command source.
        if allow_live_report && result.queries.is_empty() && rest.iter().any(|arg| arg == "--root-only")
            && rest.iter().any(|arg| matches!(arg.to_str(), Some("--real" | "--rom" | "--n64" | "--fixture" | "--elf" | "--pe")))
            && let Some(path) = result.query_index.take()
        {
            rest.extend([OsString::from("--index"), path.into_os_string()]);
        }
        if result.query_index.is_some() {
            for (at, query) in symbols.into_iter().rev() {
                let name = rest.remove(at + 1).into_string().map_err(|_| "--symbol requires UTF-8")?;
                rest.remove(at);
                result.queries.insert(query, ("--symbol".into(), Some(name)));
            }
            if let Some(at) = rest.iter().position(|arg| arg == "--verbose")
                && !result.queries.is_empty()
                && result.queries.iter().all(|(q, _)| matches!(q.as_str(), "--function" | "--address" | "--symbol"))
            {
                if rest[at + 1..].iter().any(|arg| arg == "--verbose") {
                    return Err("repeated --verbose".into());
                }
                result.verbose = true;
                rest.remove(at);
            }
            // An index query has one display option of its own: the format.
            if let Some(at) = rest.iter().position(|arg| arg == "--format") {
                if rest[at + 1..].iter().any(|arg| arg == "--format") {
                    return Err("repeated --format".into());
                }
                let format = rest.get(at + 1).and_then(|value| value.to_str()).ok_or("--format requires text or json")?;
                result.json = match format {
                    "json" => true,
                    "text" => false,
                    other => return Err(format!("--format {other}: an index query prints text or json")),
                };
                rest.drain(at..at + 2);
                if result.json && result.verbose {
                    return Err("--verbose applies only to text output".into());
                }
                result.validate_json()?;
                // A stats report with a ranking is one JSON document. Text keeps
                // the original query order and the certified standalone census.
                if result.json && result.queries.iter().any(|(q, _)| q == "--stats")
                    && let Some(i) = result.queries.iter().position(|(q, _)| q == "--top-globals")
                {
                    result.stats_top_globals = Some(crate::query::top_count(result.queries.remove(i).1.as_deref())?);
                    if result.queries.iter().any(|(q, _)| q == "--top-globals") {
                        return Err("JSON --stats accepts only one --top-globals ranking".into());
                    }
                }
            }
            let indexing = [
                (build, "--index-all"), (result.index_out.is_some(), "--index-out"),
                (result.private_stack_values, "--index-private-stack-values"), (result.profile_out.is_some(), "--profile-out"),
                (result.reusable, "--index-reusable"), (result.reuse_index.is_some(), "--reuse-index"), (result.jobs.is_some(), "--jobs"),
            ];
            if let Some(other) = indexing.into_iter().find_map(|(set, option)| set.then_some(option))
                .or_else(|| rest.first().map(|arg| arg.to_str().unwrap_or("a non-UTF-8 argument")))
            {
                if other == "--max-results" {
                    return Err(format!("--max-results is an audit option; {}", result.limit_hint()));
                }
                if matches!(other, "--index-all" | "--index-out" | "--index-private-stack-values" | "--profile-out"
                    | "--index-reusable" | "--reuse-index" | "--jobs" | "--real" | "--rom" | "--fixture" | "--elf" | "--pe"
                    | "--n64" | "--hardware" | "--checkout" | "--base" | "--entry" | "--arm" | "--thumb"
                    | "--dossier" | "--emit-ir" | "--export-ir" | "--include-initial-data" | "--index" | "--index-exports"
                    | "--index-sat-indirect" | "--index-seed-parameter-tables" | "--index-import-callbacks" | "--link" | "--max-functions"
                    | "--assume-aligned-loads" | "--assume-default-mxcsr" | "--immutable-boot-payload"
                    | "--mem2reg" | "--pseudo-strict" | "--root-only" | "--slice" | "--slice-from" | "--slice-only" | "--slice-to"
                    | "--smt-prune" | "--specialize" | "--summary-only" | "--verbose" | "--view"
                    | "--overlay" | "--trace" | "--allow-sha1-mismatch")
                {
                    return Err(format!("an index query reads a stored snapshot and takes no lifting, indexing or display option ({other})"));
                }
                return Err(if other.starts_with('-') { format!("unknown option {other}") }
                    else { format!("unexpected argument {other} to index query") });
            }
        }
        if build != result.index_out.is_some() {
            return Err("--index-all and --index-out FILE must be specified together".into());
        }
        if !build && result.private_stack_values {
            return Err("--index-private-stack-values requires --index-all".into());
        }
        if !build && result.profile_out.is_some() {
            return Err("--profile-out requires --index-all".into());
        }
        if !build && (result.reusable || result.reuse_index.is_some()) {
            return Err("--index-reusable and --reuse-index require --index-all".into());
        }
        if !build && result.jobs.is_some() {
            return Err("--jobs requires --index-all".into());
        }
        if result.query_index.is_none() && !result.queries.is_empty() {
            // `--function` is the query most often meant as a selector of what to lift.
            let hint = result.queries.iter().find(|(flag, _)| flag == "--function").and_then(|(_, name)| name.as_deref())
                .map(|name| format!(": --function reads one stored row (--query-index FILE --function {name}, \
                    or `custom-ir query FILE --function {name}`); to lift and inspect a function now, \
                    select it with --symbol {name} (or --entry HEX)"))
                .unwrap_or_default();
            return Err(format!("index queries require --query-index FILE{hint}"));
        }
        if result.queries.iter().any(|(f, _)| f == "--open-breakdown")
            && let Some(parsed) = result.witnesses.result_limit.take()
        {
            if result.witnesses.limit.replace(parsed).is_some() {
                return Err("--limit and --witness-limit specify the same cap; choose one".into());
            }
            limit_flag = Some("--limit");
        }
        result.validate_query_filters(limit_flag)?;
        Ok((result, rest))
    }

    pub(crate) fn supports_json(&self) -> bool {
        !self.verbose && !self.queries.is_empty() && self.queries.iter().all(|(flag, _)| supports_json(flag, self.witnesses))
    }

    fn validate_json(&self) -> Result<(), String> {
        if self.json && !self.supports_json() {
            return Err(crate::query::json_requirement());
        }
        Ok(())
    }

    pub(crate) fn validate_query_filters(&self, limit_flag: Option<&str>) -> Result<(), String> {
        let has = |option| self.queries.iter().any(|(flag, _)| flag == option);
        if self.include_local && !has("--callees") {
            return Err("--include-local requires --callees".into());
        }
        let globals = has("--who-touches") || has("--global-struct");
        if self.witnesses.open_only && !has("--indirect-sites") { return Err("--open-only requires --indirect-sites".into()); }
        if self.witnesses.exact_only && !has("--xrefs") { return Err("--exact-only requires --xrefs".into()); }
        if self.witnesses.preview && !has("--refs-from") { return Err("--preview requires --refs-from".into()); }
        if (self.witnesses.slot.is_some() || self.witnesses.vptr.is_some()) && !has("--indirect-sites") {
            return Err("--slot and --vptr require --indirect-sites".into());
        }
        let field_search = has("--field-search");
        if (self.witnesses.field_width.is_some() || self.witnesses.field_evidence != crate::query::FieldEvidence::All) && !field_search {
            return Err("--width and --evidence require --field-search".into());
        }
        let paged = has("--indirect-sites") || has("--table-entries") || field_search;
        if self.witnesses.result_offset.is_some() && !paged {
            return Err("--result-offset requires --indirect-sites, --table-entries, or --field-search".into());
        }
        if self.witnesses.result_limit.is_some() && !paged {
            return Err(format!(
                "--limit requires --open-breakdown, --indirect-sites, --table-entries, or --field-search; {}",
                self.limit_hint()
            ));
        }
        if self.max_depth.is_some() && !(has("--transitive-effects") || has("--call-paths")) {
            return Err("--max-depth requires --transitive-effects or --call-paths".into());
        }
        let deps = has("--field-deps");
        if !deps && (self.dep_direction.is_some() || self.dep_effect.is_some()) {
            return Err("--direction and --effect require --field-deps".into());
        }
        if deps && self.hops.is_some_and(|h| h > MAX_QUERY_HOPS) {
            return Err(format!("--field-deps supports at most {MAX_QUERY_HOPS} hops"));
        }
        if !deps && self.hops.is_some() && !has("--touches") {
            return Err("--hops requires --touches or --field-deps".into());
        }
        if !has("--open-breakdown") {
            if self.witnesses.by_loss { return Err("--by-loss requires --open-breakdown".into()); }
            if self.witnesses.result_limit.is_some() && !paged {
                return Err(format!("--limit requires --open-breakdown, --indirect-sites, --table-entries, or --field-search; {}", self.limit_hint()));
            }
        }
        if !globals && (self.witnesses.include_possible || self.witnesses.selector_breakdown
            || !has("--field-accesses") && !field_search && (self.witnesses.direction != Direction::Any || !deps && self.witnesses.offset.is_some())) {
            return Err("witness filters require --who-touches or --global-struct; direction and offset also support --field-accesses and --field-search".into());
        }
        if self.witnesses.all && let Some(flag) = limit_flag {
            return Err(format!("--all-witnesses and {flag} are mutually exclusive"));
        }
        if let Some(flag) = limit_flag.or(self.witnesses.all.then_some("--all-witnesses"))
            && !self.queries.iter().any(|(q, _)| crate::query::supports_witness_limit(q))
        {
            return Err(format!("{flag} requires a witness query ({}); {}",
                crate::query::WITNESS_QUERIES.join(", "), self.limit_hint()));
        }
        Ok(())
    }

    fn limit_hint(&self) -> &'static str {
        if self.queries.iter().any(|(q, _)| crate::query::supports_witness_limit(q)) {
            "use --witness-limit N or --all-witnesses"
        } else if self.queries.iter().any(|(q, _)| matches!(q.as_str(), "--stats" | "--top-globals")) {
            "use --top-globals N to limit ranked objects"
        } else {
            "this query has no result limit"
        }
    }

    pub fn peel(args: impl IntoIterator<Item = String>) -> Result<(Self, Vec<String>), String> {
        let (opts, rest) = Self::peel_os(args.into_iter().map(OsString::from))?;
        Ok((
            opts,
            rest.into_iter()
                .map(|arg| arg.into_string().expect("original UTF-8 argument"))
                .collect(),
        ))
    }

    /// Parse only offline queries. A live report must use an inspection command.
    pub fn peel_query(source: &str, flags: impl IntoIterator<Item = String>) -> Result<Self, String> {
        let args = [OsString::from("--query-index"), source.into()].into_iter().chain(flags.into_iter().map(OsString::from));
        let (options, rest) = Self::default().peel_impl(args, false)?;
        if let Some(first) = rest.first() {
            return Err(format!("unexpected argument {first:?} to index query"));
        }
        Ok(options)
    }

    pub fn run_query(&self, out: &mut impl Write) -> Result<bool, String> {
        self.run_query_with_names(out, |_| None)
    }

    /// Choose an optional label adapter from the ISA recorded in the snapshot.
    pub fn run_query_with_names<'a>(
        &self,
        out: &mut impl Write,
        names_for_isa: impl FnOnce(&str) -> Option<HardwareNames<'a>>,
    ) -> Result<bool, String> {
        let Some(file) = &self.query_index else {
            return Ok(false);
        };
        let reader = BufReader::new(File::open(file).map_err(|e| format!("{}: {e}", file.display()))?);
        let index = Index::read(reader)?;
        let project = self.project.as_deref().map(|dir| {
            let contract = &index.header.semantic_contract;
            Project::load_with(dir, |manifest| {
                manifest.check_image(&contract.sha1, &contract.isa, &contract.abi)?;
                manifest.check_placement(contract.placement.load_base())?;
                Ok(ir_analysis::project::ReceiptAccess::Ignore)
            })
        }).transpose()?;
        let hardware = names_for_isa(&index.header.semantic_contract.isa);
        if self.queries.is_empty() {
            index.query_with_project("--stats", None, &mut *out, project.as_ref())?;
        }
        let mut call_paths = self.call_paths.iter().map(|(from, to)| (from.as_str(), to.as_str()));
        let base = self.query_options();
        for (flag, value) in &self.queries {
            let options = if flag == "--call-paths" {
                QueryOptions { call_paths: call_paths.next(), ..base }
            } else { base };
            index.query_with_options(flag, value.as_deref(), &mut *out, project.as_ref(), hardware, options)?;
        }
        Ok(true)
    }

    /// Run parsed index queries in an existing session without reopening the archive.
    pub fn run_session_query(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
    ) -> Result<(), String> {
        self.run_session_query_with_image(session, out, hardware, None)
    }

    /// As [`Self::run_session_query`], with an optional reader for `--global-struct`.
    pub fn run_session_query_with_image(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
        image: Option<&crate::display::ImageReader<'_>>,
    ) -> Result<(), String> {
        self.run_session_query_with_overlay(session, out, hardware, image, None)
    }

    /// Run queries with image-checked presentation metadata, never proof premises.
    pub fn run_session_query_with_overlay(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
        image: Option<&crate::display::ImageReader<'_>>, overlay: Option<&crate::overlay::Overlay>,
    ) -> Result<(), String> {
        self.run_session_query_with_trace(session, out, hardware, image, overlay, None)
    }

    /// Optional trace is display-only, and independently bound to this index.
    pub fn run_session_query_with_trace(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
        image: Option<&crate::display::ImageReader<'_>>, overlay: Option<&crate::overlay::Overlay>,
        trace: Option<&crate::trace::Trace>,
    ) -> Result<(), String> {
        let project = self.project.as_deref().map(|dir| {
            let contract = &session.header().semantic_contract;
            Project::load_with(dir, |manifest| {
                manifest.check_image(&contract.sha1, &contract.isa, &contract.abi)?;
                manifest.check_placement(contract.placement.load_base())?;
                Ok(ir_analysis::project::ReceiptAccess::Ignore)
            })
        }).transpose()?;
        self.run_bound_query(session, out, hardware, image, overlay, trace, project.as_ref())
    }

    /// Run with resources already bound by the caller. The session checks
    /// the project's image, ABI and placement before resolving any names.
    #[allow(clippy::too_many_arguments)]
    pub fn run_bound_query(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
        image: Option<&crate::display::ImageReader<'_>>, overlay: Option<&crate::overlay::Overlay>,
        trace: Option<&crate::trace::Trace>, project: Option<&Project>,
    ) -> Result<(), String> {
        self.run_bound_query_with_xrefs(session, out, hardware, image, overlay, trace, project, None, None)
    }

    /// Per-query `--xrefs` enrichment hook invoked inside the query dispatch loop
    /// so multi-query invocations never concatenate multiple JSON documents into one buffer.
    #[allow(clippy::too_many_arguments)]
    pub fn run_bound_query_with_xrefs(
        &self, session: &mut WorkspaceSession, out: &mut impl Write, hardware: Option<HardwareNames<'_>>,
        image: Option<&crate::display::ImageReader<'_>>, overlay: Option<&crate::overlay::Overlay>,
        trace: Option<&crate::trace::Trace>, project: Option<&Project>,
        mut enrich_xref: Option<&mut XrefEnricher<'_>>,
        slot_probe: Option<&crate::query::ImageWordProbe<'_>>,
    ) -> Result<(), String> {
        if let Some(trace) = trace { trace.check_query_header(session.header()).map_err(|error| error.to_string())?; }
        if image.is_some()
            && !self.queries.iter().any(|(flag, _)| {
                matches!(flag.as_str(), "--global-struct" | "--who-touches" | "--xrefs" | "--refs-from" | "--indirect-tables")
            })
        {
            return Err("guest image flags require --global-struct, --who-touches, --xrefs, --refs-from, --indirect-tables, or --literals".into());
        }
        if self.queries.is_empty() {
            return session.query_with_options("--stats", None, out, project, hardware, self.query_options());
        }
        let mut call_paths = self.call_paths.iter().map(|(from, to)| (from.as_str(), to.as_str()));
        let base = QueryOptions { image, slot_probe, overlay, trace, ..self.query_options() };
        let mut cached_join: Option<crate::LiteralJoinIndex> = None;
        for (flag, value) in &self.queries {
            let options = if flag == "--call-paths" {
                QueryOptions { call_paths: call_paths.next(), ..base }
            } else { base };
            if flag == "--xrefs"
                && let Some(val) = value.as_deref()
                && let Some(enrich) = enrich_xref.as_deref_mut()
            {
                let mut buf = Vec::new();
                session.query_with_options(flag, Some(val), &mut buf, project, hardware, options)?;
                let (target_addr, target_pc) = session.resolve_xref_target(val, overlay, project, hardware)?;
                let join = match &cached_join {
                    Some(existing) => existing,
                    None => cached_join.insert(session.literal_join_index()?),
                };
                enrich(join, target_addr, target_pc, buf, self.json, self.witness_cap(5), out)?;
            } else {
                session.query_with_options(flag, value.as_deref(), &mut *out, project, hardware, options)?;
            }
        }
        Ok(())
    }

    pub fn field_search_arg(&self) -> Option<&str> {
        self.queries.iter().find(|(flag, _)| flag == "--field-search").and_then(|(_, arg)| arg.as_deref())
    }

    pub fn query_count(&self) -> usize {
        self.queries.len()
    }

    pub fn primary_query(&self) -> Option<(&str, Option<&str>)> {
        self.queries.first().map(|(flag, arg)| (flag.as_str(), arg.as_deref()))
    }

    pub fn field_search_filters(&self, raw_offset: &str) -> Result<(i128, Option<u16>, bool, bool), String> {
        let offset = match self.witnesses.offset {
            Some(off) => off,
            None => crate::query::service::query_offset(raw_offset)?,
        };
        let (reads_only, writes_only) = match self.witnesses.direction {
            crate::query::Direction::Any => (false, false),
            crate::query::Direction::Reads => (true, false),
            crate::query::Direction::Writes => (false, true),
        };
        Ok((offset, self.witnesses.field_width, reads_only, writes_only))
    }

    pub fn is_json(&self) -> bool { self.json }

    pub fn witness_cap(&self, default: usize) -> usize { self.witnesses.cap(default) }

    pub(crate) fn query_options(&self) -> QueryOptions<'_> {
        QueryOptions { witnesses: self.witnesses, include_local: self.include_local, max_depth: self.max_depth,
            hops: self.hops, dep_direction: self.dep_direction, dep_effect: self.dep_effect, landmarks: &self.landmarks,
            json: self.json, verbose: self.verbose, stats_top_globals: self.stats_top_globals,
            call_paths: self.call_paths.first().map(|(from, to)| (from.as_str(), to.as_str())),
            ..Default::default() }
    }

    pub fn publish(
        &self,
        index: &Index,
        profile: &RunProfile,
        timing: DriverTiming,
        out: &mut impl Write,
    ) -> Result<(), String> {
        let (mut wrote_index, mut wrote_profile) = (false, false);
        self.publish_tracking(index, profile, timing, out, &mut wrote_index, &mut wrote_profile)
    }

    /// Same as [`Self::publish`], recording each output file immediately after
    /// its atomic write succeeds so callers can clean up partial stage writes
    /// without removing pre-existing files on a `CreateNew` collision.
    pub fn publish_tracking(
        &self,
        index: &Index,
        profile: &RunProfile,
        timing: DriverTiming,
        out: &mut impl Write,
        wrote_index: &mut bool,
        wrote_profile: &mut bool,
    ) -> Result<(), String> {
        let path = self
            .index_out
            .as_deref()
            .ok_or("missing index destination")?;
        if let Some(other) = self.profile_out.as_deref()
            && ir_core::io::paths_alias(other, path)
        {
            return Err("profile and index must have different output paths".into());
        }
        // Measure the full cross-image merge separately from the SCC-local
        // shape projection. Persist site evidence once rather than duplicating
        // potentially huge field memberships in both layouts and functions.
        // The census counts the rows as published, after record fitting.
        let jobs = self.jobs();
        // Claim both destinations before publishing either: a consumed profile
        // pin must not let a second attempt replace the index first.
        let pin = self.pinned_index_out.acquire(path)?;
        let profile_output = if let Some(file) = &self.profile_out {
            Some((self.pinned_profile_out.acquire(file)?, ProfileCensus::measure(index, jobs)?))
        } else {
            None
        };
        let start = Instant::now();
        let written_bytes = pin.write_atomic_with_len(|out| ArchiveFormat::for_path(path).write(index, out, jobs))?;
        *wrote_index = true;
        let serialization = start.elapsed();
        let serialization_us = serialization.as_micros();
        if let Some((pin, census)) = profile_output {
            pin.write_atomic_with(|out| census.write(out, profile, timing, serialization))?;
            *wrote_profile = true;
        }
        writeln!(
            out,
            "{}: {} function records; {} bytes; index write {} us",
            path.display(),
            index.functions.len(),
            written_bytes,
            serialization_us
        )
        .map_err(|e| e.to_string())
    }
}

pub(crate) fn parse_offset(text: &str) -> Option<i128> {
    let (sign, value) = match text.as_bytes().first()? {
        b'+' => (1, &text[1..]),
        b'-' => (-1, &text[1..]),
        _ => return None,
    };
    let digits = value.strip_prefix("0x").or_else(|| value.strip_prefix("0X"))?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_hexdigit()) {
        return None;
    }
    Some(sign * i128::from(u64::from_str_radix(digits, 16).ok()?))
}

#[cfg(test)]
mod tests {
    use std::io::{Read, Write};

    #[test]
    fn cloned_output_pins_never_fall_back_to_replace() -> Result<(), Box<dyn std::error::Error>> {
        use super::{DriverTiming, Index, IndexOptions, PinnedOutput, RunProfile, WritePolicy, fs};
        let mut index = Index::default();
        index.header.semantic_contract = crate::SemanticContract::new(&"0".repeat(40), "gba", "aapcs",
            crate::ImagePlacement::Cartridge { load_base: 0 });
        let run = RunProfile::default();
        for pin_profile in [false, true] {
            let dir = tempfile::tempdir()?;
            let path = dir.path().join("archive");
            let profile = dir.path().join("profile");
            let mut options = IndexOptions { index_out: Some(path.clone()), profile_out: Some(profile.clone()), ..Default::default() };
            if pin_profile {
                options.pinned_profile_out = PinnedOutput::prepare(&profile, WritePolicy::CreateNew)?.into();
            } else {
                options.pinned_index_out = PinnedOutput::prepare(&path, WritePolicy::CreateNew)?.into();
            }
            let other = options.clone();
            options.publish(&index, &run, DriverTiming::default(), &mut std::io::sink())?;
            fs::write(&path, b"preserve index")?;
            fs::write(&profile, b"preserve profile")?;
            let (mut wrote_index, mut wrote_profile) = (false, false);
            let err = other.publish_tracking(&index, &run, DriverTiming::default(), &mut std::io::sink(),
                &mut wrote_index, &mut wrote_profile).expect_err("pin consumed");
            assert!(err.contains("already consumed"), "{err}");
            assert!(!wrote_index && !wrote_profile);
            assert_eq!(fs::read(path)?, b"preserve index");
            assert_eq!(fs::read(profile)?, b"preserve profile");
        }
        Ok(())
    }

    #[test]
    fn failed_create_new_does_not_authorize_a_second_write() -> Result<(), Box<dyn std::error::Error>> {
        use super::{Index, IndexOptions, PinnedOutput, WritePolicy, fs};
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("archive");
        let options = IndexOptions {
            pinned_index_out: PinnedOutput::prepare(&path, WritePolicy::CreateNew)?.into(),
            index_out: Some(path.clone()),
            ..Default::default()
        };
        let mut index = Index::default();
        index.header.semantic_contract = crate::SemanticContract::new(&"0".repeat(40), "gba", "aapcs",
            crate::ImagePlacement::Cartridge { load_base: 0 });
        index.write(std::io::sink())?;
        fs::write(&path, b"collision")?;
        let publish = || options.publish(&index, &Default::default(), Default::default(), &mut std::io::sink());
        let err = publish().expect_err("CreateNew must reject the existing archive");
        let exists = std::io::Error::from(std::io::ErrorKind::AlreadyExists);
        assert_eq!(err, format!("{}: {exists}", path.display()));
        assert!(publish().is_err_and(|e| e.contains("already consumed")));
        assert_eq!(fs::read(path)?, b"collision");
        Ok(())
    }

    #[test]
    fn symbol_alias_keeps_query_order_without_consuming_the_lifting_selector() -> Result<(), String> {
        use super::IndexOptions;
        let args = ["--symbol", "entry", "--stats", "--query-index", "stored.index", "--symbol", "second"];
        let (options, rest) = IndexOptions::peel_os(args.map(Into::into))?;
        assert!(rest.is_empty());
        assert_eq!(options.queries, [("--symbol".into(), Some("entry".into())), ("--stats".into(), None),
            ("--symbol".into(), Some("second".into()))]);
        let (options, rest) = IndexOptions::peel_os(["--symbol", "entry"].map(Into::into))?;
        assert!(options.queries.is_empty());
        assert_eq!(rest, ["--symbol", "entry"]);
        Ok(())
    }

    fn members(data: &[u8], jobs: usize, piece: usize) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        let mut members = super::GzipMembers::new(&mut out, jobs);
        for part in data.chunks(piece.max(1)) {
            members.write_all(part).map_err(|e| e.to_string())?;
        }
        members.finish()?;
        Ok(out)
    }

    /// Several members, whatever the thread count and however the stream is
    /// cut into writes, read back whole by the index reader's decoder.
    #[test]
    fn gzip_members_are_thread_independent_and_read_whole() -> Result<(), String> {
        let data: Vec<u8> = (0..super::GZIP_MEMBER_BYTES * 5 + 12345).map(|i| (i % 251) as u8 ^ (i / 4093) as u8).collect();
        let one = members(&data, 1, 1 << 20)?;
        assert_eq!(members(&data, 4, 3 << 19)?, one);
        assert_eq!(members(&data, 2, data.len())?, one);
        let mut back = Vec::new();
        flate2::bufread::MultiGzDecoder::new(one.as_slice()).read_to_end(&mut back).map_err(|e| e.to_string())?;
        assert!(back == data, "round trip of {} bytes", data.len());
        // One write longer than a batch is taken one batch at a time.
        let mut out = Vec::new();
        let mut batch = super::GzipMembers::new(&mut out, 2);
        assert_eq!(batch.write(&data).map_err(|e| e.to_string())?, 2 * super::GZIP_MEMBER_BYTES);
        assert!(batch.pending.is_empty());
        batch.write_all(&data[2 * super::GZIP_MEMBER_BYTES..]).map_err(|e| e.to_string())?;
        assert!(batch.pending.len() < 2 * super::GZIP_MEMBER_BYTES);
        batch.finish()?;
        assert!(out == one);
        let empty = members(&[], 4, 1)?;
        assert!(!empty.is_empty());
        back.clear();
        flate2::bufread::MultiGzDecoder::new(empty.as_slice()).read_to_end(&mut back).map_err(|e| e.to_string())?;
        assert!(back.is_empty());
        Ok(())
    }

    #[test]
    fn reuse_fingerprint_only_tracks_global_semantics() -> Result<(), String> {
        use crate::{EntryIdentity, Header, ImagePlacement, MxcsrAssumption, Pc, SemanticContract};
        let options = super::IndexOptions { reusable: true, ..Default::default() };
        let mut header = Header {
            semantic_contract: SemanticContract::new(&"0".repeat(40), "gba", "aapcs", ImagePlacement::Cartridge { load_base: 0 }),
            contracts: vec!["display description".into()],
        };
        let plain = options.reuse(&header)?.fingerprint;
        assert!(plain.as_ref().is_some_and(|key| key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit())));
        header.contracts = vec!["reworded".into()];
        header.semantic_contract.proved.push(EntryIdentity { entry: Pc(0, 0x100), sha1: "1".repeat(40) });
        assert_eq!(options.reuse(&header)?.fingerprint, plain);
        header.semantic_contract.assumptions.assume_default_mxcsr = MxcsrAssumption::DefaultControlsAtOpSites;
        assert_ne!(options.reuse(&header)?.fingerprint, plain);
        Ok(())
    }
}
