//! A retained workspace for repeated queries over an archival index.
use std::{fs::File, io::{BufReader, Write}, path::Path};

use ir_analysis::project::Project;

use crate::{Header, Index, driver::HardwareNames, query::{QueryOptions, WitnessOptions, supports_json, supports_witness_limit,
    workspace::Selectors}, scorecard::Scorecard};

pub(crate) mod sha256;
mod snapshot;

#[cfg(test)]
mod tests;
use snapshot::Snapshot;

/// Presentation controls for an already opened index. They do not add proof premises.
#[derive(Clone, Copy, Default)]
pub struct QueryPresentation<'a> {
    pub hardware: Option<HardwareNames<'a>>,
    pub json: bool,
    pub project: Option<&'a Project>,
    pub overlay: Option<&'a crate::overlay::Overlay>,
    pub trace: Option<&'a crate::trace::Trace>,
    pub image: Option<&'a crate::display::ImageReader<'a>>,
    pub slot_probe: Option<&'a crate::query::ImageWordProbe<'a>>,
    /// `None` uses the query default, `Some(0)` omits examples, and
    /// `Some(usize::MAX)` requests every witness.
    pub witness_limit: Option<usize>,
    pub by_loss: bool,
}

/// One validated source index. Targeted requests use its compact function
/// directory; a seekable session reads and retains only the bodies it uses.
/// Whole-index requests load the archive once, on demand.
///
/// Treat the input files as immutable during the session. A session binds to
/// the file handles it opens, not to subsequent replacements of their paths.
pub struct WorkspaceSession {
    backing: Backing,
    atlas: Option<Box<crate::query::objects::Atlas>>,
    dependencies: Option<Box<crate::query::dependencies::Graph>>,
}

enum Backing {
    Archive { index: Box<Index>, selectors: Selectors, ordinals: Vec<usize>, stats: Option<Vec<u8>> },
    Seekable(Box<Snapshot>),
}

impl WorkspaceSession {
    #[cfg(test)]
    pub(crate) fn from_index(index: Index) -> Self {
        let (selectors, ordinals) = Selectors::build(&index);
        Self {
            backing: Backing::Archive { index: Box::new(index), selectors, ordinals, stats: None },
            atlas: None,
            dependencies: None,
        }
    }
    /// Open the archival index in memory. Accepts the same input as [`Index::read`].
    pub fn open(path: impl AsRef<Path>) -> Result<Self, String> {
        let path = path.as_ref();
        let index = File::open(path).map(BufReader::new).map_err(|e| e.to_string())
            .and_then(Index::read).map_err(|e| format!("{}: {e}", path.display()))?;
        let (selectors, ordinals) = Selectors::build(&index);
        Ok(Self { backing: Backing::Archive { index: Box::new(index), selectors, ordinals, stats: None }, atlas: None, dependencies: None })
    }

    /// Open an archival index directly from in-memory bytes (used by unit tests).
    #[cfg(test)]
    pub(crate) fn open_bytes(bytes: &[u8]) -> Result<Self, String> {
        let index = Index::read(BufReader::new(bytes))?;
        let (selectors, ordinals) = Selectors::build(&index);
        Ok(Self { backing: Backing::Archive { index: Box::new(index), selectors, ordinals, stats: None }, atlas: None, dependencies: None })
    }

    /// Execute a validated query without bypassing lazy QIDX paths.
    pub fn execute(&mut self, query: &crate::ValidatedQuery, json: bool, out: impl Write) -> Result<(), String> {
        self.execute_bound(query, QueryPresentation { json, ..Default::default() }, out)
    }

    /// Execute a validated query with display-only presentation resources.
    /// `witness_limit` and `by_loss` live on the validated query itself and
    /// are rejected if also supplied via `presentation`.
    pub fn execute_bound(
        &mut self,
        query: &crate::ValidatedQuery,
        presentation: QueryPresentation<'_>,
        out: impl Write,
    ) -> Result<(), String> {
        let QueryPresentation { json, project, overlay, trace, image, slot_probe, hardware, witness_limit, by_loss } = presentation;
        if witness_limit.is_some() || by_loss {
            return Err("witness_limit and by_loss belong on QueryRequest, not QueryPresentation".into());
        }
        if let Some(trace) = trace {
            trace.check_query_header(self.header()).map_err(|error| error.to_string())?;
        }
        let mut options = query.options().query_options();
        options.json = json;
        if json && options.verbose {
            return Err("--verbose applies only to text output".into());
        }
        options.overlay = overlay;
        options.trace = trace;
        options.image = image;
        options.slot_probe = slot_probe;
        let (flag, arg) = query.options().primary_query().ok_or("missing validated query")?;
        self.query_with_options(flag, arg, out, project, hardware, options)
    }

    /// Open an explicit cache after checking its schema, directory integrity
    /// and exact source SHA-256. A corrupted body fails when requested, before
    /// decoding or rendering; unrequested body bytes are not read.
    pub fn open_with_cache(source: impl AsRef<Path>, cache: impl AsRef<Path>) -> Result<Self, String> {
        let snapshot = Snapshot::open(source.as_ref(), cache.as_ref())?;
        Ok(Self { backing: Backing::Seekable(Box::new(snapshot)), atlas: None, dependencies: None })
    }

    /// Validate a QIDX cache directly against an already-read immutable archive
    /// byte buffer (eliminating buffer-then-reopen TOCTOU during workspace staging).
    pub fn validate_cache_bytes(archive_bytes: &[u8], cache_bytes: &[u8]) -> Result<(), String> {
        Snapshot::validate_bytes(archive_bytes, cache_bytes)
    }

    /// Build a deterministic cache at a new path. Never replaces an existing
    /// file, hard link or symlink, including aliases for the input archive.
    pub fn write_query_cache(source: impl AsRef<Path>, output: impl AsRef<Path>) -> Result<(), String> {
        Snapshot::write(source.as_ref(), output.as_ref())
    }

    pub fn header(&self) -> &Header {
        match &self.backing {
            Backing::Archive { index, .. } => &index.header,
            Backing::Seekable(snapshot) => &snapshot.index.header,
        }
    }

    /// Compute aggregate metrics from this session's bound archive.
    pub fn scorecard(&mut self) -> Result<Scorecard<'_>, String> {
        Ok(Scorecard::from_index(self.full_index()?, false))
    }

    /// Resolve an `--xrefs` selector structurally to `(addr, optional_function_pc)` without scraping formatted output.
    pub fn resolve_xref_target(
        &mut self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&Project>,
        hardware: Option<HardwareNames<'_>>,
    ) -> Result<(u64, Option<ir_analysis::Pc>), String> {
        self.full_index()?.resolve_xref_target(value, overlay, project, hardware)
    }

    /// Resolve an `--xrefs` selector structurally to its guest address without scraping formatted output.
    pub fn resolve_xref_address(
        &mut self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&Project>,
        hardware: Option<HardwareNames<'_>>,
    ) -> Result<u64, String> {
        self.full_index()?.resolve_xref_address(value, overlay, project, hardware)
    }

    /// Collect typed cross-reference rows plus omission and truncation counters.
    pub fn xref_report(
        &mut self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&Project>,
        hardware: Option<HardwareNames<'_>>,
        witnesses: WitnessOptions,
    ) -> Result<crate::XrefReport, String> {
        self.full_index()?.xref_report(value, overlay, project, hardware, witnesses)
    }

    /// Collect typed cross-reference rows for `value` without rendering formatted text or JSON.
    pub fn xref_rows(
        &mut self,
        value: &str,
        overlay: Option<&crate::overlay::Overlay>,
        project: Option<&Project>,
        hardware: Option<HardwareNames<'_>>,
        witnesses: WitnessOptions,
    ) -> Result<Vec<crate::XrefRow>, String> {
        self.full_index()?.xref_rows(value, overlay, project, hardware, witnesses)
    }

    /// Run one query with the same arguments and text output as [`Index::query`].
    pub fn query(&mut self, option: &str, arg: Option<&str>, out: impl Write) -> Result<(), String> {
        self.query_with_options(option, arg, out, None, None, QueryOptions::default())
    }

    /// Run one query with structured JSON output. Unsupported options return an error.
    pub fn query_json(&mut self, option: &str, arg: Option<&str>, out: impl Write) -> Result<(), String> {
        self.query_with_options(option, arg, out, None, None, QueryOptions { json: true, ..Default::default() })
    }

    /// Query with an already image-checked presentation sidecar.
    pub fn query_with_overlay(&mut self, option: &str, arg: Option<&str>, out: impl Write, json: bool,
        overlay: Option<&crate::overlay::Overlay>,
    ) -> Result<(), String> {
        self.query_with_presentation(option, arg, out, QueryPresentation { json, overlay, ..Default::default() })
    }

    /// Query with image-bound, existential trace annotations and an optional witness cap.
    pub fn query_with_presentation(&mut self, option: &str, arg: Option<&str>, out: impl Write,
        presentation: QueryPresentation<'_>,
    ) -> Result<(), String> {
        let QueryPresentation { json, project, overlay, trace, image, slot_probe, witness_limit, by_loss, hardware } = presentation;
        if by_loss && option != "--open-breakdown" { return Err("by_loss requires --open-breakdown".into()); }
        if witness_limit.is_some() && !supports_witness_limit(option) {
            return Err(format!("{option} does not accept a witness limit"));
        }
        if let Some(trace) = trace { trace.check_query_header(self.header()).map_err(|error| error.to_string())?; }
        let witnesses = WitnessOptions { limit: witness_limit, by_loss, ..Default::default() };
        self.query_with_options(option, arg, out, project, hardware, QueryOptions { json, overlay, trace, image, slot_probe, witnesses, ..Default::default() })
    }

    /// Ranked 4-tier reverse lookup for a table/slot address against the archive
    /// and an optional matched-image word probe.
    pub fn reverse_slot_candidates(
        &mut self,
        slot_addr: u64,
        probe: Option<&crate::query::ImageWordProbe<'_>>,
    ) -> Result<Vec<crate::query::SlotCandidate>, String> {
        let index = self.full_index()?;
        let names = index.query_names(None, None);
        Ok(crate::query::tables::reverse_slot_candidates(index, &names, slot_addr, probe))
    }

    /// Batched reverse lookup building the slot inventory and placement index once.
    pub fn reverse_slot_candidates_batch(
        &mut self,
        slot_addrs: &[u64],
        probe: Option<&crate::query::ImageWordProbe<'_>>,
    ) -> Result<Vec<Vec<crate::query::SlotCandidate>>, String> {
        let index = self.full_index()?;
        let names = index.query_names(None, None);
        Ok(crate::query::tables::reverse_slot_candidates_batch(index, &names, slot_addrs, probe))
    }

    /// All presentation candidates, including names with no indexed body.
    pub fn presentation_symbols(&self) -> Result<impl Iterator<Item = (&str, ir_analysis::Pc)>, String> {
        let selectors = match &self.backing {
            Backing::Archive { selectors, .. } => selectors,
            Backing::Seekable(snapshot) => {
                snapshot.require_certificate()?;
                &snapshot.selectors
            }
        };
        Ok(selectors.symbols())
    }

    /// Resolve a live inspection target using the same selectors as index queries.
    pub fn select_entry(&mut self, value: &str, overlay: Option<&crate::overlay::Overlay>) -> Result<ir_analysis::Pc, String> {
        if overlay.is_none() && let Backing::Archive { index, selectors, .. } = &self.backing {
            return selectors.select(index, value);
        }
        self.full_index()?.select_entry_for_presentation(value, overlay)
    }

    /// The exact active snapshot, without reopening its source or cache paths.
    pub fn report_snapshot(&mut self) -> Result<&Index, String> { self.full_index() }

    pub(crate) fn query_with_options(
        &mut self, option: &str, arg: Option<&str>, mut out: impl Write,
        project: Option<&Project>, hardware: Option<HardwareNames<'_>>, options: QueryOptions<'_>,
    ) -> Result<(), String> {
        if options.json && !supports_json(option, options.witnesses) {
            return Err(format!("{option} does not support JSON with the supplied query options"));
        }
        if let Some(project) = project {
            let header = self.header();
            project.check_image(&header.semantic_contract.sha1, &header.semantic_contract.isa, &header.semantic_contract.abi)?;
            project.check_placement(header.semantic_contract.placement.load_base())?;
        }
        // QIDX certifies the typed census summary, not pre-rendered text.
        if option == "--stats" && (!options.json || options.stats_top_globals.is_none()) {
            if arg.is_some() { return Err("--stats takes no argument".into()); }
            match &mut self.backing {
                Backing::Archive { stats, index, .. } if !options.json => {
                    if stats.is_none() {
                        let mut bytes = Vec::new();
                        index.query("--stats", None, &mut bytes)?;
                        *stats = Some(bytes);
                    }
                    out.write_all(stats.as_deref().expect("computed stats")).map_err(|e| e.to_string())?;
                }
                Backing::Archive { index, .. } => {
                    return index.query_with_options("--stats", None, out, project, hardware, options);
                }
                Backing::Seekable(snapshot) => {
                    snapshot.require_certificate()?;
                    if options.json {
                        let report = snapshot.stats.render_json(&snapshot.index.header);
                        crate::display::write_address_json(&mut out, &report).map_err(|e| e.to_string())?;
                        return writeln!(out).map_err(|e| e.to_string());
                    }
                    snapshot.stats.render_text(&snapshot.index.header, &mut out).map_err(|e| e.to_string())?;
                }
            }
            if let Some(count) = options.stats_top_globals {
                let count = count.to_string();
                let ranking = QueryOptions { stats_top_globals: None, ..options };
                self.query_with_options("--top-globals", Some(&count), out, project, hardware, ranking)?;
            }
            return Ok(());
        }
        if option == "--list-functions" && let Backing::Seekable(snapshot) = &self.backing {
            if arg.is_some() { return Err("--list-functions takes no argument".into()); }
            snapshot.require_certificate()?;
            return snapshot.selectors.list_functions(&snapshot.index, project, options, out);
        }
        if project.is_none() && options.overlay.is_none() && matches!(option, "--function" | "--address" | "--symbol") {
            let value = arg.filter(|s| !s.is_empty()).ok_or_else(|| format!("{option} requires a query argument"))?;
            let format = crate::query::workspace::FunctionFormat::from_flags(options.json, options.verbose)?;
            return match &mut self.backing {
                Backing::Archive { index, selectors, ordinals, .. } => {
                    let entry = selectors.select(index, value)?;
                    let row = selectors.body_slot(entry).map(|slot| &index.functions[ordinals[slot]]).ok_or(false);
                    selectors.render_function(index, entry, row, hardware, format, &mut out)
                }
                Backing::Seekable(snapshot) => snapshot.query_function(value, hardware, format, &mut out),
            };
        }
        if option == "--field-deps" {
            let value = arg.filter(|s| !s.is_empty()).ok_or("--field-deps requires a selector")?;
            return match &mut self.backing {
                Backing::Archive { index, selectors, ordinals, .. } => {
                    let graph = self.dependencies.get_or_insert_with(|| Box::new(crate::query::dependencies::Graph::build(index,ordinals)));
                    let row = |i: usize| &index.functions[ordinals[i]];
                    let roots = graph.roots(index, selectors, value, options)?;
                    graph.expand(index, roots, options, row)?.render(row, value, options, &mut out)
                }
                Backing::Seekable(snapshot) => snapshot.query_dependencies(value, options, &mut out),
            };
        }
        if matches!(option, "--field-accesses" | "--layout" | "--touches") {
            let index: &Index = match &mut self.backing {
                Backing::Archive { index, .. } => index,
                Backing::Seekable(snapshot) => snapshot.full_index()?,
            };
            if self.atlas.is_none() { self.atlas = Some(Box::new(crate::query::objects::Atlas::build(index)?)); }
            return index.query_with_options(option, arg, out, project, hardware,
                QueryOptions { atlas: self.atlas.as_deref(), ..options });
        }
        // Project overlays change function selection; whole-graph requests
        // need the input rows themselves, not just the selector directory.
        self.full_index()?.query_with_options(option, arg, out, project, hardware, options)
    }

    /// Build a sorted read-only reference directory for single-pass literal and pointer joins.
    pub fn literal_join_index(&mut self) -> Result<crate::LiteralJoinIndex, String> {
        Ok(self.full_index()?.literal_join_index())
    }

    fn full_index(&mut self) -> Result<&Index, String> {
        match &mut self.backing {
            Backing::Archive { index, .. } => Ok(index),
            Backing::Seekable(snapshot) => snapshot.full_index(),
        }
    }
}
