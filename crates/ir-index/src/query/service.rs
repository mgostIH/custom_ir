//! Transport-neutral requests for an already opened index.
//!
//! ```compile_fail,E0451
//! use ir_index::{QueryRequest, ValidatedQuery};
//! fn unchecked(req: QueryRequest) -> ValidatedQuery {
//!     ValidatedQuery { request: req, options: Default::default() }
//! }
//! ```
//! ```
//! use ir_index::{QueryRequest, ValidatedQuery};
//! let q: ValidatedQuery = QueryRequest::Stats { top_globals: Some(5) }.validate().unwrap();
//! assert_eq!(q.request().flag(), "--stats");
//! ```
use super::Direction;
use crate::driver::IndexOptions;

pub const MAX_QUERY_HOPS: usize = 16;
pub const MAX_TOUCH_LANDMARKS: usize = 16;

/// Allowlisted CLI/MCP query flags that map onto closed [`QueryRequest`] variants.
pub const FILTERED_QUERY_OPTIONS: &[&str] = &[
    "--callers", "--callees", "--indirect-sites", "--indirect-tables", "--table-entries", "--who-touches",
    "--global-struct", "--top-globals", "--address", "--symbol", "--call-paths", "--field-search",
    "--unknown-causes", "--explain-unknown", "--transitive-effects", "--failures",
    "--xrefs", "--refs-from", "--call-sites", "--list-functions", "--open-breakdown",
];

/// Closed, format-independent index query requests before validation.
/// No variant can select an image, project, or index path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QueryRequest {
    Stats { top_globals: Option<usize> },
    Find { pattern: String },
    Function { selector: String, verbose: bool },
    FieldDeps {
        selector: String,
        offset: Option<String>,
        direction: Option<String>,
        effect: Option<String>,
        hops: Option<usize>,
    },
    FieldAccesses {
        selector: String,
        offset: Option<String>,
        reads_only: bool,
        writes_only: bool,
    },
    FieldSearch {
        offset: String,
        width: Option<u16>,
        reads_only: bool,
        writes_only: bool,
        evidence: Option<String>,
        limit: Option<usize>,
        result_offset: Option<usize>,
    },
    Layout { selector: String },
    Touches { landmarks: Vec<String>, hops: Option<usize> },
    Callers { selector: String, include_possible: bool, witness_limit: Option<usize> },
    Callees { selector: String, include_local: bool, include_possible: bool, witness_limit: Option<usize> },
    CallSites { selector: String },
    CallPaths { from: String, to: String, max_depth: Option<usize>, witness_limit: Option<usize> },
    IndirectSites {
        selector: Option<String>,
        open_only: bool,
        slot: Option<String>,
        vptr: Option<String>,
        limit: Option<usize>,
        result_offset: Option<usize>,
        witness_limit: Option<usize>,
    },
    IndirectTables { selector: Option<String>, witness_limit: Option<usize> },
    TableEntries {
        selector: String,
        limit: Option<usize>,
        result_offset: Option<usize>,
        witness_limit: Option<usize>,
    },
    OpenBreakdown { by_loss: bool, witness_limit: Option<usize> },
    WhoTouches {
        selector: String,
        reads_only: bool,
        writes_only: bool,
        offset: Option<String>,
        include_possible: bool,
        selector_breakdown: bool,
        witness_limit: Option<usize>,
    },
    GlobalStruct {
        selector: String,
        reads_only: bool,
        writes_only: bool,
        offset: Option<String>,
        include_possible: bool,
        selector_breakdown: bool,
        witness_limit: Option<usize>,
    },
    TopGlobals { count: Option<usize> },
    Address { selector: String },
    Symbol { selector: String },
    UnknownCauses,
    ExplainUnknown { selector: String, witness_limit: Option<usize> },
    TransitiveEffects { selector: String, max_depth: Option<usize>, witness_limit: Option<usize> },
    Failures { witness_limit: Option<usize> },
    Xrefs { selector: String, exact_only: bool, witness_limit: Option<usize> },
    RefsFrom { selector: String, preview: bool, witness_limit: Option<usize> },
    ListFunctions,
}

impl QueryRequest {
    pub fn flag(&self) -> &'static str {
        match self {
            Self::Stats { .. } => "--stats",
            Self::Find { .. } => "--find",
            Self::Function { .. } => "--function",
            Self::FieldDeps { .. } => "--field-deps",
            Self::FieldAccesses { .. } => "--field-accesses",
            Self::FieldSearch { .. } => "--field-search",
            Self::Layout { .. } => "--layout",
            Self::Touches { .. } => "--touches",
            Self::Callers { .. } => "--callers",
            Self::Callees { .. } => "--callees",
            Self::CallSites { .. } => "--call-sites",
            Self::CallPaths { .. } => "--call-paths",
            Self::IndirectSites { .. } => "--indirect-sites",
            Self::IndirectTables { .. } => "--indirect-tables",
            Self::TableEntries { .. } => "--table-entries",
            Self::OpenBreakdown { .. } => "--open-breakdown",
            Self::WhoTouches { .. } => "--who-touches",
            Self::GlobalStruct { .. } => "--global-struct",
            Self::TopGlobals { .. } => "--top-globals",
            Self::Address { .. } => "--address",
            Self::Symbol { .. } => "--symbol",
            Self::UnknownCauses => "--unknown-causes",
            Self::ExplainUnknown { .. } => "--explain-unknown",
            Self::TransitiveEffects { .. } => "--transitive-effects",
            Self::Failures { .. } => "--failures",
            Self::Xrefs { .. } => "--xrefs",
            Self::RefsFrom { .. } => "--refs-from",
            Self::ListFunctions => "--list-functions",
        }
    }

    pub fn with_preview(self, preview: bool) -> Result<Self, String> {
        if !preview { return Ok(self); }
        if let Self::RefsFrom { selector, witness_limit, .. } = self {
            Ok(Self::RefsFrom { selector, preview: true, witness_limit })
        } else {
            Err(format!("--preview is only supported on --refs-from (got {})", self.flag()))
        }
    }

    /// Construct a typed request from an allowlisted CLI/MCP flag and filter bundle.
    #[allow(clippy::too_many_arguments)]
    pub fn from_allowlisted(
        option: &str,
        arg: Option<String>,
        include_local: bool,
        open_only: bool,
        include_possible: bool,
        selector_breakdown: bool,
        reads_only: bool,
        writes_only: bool,
        max_depth: Option<usize>,
        offset: Option<String>,
        witness_limit: Option<usize>,
        by_loss: bool,
    ) -> Result<Self, String> {
        Self::from_allowlisted_with_filters(
            option, arg, include_local, open_only, false, include_possible, selector_breakdown,
            reads_only, writes_only, max_depth, offset, None, None, None, None, None, None,
            witness_limit, by_loss,
        )
    }

    /// Construct a typed request from an allowlisted CLI/MCP flag and extended filter bundle.
    #[allow(clippy::too_many_arguments)]
    pub fn from_allowlisted_with_filters(
        option: &str,
        arg: Option<String>,
        include_local: bool,
        open_only: bool,
        exact_only: bool,
        include_possible: bool,
        selector_breakdown: bool,
        reads_only: bool,
        writes_only: bool,
        max_depth: Option<usize>,
        offset: Option<String>,
        slot: Option<String>,
        vptr: Option<String>,
        width: Option<u16>,
        evidence: Option<String>,
        limit: Option<usize>,
        result_offset: Option<usize>,
        witness_limit: Option<usize>,
        by_loss: bool,
    ) -> Result<Self, String> {
        if option == "--touches" {
            touch_landmark(query_value(option, arg.as_deref().ok_or("--touches requires a value")?)?)?;
        }
        if !FILTERED_QUERY_OPTIONS.contains(&option) {
            return Err("query option is not allowlisted".into());
        }
        if matches!(option, "--list-functions" | "--failures" | "--open-breakdown" | "--unknown-causes") && arg.is_some() {
            return Err(format!("{option} takes no argument"));
        }
        let no_filters = |req: Self| -> Result<Self, String> {
            let mut opts = IndexOptions::try_from(req.clone())?;
            opts.include_local = include_local;
            opts.max_depth = max_depth;
            opts.witnesses.open_only = open_only;
            opts.witnesses.exact_only = exact_only;
            opts.witnesses.include_possible = include_possible;
            opts.witnesses.selector_breakdown = selector_breakdown;
            opts.witnesses.by_loss = by_loss;
            opts.witnesses.limit = witness_limit;
            opts.witnesses.direction = access_direction(reads_only, writes_only)?;
            if option != "--field-search" {
                opts.witnesses.offset = offset.as_deref().map(query_offset).transpose()?;
            }
            if let Some(s) = slot.as_deref() {
                opts.witnesses.slot = Some(signed_displacement("--slot", s)?);
            }
            if let Some(v) = vptr.as_deref() {
                opts.witnesses.vptr = Some(signed_displacement("--vptr", v)?);
            }
            if let Some(w) = width {
                opts.witnesses.field_width = Some(check_width(w)?);
            }
            if let Some(e) = evidence.as_deref() {
                opts.witnesses.field_evidence = super::fields::FieldEvidence::parse(e)?;
            }
            let mut limit_flag = witness_limit.map(|_| "--witness-limit");
            if option == "--open-breakdown" && limit.is_some() && witness_limit.is_some() {
                return Err("--limit and --witness-limit (or --all-witnesses) specify the same cap; choose one".into());
            }
            if option == "--field-search" && offset.is_some() {
                return Err("--field-search takes its offset as arg; do not also supply offset".into());
            }
            if let Some(l) = limit {
                if option == "--open-breakdown" {
                    opts.witnesses.limit = Some(l);
                    limit_flag = Some("--limit");
                } else {
                    opts.witnesses.result_limit = Some(l);
                }
            }
            if let Some(ro) = result_offset {
                opts.witnesses.result_offset = Some(ro);
            }
            opts.validate_query_filters(limit_flag)?;
            Ok(req)
        };
        let need = |flag: &str| arg.clone().ok_or_else(|| format!("{flag} requires a value"));
        match option {
            "--callers" => no_filters(Self::Callers { selector: need(option)?, include_possible, witness_limit }),
            "--callees" => no_filters(Self::Callees { selector: need(option)?, include_local, include_possible, witness_limit }),
            "--indirect-sites" => no_filters(Self::IndirectSites {
                selector: arg, open_only, slot: slot.clone(), vptr: vptr.clone(), limit, result_offset, witness_limit,
            }),
            "--indirect-tables" => no_filters(Self::IndirectTables { selector: arg, witness_limit }),
            "--table-entries" => no_filters(Self::TableEntries {
                selector: need(option)?, limit, result_offset, witness_limit,
            }),
            "--field-search" => no_filters(Self::FieldSearch {
                offset: need(option)?, width, reads_only, writes_only, evidence: evidence.clone(), limit, result_offset,
            }),
            "--who-touches" => no_filters(Self::WhoTouches {
                selector: need(option)?, reads_only, writes_only, offset: offset.clone(),
                include_possible, selector_breakdown, witness_limit,
            }),
            "--global-struct" => no_filters(Self::GlobalStruct {
                selector: need(option)?, reads_only, writes_only, offset: offset.clone(),
                include_possible, selector_breakdown, witness_limit,
            }),
            "--top-globals" => {
                let count = arg.map(|s| s.parse::<usize>().map_err(|_| "--top-globals expects a nonnegative integer".to_owned())).transpose()?;
                no_filters(Self::TopGlobals { count })
            }
            "--address" => no_filters(Self::Address { selector: need(option)? }),
            "--symbol" => no_filters(Self::Symbol { selector: need(option)? }),
            "--call-paths" => {
                let raw = need(option)?;
                let (from, to) = raw.split_once('\n').ok_or("--call-paths requires FROM and TO")?;
                no_filters(Self::CallPaths { from: from.to_owned(), to: to.to_owned(), max_depth, witness_limit })
            }
            "--unknown-causes" => no_filters(Self::UnknownCauses),
            "--explain-unknown" => no_filters(Self::ExplainUnknown { selector: need(option)?, witness_limit }),
            "--transitive-effects" => no_filters(Self::TransitiveEffects { selector: need(option)?, max_depth, witness_limit }),
            "--failures" => no_filters(Self::Failures { witness_limit }),
            "--xrefs" => no_filters(Self::Xrefs { selector: need(option)?, exact_only, witness_limit }),
            "--refs-from" => no_filters(Self::RefsFrom { selector: need(option)?, preview: false, witness_limit }),
            "--call-sites" => no_filters(Self::CallSites { selector: need(option)? }),
            "--list-functions" => no_filters(Self::ListFunctions),
            "--open-breakdown" => no_filters(Self::OpenBreakdown { by_loss, witness_limit: witness_limit.or(limit) }),
            _ => Err("query option is not allowlisted".into()),
        }
    }

    pub fn validate(self) -> Result<ValidatedQuery, String> {
        let options = IndexOptions::try_from(self.clone())?;
        Ok(ValidatedQuery { request: self, options })
    }
}

/// Semantically checked query ready for [`crate::WorkspaceSession::execute`].
/// Inner fields are private; construct strictly via [`QueryRequest::validate`].
#[derive(Clone, Debug)]
pub struct ValidatedQuery {
    request: QueryRequest,
    options: IndexOptions,
}

impl ValidatedQuery {
    pub fn request(&self) -> &QueryRequest { &self.request }
    /// Whether this validated query supports structured JSON output.
    pub fn supports_json(&self) -> bool { self.options.supports_json() }
    pub(crate) fn options(&self) -> &IndexOptions { &self.options }
    pub fn into_options(self) -> IndexOptions { self.options }
}

pub(crate) fn is_query_value(text: &str) -> bool { !text.is_empty() && !text.starts_with("--") }

pub(crate) fn query_value<'a>(flag: &str, text: &'a str) -> Result<&'a str, String> {
    if is_query_value(text) { Ok(text) } else { Err(format!("{flag} requires a value")) }
}

pub(crate) fn touch_landmark(text: &str) -> Result<(), String> {
    if text.trim().is_empty() { return Err("--touches requires a nonempty landmark".into()); }
    Ok(())
}

pub(crate) fn dep_direction(text: &str) -> Result<&'static str, String> {
    match query_value("--direction", text)? {
        "forward" => Ok("forward"), "backward" => Ok("backward"),
        _ => Err("--direction expects forward or backward".into()),
    }
}

pub(crate) fn dep_effect(text: &str) -> Result<&'static str, String> {
    match query_value("--effect", text)? {
        "decrease" => Ok("decrease"), "increase" => Ok("increase"), "zero" => Ok("zero"), "any" => Ok("any"),
        _ => Err("--effect expects decrease, increase, zero or any".into()),
    }
}

pub(crate) fn query_offset(text: &str) -> Result<i128, String> {
    crate::driver::parse_offset(query_value("--offset", text)?)
        .ok_or_else(|| "--offset expects a signed hexadecimal field offset such as +0x4".into())
}

pub(crate) fn signed_displacement(flag: &str, text: &str) -> Result<i64, String> {
    let value = crate::driver::parse_offset(query_value(flag, text)?)
        .ok_or_else(|| format!("{flag} expects a signed hexadecimal byte offset such as +0x40"))?;
    i64::try_from(value).map_err(|_| format!("{flag} byte offset exceeds i64"))
}

pub(crate) fn check_width(width: u16) -> Result<u16, String> {
    if width == 0 {
        return Err("--width expects a positive bit width such as 8, 16, 32, or 64".into());
    }
    Ok(width)
}

pub(crate) fn access_direction(reads_only: bool, writes_only: bool) -> Result<Direction, String> {
    match (reads_only, writes_only) {
        (true, true) => Err("--reads-only and --writes-only are mutually exclusive".into()),
        (true, false) => Ok(Direction::Reads),
        (false, true) => Ok(Direction::Writes),
        (false, false) => Ok(Direction::Any),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PublishedSummary, Header, Index, Pc, SemanticContract, WorkspaceSession};

    fn from_opt(option: &str, arg: Option<String>, max_depth: Option<usize>) -> Result<QueryRequest, String> {
        QueryRequest::from_allowlisted(option, arg, false, false, false, false, false, false, max_depth, None, None, false)
    }

    #[test]
    fn typed_and_cli_use_the_same_query_validation() {
        let deps = |hops, direction: Option<&str>, effect: Option<&str>| QueryRequest::FieldDeps {
            selector: "worker".into(), offset: None, direction: direction.map(str::to_owned), effect: effect.map(str::to_owned),
            hops,
        };
        let accesses = |offset: Option<&str>, reads_only, writes_only| QueryRequest::FieldAccesses {
            selector: "worker".into(), offset: offset.map(str::to_owned), reads_only, writes_only,
        };
        let touches = |landmarks, hops| QueryRequest::Touches { landmarks, hops };
        for (request, flags, expected) in [
            (deps(Some(17), None, None), &["--field-deps", "worker", "--hops", "17"][..], "at most 16 hops"),
            (deps(None, Some("sideways"), None), &["--field-deps", "worker", "--direction", "sideways"], "expects forward"),
            (deps(None, None, Some("random")), &["--field-deps", "worker", "--effect", "random"], "expects decrease"),
            (accesses(Some("4"), false, false), &["--field-accesses", "worker", "--offset", "4"], "signed hexadecimal"),
            (accesses(None, true, true), &["--field-accesses", "worker", "--reads-only", "--writes-only"], "mutually exclusive"),
            (touches(vec![" ".into()], None), &["--touches", " "], "nonempty landmark"),
        ] {
            let typed = request.validate().expect_err("invalid typed query");
            let cli = IndexOptions::peel_query("fixture", flags.iter().copied().map(str::to_owned)).expect_err("invalid CLI query");
            assert!(typed.contains(expected), "{typed}");
            assert_eq!(typed, cli);
        }
        assert!(from_opt("--touches", Some(" ".into()), None).expect_err("invalid").contains("nonempty landmark"));
        assert!(from_opt("--list-functions", None, Some(1)).expect_err("invalid").contains("requires --transitive-effects"));
    }

    #[test]
    fn typed_and_cli_execute_produce_identical_output() -> Result<(), String> {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0, 0x1000);
        fixture.edit_identity().name = "worker".into();
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract {
                    sha1: "0".repeat(40), isa: "gba".into(), abi: "aapcs".into(), ..Default::default()
                },
                ..Default::default()
            },
            functions: vec![fixture],
            ..Default::default()
        };
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        let mut session = WorkspaceSession::open_bytes(&bytes)?;
        for json in [false, true] {
            let mut typed_out = Vec::new();
            let q = QueryRequest::Stats { top_globals: Some(0) }.validate()?;
            session.execute(&q, json, &mut typed_out)?;
            let mut cli_out = Vec::new();
            let mut flags = vec!["--stats".to_owned(), "--top-globals".into(), "0".into()];
            if json { flags.push("--format".into()); flags.push("json".into()); }
            let cli = IndexOptions::peel_query("fixture", flags)?;
            cli.run_bound_query(&mut session, &mut cli_out, None, None, None, None, None)?;
            assert_eq!(typed_out, cli_out);
        }
        Ok(())
    }

    #[test]
    fn all_26_query_requests_match_between_archive_and_qidx() -> Result<(), String> {
        let mut caller = PublishedSummary::fixture();
        caller.edit_identity().entry = Pc(0, 0x1000);
        caller.edit_identity().name = "caller".into();
        caller.edit_identity().blocks = 2;
        caller.edit_identity().ops = 6;
        caller.edit_joined().calls.push(crate::CallEdge {
            target: Pc(0, 0x2000),
            kind: crate::EdgeKind::Direct,
            source: Pc(0, 0x1002),
            reads: Some(vec![]),
            location: None,
            args: vec![],
        });
        let indirect = crate::IndirectRecord {
            block: Some(0),
            source: Some(Pc(0, 0x1004)),
            kind: crate::SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Unclassified,
            completeness: crate::Completeness::Open,
            location: Some(0x4000),
            reason: None,
            targets: vec![],
            evidence: Default::default(),
        };
        let mut loss = crate::FlowLoss::new(
            &indirect,
            Pc(0, 0x1000),
            ir_analysis::codeptr::flow::Blocker::UnresolvedReceiver,
        );
        loss.receiver = Some(crate::LossReceiver::Entry(0));
        caller.edit_joined().indirect_sites = Some(vec![indirect]);
        caller.edit_joined().flow_losses.push(loss);
        caller.edit_joined().direct_globals.reads.push(crate::GlobalSpan::ExactRange { start: 0x4000, end: 0x4004 });
        caller.edit_joined().direct_globals.writes.push(crate::GlobalSpan::ExactRange { start: 0x4000, end: 0x4004 });
        caller.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
        caller.edit_joined().transitive_globals.reads.insert(0, crate::GlobalSpan::ExactRange { start: 0x4000, end: 0x4004 });
        caller.edit_joined().transitive_globals.writes.insert(0, crate::GlobalSpan::ExactRange { start: 0x4000, end: 0x4004 });
        let mut callee = PublishedSummary::fixture();
        callee.edit_identity().entry = Pc(0, 0x2000);
        callee.edit_identity().name = "callee".into();
        callee.edit_identity().blocks = 1;
        callee.edit_identity().ops = 2;
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract {
                    sha1: "0".repeat(40), isa: "gba".into(), abi: "aapcs".into(), ..Default::default()
                },
                ..Default::default()
            },
            functions: vec![caller, callee],
            ..Default::default()
        };
        let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
        let archive = dir.path().join("parity.index");
        let cache = dir.path().join("parity.qidx");
        index.write(std::fs::File::create(&archive).map_err(|e| e.to_string())?)?;
        WorkspaceSession::write_query_cache(&archive, &cache)?;
        let mut arch_session = WorkspaceSession::open(&archive)?;
        let mut qidx_session = WorkspaceSession::open_with_cache(&archive, &cache)?;

        // Also check lazy cached JSON `--stats` (top_globals: None).
        {
            let lazy_stats = QueryRequest::Stats { top_globals: None }.validate()?;
            let (mut a, mut q) = (Vec::new(), Vec::new());
            assert_eq!(arch_session.execute(&lazy_stats, true, &mut a), qidx_session.execute(&lazy_stats, true, &mut q));
            assert_eq!(a, q, "lazy stats JSON mismatch");
        }

        // Every variant is enumerated with a non-wildcard match so adding a
        // 27th variant forces an update to this parity matrix.
        let requests = [
            QueryRequest::Stats { top_globals: Some(1) },
            QueryRequest::Find { pattern: "cal".into() },
            QueryRequest::Function { selector: "caller".into(), verbose: false },
            QueryRequest::FieldDeps { selector: "caller".into(), offset: None, direction: None, effect: None, hops: None },
            QueryRequest::FieldAccesses { selector: "caller".into(), offset: None, reads_only: false, writes_only: false },
            QueryRequest::FieldSearch { offset: "+0x20".into(), width: Some(32), reads_only: false, writes_only: false, evidence: None, limit: Some(10), result_offset: Some(0) },
            QueryRequest::Layout { selector: "caller".into() },
            QueryRequest::Touches { landmarks: vec!["caller".into()], hops: None },
            QueryRequest::Callers { selector: "callee".into(), include_possible: false, witness_limit: None },
            QueryRequest::Callees { selector: "caller".into(), include_local: false, include_possible: false, witness_limit: None },
            QueryRequest::CallSites { selector: "caller".into() },
            QueryRequest::CallPaths { from: "caller".into(), to: "callee".into(), max_depth: Some(4), witness_limit: Some(4) },
            QueryRequest::IndirectSites { selector: None, open_only: false, slot: None, vptr: None, limit: Some(10), result_offset: Some(0), witness_limit: Some(4) },
            QueryRequest::IndirectTables { selector: None, witness_limit: Some(4) },
            QueryRequest::TableEntries { selector: "0x4000".into(), limit: Some(10), result_offset: Some(0), witness_limit: Some(4) },
            QueryRequest::OpenBreakdown { by_loss: true, witness_limit: Some(4) },
            QueryRequest::WhoTouches { selector: "0x4000".into(), reads_only: false, writes_only: false, offset: None, include_possible: false, selector_breakdown: false, witness_limit: Some(4) },
            QueryRequest::GlobalStruct { selector: "0x4000".into(), reads_only: false, writes_only: false, offset: None, include_possible: false, selector_breakdown: false, witness_limit: Some(4) },
            QueryRequest::TopGlobals { count: Some(2) },
            QueryRequest::Address { selector: "0x1000".into() },
            QueryRequest::Symbol { selector: "caller".into() },
            QueryRequest::UnknownCauses,
            QueryRequest::ExplainUnknown { selector: "caller".into(), witness_limit: None },
            QueryRequest::TransitiveEffects { selector: "caller".into(), max_depth: Some(2), witness_limit: Some(4) },
            QueryRequest::Failures { witness_limit: None },
            QueryRequest::Xrefs { selector: "0x4000".into(), exact_only: false, witness_limit: Some(4) },
            QueryRequest::RefsFrom { selector: "caller".into(), preview: false, witness_limit: None },
            QueryRequest::ListFunctions,
        ];
        assert_eq!(requests.len(), 28);
        let mut seen = std::collections::BTreeSet::new();
        for req in requests {
            let tag = match &req {
                QueryRequest::Stats { .. } => 0,
                QueryRequest::Find { .. } => 1,
                QueryRequest::Function { .. } => 2,
                QueryRequest::FieldDeps { .. } => 3,
                QueryRequest::FieldAccesses { .. } => 4,
                QueryRequest::Layout { .. } => 5,
                QueryRequest::Touches { .. } => 6,
                QueryRequest::Callers { .. } => 7,
                QueryRequest::Callees { .. } => 8,
                QueryRequest::CallSites { .. } => 9,
                QueryRequest::CallPaths { .. } => 10,
                QueryRequest::IndirectSites { .. } => 11,
                QueryRequest::IndirectTables { .. } => 12,
                QueryRequest::OpenBreakdown { .. } => 13,
                QueryRequest::WhoTouches { .. } => 14,
                QueryRequest::GlobalStruct { .. } => 15,
                QueryRequest::TopGlobals { .. } => 16,
                QueryRequest::Address { .. } => 17,
                QueryRequest::Symbol { .. } => 18,
                QueryRequest::UnknownCauses => 19,
                QueryRequest::ExplainUnknown { .. } => 20,
                QueryRequest::TransitiveEffects { .. } => 21,
                QueryRequest::Failures { .. } => 22,
                QueryRequest::Xrefs { .. } => 23,
                QueryRequest::RefsFrom { .. } => 24,
                QueryRequest::ListFunctions => 25,
                QueryRequest::FieldSearch { .. } => 26,
                QueryRequest::TableEntries { .. } => 27,
            };
            assert!(seen.insert(tag), "duplicate QueryRequest tag {tag}");
            let flag = req.flag();
            let validated = req.validate()?;
            for json in [false, true] {
                if json && !validated.supports_json() { continue; }
                let (mut a, mut q) = (Vec::new(), Vec::new());
                let ra = arch_session.execute(&validated, json, &mut a);
                let rq = qidx_session.execute(&validated, json, &mut q);
                assert_eq!(ra, rq, "status mismatch on {flag} json={json}");
                assert_eq!(a, q, "payload mismatch on {flag} json={json}");
            }
        }
        assert_eq!(seen.len(), 28);
        Ok(())
    }
}
