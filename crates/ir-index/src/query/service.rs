//! Transport-neutral requests for an already opened index.
use super::Direction;

pub const MAX_QUERY_HOPS: usize = 16;
pub const MAX_TOUCH_LANDMARKS: usize = 16;

/// Generic bound queries. Object queries have dedicated request variants.
pub const FILTERED_QUERY_OPTIONS: &[&str] = &[
    "--callers", "--callees", "--indirect-sites", "--indirect-tables", "--who-touches",
    "--global-struct", "--top-globals", "--address", "--symbol", "--call-paths",
    "--unknown-causes", "--explain-unknown", "--transitive-effects", "--failures",
    "--xrefs", "--refs-from", "--call-sites", "--list-functions", "--open-breakdown",
];

pub(crate) fn validate_filtered_option(option: &str, arg: Option<&str>) -> Result<(), String> {
    // Diagnose a malformed landmark as the CLI does. Valid landmarks belong
    // to the dedicated Touches request, not the generic allowlist.
    if option == "--touches" {
        touch_landmark(query_value(option, arg.ok_or("--touches requires a value")?)?)?;
    }
    if !FILTERED_QUERY_OPTIONS.contains(&option) { return Err("query option is not allowlisted".into()); }
    if matches!(option, "--list-functions" | "--failures") && arg.is_some() {
        return Err(format!("{option} takes no argument"));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum QueryFormat {
    #[default]
    Text,
    Json,
}

/// Query parameters before semantic validation. No request can select an image,
/// project, or index path. Use `IndexOptions::try_from` before execution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QueryRequest {
    Stats { top_globals: Option<usize>, format: QueryFormat },
    FieldDeps {
        selector: String, offset: Option<String>, direction: Option<String>, effect: Option<String>,
        hops: Option<usize>, format: QueryFormat,
    },
    FieldAccesses {
        selector: String, offset: Option<String>, reads_only: bool, writes_only: bool, format: QueryFormat,
    },
    Layout { selector: String, format: QueryFormat },
    Touches { landmarks: Vec<String>, hops: Option<usize>, format: QueryFormat },
    Filtered {
        option: String, arg: Option<String>, include_local: bool, open_only: bool, include_possible: bool,
        selector_breakdown: bool, reads_only: bool, writes_only: bool, max_depth: Option<usize>,
        offset: Option<String>, witness_limit: Option<usize>, by_loss: bool, format: QueryFormat,
    },
}

pub(crate) fn is_query_value(text: &str) -> bool { !text.starts_with("--") }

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
    use crate::{PublishedSummary, Header, Index, Pc, SemanticContract, WorkspaceSession, driver::IndexOptions};

    fn filtered(option: &str, arg: Option<String>, max_depth: Option<usize>) -> QueryRequest {
        QueryRequest::Filtered { option: option.into(), arg, max_depth, include_local: false, open_only: false,
            include_possible: false, selector_breakdown: false, reads_only: false, writes_only: false, offset: None,
            witness_limit: None, by_loss: false, format: QueryFormat::Text }
    }

    #[test]
    fn typed_and_cli_use_the_same_query_validation() {
        let deps = |hops, direction: Option<&str>, effect: Option<&str>| QueryRequest::FieldDeps {
            selector: "worker".into(), offset: None, direction: direction.map(str::to_owned), effect: effect.map(str::to_owned),
            hops, format: QueryFormat::Text,
        };
        let accesses = |offset: Option<&str>, reads_only, writes_only| QueryRequest::FieldAccesses {
            selector: "worker".into(), offset: offset.map(str::to_owned), reads_only, writes_only, format: QueryFormat::Text,
        };
        let touches = |landmarks, hops| QueryRequest::Touches { landmarks, hops, format: QueryFormat::Text };
        for (request, flags, expected) in [
            (deps(Some(17), None, None), &["--field-deps", "worker", "--hops", "17"][..], "at most 16 hops"),
            (deps(None, Some("sideways"), None), &["--field-deps", "worker", "--direction", "sideways"], "expects forward"),
            (deps(None, None, Some("random")), &["--field-deps", "worker", "--effect", "random"], "expects decrease"),
            (accesses(Some("4"), false, false), &["--field-accesses", "worker", "--offset", "4"], "signed hexadecimal"),
            (accesses(None, true, true), &["--field-accesses", "worker", "--reads-only", "--writes-only"], "mutually exclusive"),
            (touches(vec![" ".into()], None), &["--touches", " "], "nonempty landmark"),
            (filtered("--touches", Some(" ".into()), None), &["--touches", " "], "nonempty landmark"),
            (filtered("--list-functions", None, Some(1)), &["--list-functions", "--max-depth", "1"], "requires --transitive-effects"),
        ] {
            let typed = IndexOptions::try_from(request).err().expect("invalid typed query");
            let cli = IndexOptions::peel_query("fixture", flags.iter().copied().map(str::to_owned)).err().expect("invalid CLI query");
            assert!(typed.contains(expected), "{typed}");
            assert_eq!(typed, cli);
        }
        for request in [touches(Vec::new(), None), touches(vec!["worker".into(); 17], None),
            touches(vec!["worker".into()], Some(17))] {
            let error = IndexOptions::try_from(request).err().expect("bound query exceeds limits");
            assert_eq!(error, "expected 1..=16 landmarks and at most 16 hops");
        }
    }

    #[test]
    fn filtered_options_cannot_access_dedicated_or_unknown_queries() {
        for option in ["--find", "--touches", "--not-a-query"] {
            let error = IndexOptions::try_from(filtered(option, Some("worker".into()), None))
                .err().expect("query outside the generic allowlist");
            assert_eq!(error, "query option is not allowlisted", "{option}");
        }
    }

    #[test]
    fn typed_and_cli_render_the_same_bytes_after_loading_the_archive() -> Result<(), Box<dyn std::error::Error>> {
        let archive = tempfile::NamedTempFile::new()?;
        Index {
            header: Header { semantic_contract: SemanticContract::new(&"a".repeat(40),
                "x86", arch_common::abi::SYSV.name, Default::default()), ..Default::default() },
            functions: vec![{
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000);
                fixture.edit_identity().name = "worker".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 1;
                fixture
            }],
            ..Default::default()
        }.write(archive.as_file())?;
        let source = archive.path().to_str().expect("temporary path is UTF-8");
        let mut session = WorkspaceSession::open(archive.path())?;
        let compare = |session: &mut WorkspaceSession, request, flags: &[&str]| -> Result<(), String> {
            let (mut typed, mut cli) = (Vec::new(), Vec::new());
            IndexOptions::try_from(request)?.run_session_query(session, &mut typed, None)?;
            IndexOptions::peel_query(source, flags.iter().copied().map(str::to_owned))?.run_session_query(session, &mut cli, None)?;
            assert!(!typed.is_empty());
            assert_eq!(typed, cli, "{flags:?}");
            Ok(())
        };
        for (format, spelling) in [(QueryFormat::Text, "text"), (QueryFormat::Json, "json")] {
            compare(&mut session, QueryRequest::Stats { top_globals: Some(0), format },
                &["--stats", "--top-globals", "0", "--format", spelling])?;
            compare(&mut session, QueryRequest::Touches { landmarks: vec!["worker".into(), "0x1000".into()],
                hops: Some(0), format }, &["--touches", "worker", "--touches", "0x1000", "--hops", "0", "--format", spelling])?;
        }
        compare(&mut session, filtered("--call-paths", Some("worker\n0x1000".into()), Some(1)),
            &["--call-paths", "worker", "0x1000", "--max-depth", "1"])?;
        Ok(())
    }
}
