//! Typed test fixtures. No transport parser or external custom-ir process.
#![allow(
    dead_code,
    reason = "Test crates use different combinations of these fixtures"
)]
use ir_sdk::{
    Elf64, Gba, N64, Pe64, Program,
    index::{
        IndexBuildOptions, IndexBuildRequest, IndexBuildResult, IndexOutput, PlacementRequest,
        Replay, open_index,
    },
};
use std::{
    fs,
    path::{Path, PathBuf},
};

pub mod eval_elf;
#[derive(Copy, Clone)]
enum Source {
    Elf,
    Pe,
    N64,
    Gba,
}
pub struct Build {
    kind: Source,
    image: PathBuf,
    output: IndexOutput,
    options: IndexBuildOptions,
    links: Vec<(String, PathBuf)>,
    project: Option<PathBuf>,
    base: Option<u64>,
    symbols: Vec<String>,
    entries: Vec<u64>,
}

pub fn num(s: &str) -> u64 {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).expect("hex")
}

impl Build {
    fn new(kind: Source, image: impl AsRef<Path>, out: impl AsRef<Path>) -> Self {
        Self {
            kind,
            image: image.as_ref().to_owned(),
            output: IndexOutput::new(out.as_ref()),
            options: IndexBuildOptions::default(),
            links: vec![],
            base: None,
            symbols: vec![],
            project: None,
            entries: vec![],
        }
    }
    pub fn elf(path: impl AsRef<Path>, out: impl AsRef<Path>) -> Self {
        Self::new(Source::Elf, path, out)
    }
    pub fn pe(path: impl AsRef<Path>, out: impl AsRef<Path>) -> Self {
        Self::new(Source::Pe, path, out)
    }
    pub fn n64(path: impl AsRef<Path>, out: impl AsRef<Path>) -> Self {
        Self::new(Source::N64, path, out)
    }
    pub fn gba(path: impl AsRef<Path>, out: impl AsRef<Path>) -> Self {
        Self::new(Source::Gba, path, out)
    }
    pub fn base(mut self, b: u64) -> Self {
        self.base = Some(b);
        self
    }
    pub fn symbol(mut self, name: &str) -> Self {
        self.symbols.push(name.into());
        self
    }
    pub fn entry(mut self, pc: u64) -> Self {
        self.entries.push(pc);
        self
    }
    pub fn immutable(mut self, range: std::ops::Range<u64>) -> Self {
        self.options.n64_immutable_rodata.push(range);
        self
    }
    pub fn callbacks(mut self) -> Self {
        self.options.import_callbacks = true;
        self
    }
    pub fn exports(mut self) -> Self {
        self.options.index_exports = true;
        self
    }
    pub fn private(mut self) -> Self {
        self.options.private_stack_values = true;
        self
    }
    pub fn mxcsr(mut self) -> Self {
        self.options.assume_default_mxcsr = true;
        self
    }
    pub fn jobs(mut self, n: usize) -> Self {
        self.options.jobs = n;
        self
    }
    pub fn cap(mut self, n: usize) -> Self {
        self.options.max_functions = Some(n);
        self
    }
    pub fn record(mut self) -> Self {
        self.options.replay = Replay::Record;
        self
    }
    pub fn replay(mut self, path: impl AsRef<Path>) -> Self {
        self.options.replay = Replay::From(path.as_ref().to_owned());
        self
    }
    pub fn profile(mut self, path: impl AsRef<Path>) -> Self {
        self.output.profile = Some(path.as_ref().to_owned());
        self
    }
    pub fn project(mut self, path: impl AsRef<Path>) -> Self {
        self.project = Some(path.as_ref().to_owned());
        self
    }
    pub fn link(mut self, pair: &str) -> Self {
        let (k, v) = pair.split_once('=').expect("test library");
        self.links.push((k.into(), v.into()));
        self
    }
    pub fn try_run(mut self) -> ir_sdk::Result<IndexBuildResult> {
        let elf;
        let pe;
        let n64;
        let gba;
        let path = &self.image;
        self.output.sources.push(path.clone());
        macro_rules! bind {
            ($program:expr,$function:ident) => {{
                let p = $program;
                for name in self.symbols {
                    self.options
                        .roots
                        .push(p.function_by_name(&name)?.address());
                }
                for at in self.entries {
                    self.options.roots.push(p.$function(at)?.address());
                }
                IndexBuildRequest::new(p)
            }};
        }
        let bytes = || fs::read(path).expect("fixture bytes");
        let mut r = match self.kind {
            Source::Elf => {
                elf = if let Some(b) = self.base {
                    Program::<Elf64>::from_elf_bytes_at(bytes(), PlacementRequest::at(b))?
                } else {
                    Program::<Elf64>::open_elf(path)?
                };
                bind!(&elf, function)
            }
            Source::Pe => {
                pe = if let Some(b) = self.base {
                    Program::<Pe64>::from_pe_bytes_at(bytes(), PlacementRequest::at(b))?
                } else {
                    Program::<Pe64>::open_pe(path)?
                };
                bind!(&pe, function)
            }
            Source::N64 => {
                n64 = Program::<N64>::open_n64(path)?;
                bind!(&n64, fr0_function)
            }
            Source::Gba => {
                gba = Program::<Gba>::open_gba(path, None)?;
                bind!(&gba, thumb_function)
            }
        };
        r.options = self.options;
        r.links = self.links;
        r.project = self.project;
        r.output = Some(self.output);
        r.build()
    }
    pub fn run(self) -> ir_index::Index {
        self.try_run().expect("build fixture").artifact
    }
    pub fn refused(self, why: &str) {
        match self.try_run() {
            Ok(_) => panic!("expected {why}"),
            Err(e) => assert!(e.to_string().contains(why), "expected {why}: {e}"),
        }
    }
}

pub fn query(index: impl AsRef<Path>, flag: &str, selector: Option<&str>) -> String {
    let mut session = open_index(index).expect("open index");
    let mut out = Vec::new();
    session.query(flag, selector, &mut out).expect("query");
    String::from_utf8(out).expect("query text")
}

pub fn audit(index: impl AsRef<Path>, trace: impl AsRef<Path>) -> serde_json::Value {
    use ir_sdk::index::trace::*;
    let mut s = open_index(index).expect("index");
    let index = s.report_snapshot().expect("snapshot");
    let trace = load_trace(index, trace.as_ref(), None).expect("bind");
    let report = trace_audit(TraceAuditRequest {
        index,
        trace: &trace,
    })
    .expect("audit");
    serde_json::to_value(report).expect("json")
}

pub fn why_with_trace(
    index: &str,
    site: &str,
    trace: Option<&Path>,
    format: ir_sdk::ReportFormat,
) -> String {
    use ir_sdk::index::why::{self, TraceDetail};
    let mut session = open_index(index).expect("index");
    let trace = trace.map(|p| {
        ir_sdk::index::trace::load_trace(session.report_snapshot().expect("index"), p, None)
            .expect("trace")
    });
    let report = why::indexed(
        &mut session,
        None,
        site,
        trace.as_ref(),
        TraceDetail::Observations,
    )
    .expect("indexed why");
    let mut bytes = Vec::new();
    why::write(&mut bytes, report, format, Some(&session)).expect("render");
    String::from_utf8(bytes).expect("text")
}

pub fn why(index: &str, site: &str, format: ir_sdk::ReportFormat) -> String {
    why_with_trace(index, site, None, format)
}

pub fn cached(index: &str, cache: &str, flag: &str, selector: &str) -> String {
    let mut session = ir_sdk::index::open_index_with_cache(index, cache).expect("open cache");
    let mut out = Vec::new();
    session
        .query(flag, Some(selector), &mut out)
        .expect("query");
    String::from_utf8(out).expect("query text")
}
