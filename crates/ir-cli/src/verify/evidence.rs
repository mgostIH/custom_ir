//! Build the JSON verdict from the same decoded inputs and typed certificate as the text report.
use super::cli::{Guest, Input, Options};
use super::load::ElfEntry;
use ir_sat::receipt::{Admission, CallPlan, Evidence, Plan, PremiseId, Refusal, wire};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Certificate, Contract, CutValue, MemoryWord, Output, Predicate, RegionKind, Source, WordInit,
};
use serde_json::{Value, json};

#[derive(Default)]
pub(super) enum VerificationResult {
    Total(CertificateKind, Box<[PremiseId]>),
    Partial(CertificateKind, Box<[PremiseId]>),
    Differential,
    Replay,
    Counterexample,
    #[default]
    Inconclusive,
}

#[derive(Clone, Copy)]
pub(super) enum CertificateKind {
    SmtUnsat,
    Drat,
    Exhaustive,
    Inductive,
}

impl From<&Certificate> for CertificateKind {
    fn from(cert: &Certificate) -> Self {
        match cert {
            Certificate::SmtUnsat => Self::SmtUnsat,
            Certificate::Drat(_) => Self::Drat,
            Certificate::Exhaustive { .. } => Self::Exhaustive,
            Certificate::Inductive(_) => Self::Inductive,
        }
    }
}

impl CertificateKind {
    fn key(self) -> &'static str {
        match self {
            Self::SmtUnsat => "exact_smt_unsat",
            Self::Drat => "exact_drat",
            Self::Exhaustive => "exact_exhaustive",
            Self::Inductive => "exact_inductive",
        }
    }
}

#[test]
fn conditional_total_and_partial_verdicts_identify_their_premises() {
    use ir_core::ast::Width;
    use ir_sat::receipt::{Axiom, PureSymbol, SymbolId};
    let id = PremiseId::declaration(&Axiom::Pure(PureSymbol {
        id: SymbolId::new(1,2), arguments: Box::new([Width::B8]), results: Box::new([Width::B1]),
    }));
    for result in [VerificationResult::Total(CertificateKind::Drat, Box::new([id])),
        VerificationResult::Partial(CertificateKind::SmtUnsat, Box::new([id]))] {
        let mut record = json!({});
        result.write_json(&mut record);
        assert_eq!(record["premises"], "Conditional");
        assert_eq!(record["premise_ids"], json!([hex(id.key().bytes())]));
        assert!(result.heading().contains("Conditional"));
    }
}

struct Rendering {
    heading: &'static str,
    verdict: &'static str,
    termination: &'static str,
    evidence_kind: &'static str,
}

impl VerificationResult {
    fn rendering(&self) -> Rendering {
        match self {
            Self::Total(k, premises) => Rendering {
                heading: if premises.is_empty() { "PROVED EQUIVALENT" } else { "PROVED EQUIVALENT (Conditional)" },
                verdict: "proved_equivalent",
                termination: "proved",
                evidence_kind: k.key(),
            },
            Self::Partial(k, premises) => Rendering {
                heading: if premises.is_empty() { "PROVED PARTIAL" } else { "PROVED PARTIAL (Conditional)" },
                verdict: "proved_partial",
                termination: "not_proved",
                evidence_kind: k.key(),
            },
            Self::Differential => Rendering {
                heading: "DIFFERENTIAL PASSED",
                verdict: "differential_passed",
                termination: "not_applicable",
                evidence_kind: "differential",
            },
            Self::Replay => Rendering {
                heading: "REPLAY MATCH",
                verdict: "replay_match",
                termination: "not_applicable",
                evidence_kind: "replay",
            },
            Self::Counterexample => Rendering {
                heading: "COUNTEREXAMPLE",
                verdict: "counterexample",
                termination: "not_applicable",
                evidence_kind: "counterexample",
            },
            Self::Inconclusive => Rendering {
                heading: "INCONCLUSIVE",
                verdict: "inconclusive",
                termination: "not_proved",
                evidence_kind: "inconclusive",
            },
        }
    }

    pub(super) fn heading(&self) -> &'static str {
        self.rendering().heading
    }

    pub(super) fn write_json(&self, record: &mut Value) {
        let rendering = self.rendering();
        record["verdict"] = rendering.verdict.into();
        record["termination"] = rendering.termination.into();
        record["evidence_kind"] = rendering.evidence_kind.into();
        match self {
            Self::Total(k, premises) | Self::Partial(k, premises) => {
                record["termination"] = if matches!(self, Self::Total(..)) {
                    "Total"
                } else {
                    "Partial"
                }
                .into();
                record["exact_method"] = match k {
                    CertificateKind::SmtUnsat => "ExactSmtUnsat",
                    CertificateKind::Drat => "ExactSatDrat",
                    CertificateKind::Exhaustive => "ExactExhaustive",
                    CertificateKind::Inductive => "ExactInductive",
                }
                .into();
                record["premises"] = if premises.is_empty() { "Closed" } else { "Conditional" }.into();
                record["premise_ids"] = premises.iter().map(|p| Value::from(hex(p.key().bytes()))).collect();
            }
            Self::Counterexample | Self::Replay => record["witness_provenance"] = "ReplayedOriginalBodies".into(),
            Self::Differential => record["proof_kind"] = "EmpiricalSample".into(),
            Self::Inconclusive => {
                if record.get("reason").is_some() {
                    record["witness_provenance"] = "Abstract".into();
                }
            }
        }
    }
}

pub(crate) const DEFAULT_MXCSR: &str =
    "MXCSR & !0x603f == 0x1f80 at every modeled SSE operation, including callees; rounding and sticky flags remain dynamic";

pub(super) fn header(options: &Options<'_>) -> Value {
    let (subject, view) = match &options.input {
        Input::Files { guest, spec, contract } => {
            let (source, view) = match guest {
                Guest::Ir(path) => (json!({"ir":path}), "supplied_ir"),
                Guest::Fixture => (json!({"fixture":true,"entry":super::load::FIXTURE_ENTRY}), "l0"),
                Guest::Raw { rom, entry } => (
                    json!({"rom":rom,"entry":entry.address().pc,"context":entry.address().context.0}),
                    "l0",
                ),
                Guest::StackElf { elf, entry } => (json!({"elf":elf,"entry":match entry {
                    super::cli::StackEntry::Symbol(name) => json!(name),
                    super::cli::StackEntry::Pc(pc) => json!(pc),
                }}), "x86_64_elf"),
                Guest::Pe { pe, entry } => (json!({"pe":pe,"entry":match entry {
                    super::cli::StackEntry::Symbol(name) => json!(name),
                    super::cli::StackEntry::Pc(pc) => json!(pc),
                }}), "win64_pe"),
                Guest::N64 { n64, entry } => (json!({"n64":n64,"entry":entry}), "n64_o32"),
                Guest::Elf { elf, rom, entry, mode } => (
                    json!({"elf":elf,"rom":rom,"entry":match entry {
                    ElfEntry::Symbol(name) => json!(name), ElfEntry::Address(addr) => json!(addr.code().address().pc),
                },"context":mode.map(|c| c.0)}),
                    "l0",
                ),
            };
            (json!({"guest":source,"spec":spec,"contract":contract}), view)
        }
        Input::Demo { name, real, mutant, .. } => (
            json!({"demo":name,"real":real.is_some(),"mutant":mutant}),
            super::demo::domain(name, options.aligned).map_or("demo", |(_, layer)| layer),
        ),
    };
    json!({"format":wire::REPORT, "subject":subject,
        "view":if options.callee_summary.is_some() { "original_machine_calls" } else { view },
        "aligned_loads":options.aligned, "callee_summary":options.callee_summary,
        "assume_default_mxcsr":options.mxcsr, "mxcsr_premise":options.mxcsr.then_some(DEFAULT_MXCSR),
        "observation":"contract_outputs_preserved_registers_and_ordered_stores", "artifacts":{}})
}

fn bus(b: Bus) -> &'static str {
    match b {
        Bus::Flat => "flat",
        Bus::Gba => "gba",
    }
}
fn coordinate(span: ir_sat::spec::ByteSpan) -> Value {
    use ir_sat::spec::Base;
    match span.base {
        Base::Absolute(a) => json!(a.checked_add_signed(span.displacement)),
        Base::EntryReg(r) => json!({"entry_reg":r.0,"displacement":span.displacement}),
        Base::EntrySp => json!({"entry_sp":span.displacement}),
    }
}
fn word(w: MemoryWord) -> Value {
    json!({"address":coordinate(w.span),"width":w.span.len.get()*8,"endian":match w.endian { ir_core::ast::Endian::Little=>"le",ir_core::ast::Endian::Big=>"be" }})
}
fn output(o: Output) -> Value {
    match o {
        Output::Return(n) => json!({"return":n}),
        Output::Register(id) => json!({"register":id.0}),
        Output::Memory(w) => json!({"memory":word(w)}),
    }
}
fn source(s: &Source) -> Value {
    match s {
        Source::Constant(v) => json!({"constant":format!("{v}:{}", v.width())}),
        Source::Register(id) => json!({"register":id.0}),
        Source::Memory(w) => json!({"memory":word(*w)}),
    }
}

fn cut(v: CutValue) -> Value {
    match v {
        CutValue::Entry(r) => json!({"entry": r.0}),
        CutValue::Register(r) => json!({"register": r.0}),
        CutValue::Param(i) => json!({"param": i}),
        CutValue::Memory(w) => json!({"memory": word(w)}),
        CutValue::EntryMemory(w) => json!({"entry_memory": word(w)}),
    }
}

fn predicate(p: &Predicate) -> Value {
    json!({"ir":p.function.to_string(), "args":p.args.iter().copied().map(cut).collect::<Vec<_>>()})
}

fn byte_runs(bytes: &[Byte]) -> Vec<Value> {
    use std::fmt::Write as _;
    bytes
        .chunk_by(|a, b| a == b || a.free == 0 && b.free == 0)
        .map(|s| {
            if s[0].free == 0 && !s.iter().all(|b| b.value == s[0].value) {
                let mut hex = String::with_capacity(s.len() * 2);
                for byte in s {
                    write!(hex, "{:02x}", byte.value).expect("String write");
                }
                json!({"hex":hex})
            } else {
                json!({"fill":{"value":s[0].value,"free":s[0].free,"count":s.len()}})
            }
        })
        .collect()
}

pub(super) fn contract(c: &Contract) -> Value {
    let registers = c
        .registers
        .iter()
        .map(|(r, v)| {
            json!({"id":r.0,"init":match v {
                WordInit::Full(width)=>json!({"full":width.bits()}),
                WordInit::Fixed(b)=>json!({"fixed":format!("{b}:{}",b.width())}),
                WordInit::Range {lo,hi}=>{
                    let fmt = |b: &ir_core::ast::Bits| {
                        if b.width().bits() <= 64 { json!(b.low_u64()) } else { json!(format!("{b}")) }
                    };
                    json!({"range":{"width":lo.width().bits(),"lo":fmt(lo),"hi":fmt(hi)}})
                },
            }})
        })
        .collect::<Vec<_>>();
    let regions = c.regions.iter().map(|r| json!({"base":coordinate(r.span),"kind":match r.kind {
        RegionKind::Ram=>"ram", RegionKind::ObservedRam=>"observed_ram", RegionKind::ReadOnly=>"read_only", RegionKind::MmioWrite=>"mmio_write",
    },"bytes":byte_runs(&r.bytes)})).collect::<Vec<_>>();
    let mut value = json!({"registers":registers,"regions":regions,"preserved":c.preserved.iter().map(|r| r.0).collect::<Vec<_>>(),
        "binary_bus":bus(c.binary_bus),"spec_bus":bus(c.spec_bus),"binary_exit":match c.binary_exit {
            BinaryExit::Return=>json!("return"), BinaryExit::MachineReturn=>json!("machine_return"),
            BinaryExit::Indirect(a)=>json!({"indirect":{"address":a.pc,"context":a.context.0}}),
        },"binary_args":c.binary_args.iter().map(source).collect::<Vec<_>>(),"spec_args":c.spec_args.iter().map(source).collect::<Vec<_>>(),
        "outputs":c.outputs.iter().map(|&(b,s)| json!({"binary":output(b),"spec":output(s)})).collect::<Vec<_>>(),
        "loops":c.loops.iter().map(|l| json!({"header":l.header,"invariant":predicate(&l.invariant),
            "extra":l.extra.iter().map(predicate).collect::<Vec<_>>(),
            "variant":l.variant.as_ref().map(|m|json!({"ir":m.function.to_string(),"args":m.args.iter().copied().map(cut).collect::<Vec<_>>(),"signed":m.signed})),
            "split":l.split.as_ref().map(|s|json!({"value":cut(s.value),"cases":s.cases}))})).collect::<Vec<_>>()});
    let pred_json = |p: &ir_sat::receipt::Predicate| json!({"ir":p.body().function().to_string(),"arguments":p.arguments().iter().map(|arg| match arg {
        ir_sat::receipt::ValueSource::Register { when,reg } => json!({"snapshot":format!("{when:?}"),"register":reg.0}),
        ir_sat::receipt::ValueSource::Bytes { when,range,endian } => json!({"snapshot":format!("{when:?}"),"range":range,"endian":endian}),
        ir_sat::receipt::ValueSource::Parameter(n) => json!({"parameter":n}),
        ir_sat::receipt::ValueSource::Constant(v) => json!({"constant":format!("{v}:{}",v.width())}),
    }).collect::<Vec<_>>()});
    if let Some(req) = &c.requires {
        let items: Vec<_> = req.conjuncts.iter().filter_map(|r| match r {
            ir_sat::receipt::Requirement::Predicate(p) => Some(pred_json(p)),
            ir_sat::receipt::Requirement::Mapped { .. }
            | ir_sat::receipt::Requirement::Aligned { .. }
            | ir_sat::receipt::Requirement::NonWrapping(_)
            | ir_sat::receipt::Requirement::Disjoint(..)
            | ir_sat::receipt::Requirement::StackCongruent
            | ir_sat::receipt::Requirement::ValidReturnToken
            | ir_sat::receipt::Requirement::Immutable { .. } => None,
        }).collect();
        if !items.is_empty() {
            value["requires"] = json!(items);
        }
    }
    if let Some(p) = &c.postcondition {
        value["postcondition"] = pred_json(p);
    }
    value.sort_all_objects();
    value
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(text, "{b:02x}").expect("string");
    }
    text
}

pub(crate) fn refusal(reason: Option<&Refusal>, message: &str) -> Value {
    let (kind, detail) = match reason {
        Some(Refusal::Invalid(s)) => ("Invalid".into(), s.clone()),
        Some(Refusal::Io(s)) => ("Io".into(), s.clone()),
        Some(Refusal::Budget(s)) => ("Budget".into(), (*s).to_string()),
        Some(other) => (format!("{other:?}"), other.to_string()),
        None => ("Invalid".into(), message.to_string()),
    };
    json!({"kind":kind,"detail":detail})
}

pub(crate) fn node<T>(e: &Evidence<T>) -> Value {
    json!({"method":format!("{:?}",e.method()),"proof":hex(e.root().bytes()),
        "mxcsr_premise":e.premises().contains(&PremiseId::default_mxcsr()).then_some(DEFAULT_MXCSR),
        "premise_ids":e.premises().iter().map(|p|hex(p.key().bytes())).collect::<Vec<_>>(),
        "dependencies":e.dependencies().iter().map(|d|json!({"subject":hex(d.subject.bytes()),"claim":hex(d.claim.bytes()),"proof":hex(d.proof.bytes()),"site":d.site.map(|s|format!("{s:?}"))})).collect::<Vec<_>>(),
        "obligations":e.obligations().iter().map(|o|json!({"id":hex(o.id.key().bytes()),"kind":format!("{:?}",o.kind),"source":o.source.map(|b|b.0),"destination":o.destination.map(|b|b.0),"case":o.case})).collect::<Vec<_>>()})
}
pub(super) fn checked(plan: &Plan, out: &mut impl std::io::Write, record: &mut Option<Value>) -> std::io::Result<()> {
    let mut nodes = Vec::new();
    for (at, r) in plan.entries() {
        let (trust, mut n) = match r {
            Admission::Closed(c) => ("Closed", node(c.evidence())),
            Admission::Conditional(c) => ("Conditional", node(c.evidence())),
        };
        let s = r.statement();
        let kind = "Executable";
        let term = s.claim().exits.termination;
        n["entry"] = json!({"context":at.context.0,"pc":at.pc});
        n["subject"] = hex(s.subject().id().bytes()).into();
        n["claim"] = hex(s.id().bytes()).into();
        n["premises"] = trust.into();
        n["termination"] = format!("{term:?}").into();
        n["kind"] = kind.into();
        writeln!(
            out,
            "Checked {kind} {:#x}: {:?} {term:?} {trust} proof={}",
            at.pc,
            r.method(),
            hex(r.root().bytes())
        )?;
        nodes.push(n);
        if let Some(relation) = plan.postcondition(at) {
            let evidence = relation.evidence();
            let mut projected = node(evidence);
            projected["entry"] = json!({"context":at.context.0,"pc":at.pc});
            projected["subject"] = hex(relation.statement().subject().id().bytes()).into();
            projected["claim"] = hex(relation.statement().id().bytes()).into();
            projected["premises"] = "Closed".into();
            projected["termination"] = format!("{term:?}").into();
            projected["kind"] = "NormalReturns".into();
            projected["derivation"] = "StructuralProjection".into();
            writeln!(out, "Checked NormalReturns {:#x}: projection of {:?} {term:?} Closed proof={}",
                at.pc, evidence.method(), hex(evidence.root().bytes()))?;
            nodes.push(projected);
        }
    }
    if let Some(record) = record {
        record["proof_dag"] = json!({"format":wire::DAG,"nodes":nodes,"roots":plan.roots().iter().map(|k|hex(k.bytes())).collect::<Vec<_>>()});
    }
    Ok(())
}
pub(super) fn applications(
    calls: &CallPlan,
    out: &mut impl std::io::Write,
    record: &mut Option<Value>,
) -> std::io::Result<()> {
    let mut rows = Vec::new();
    for d in calls.decisions() {
        writeln!(
            out,
            "Application: {:#x} invocation={} (guarded, original complement)",
            d.target.pc,
            hex(d.invocation.bytes())
        )?;
        rows.push(json!({"target":d.target.pc,"context":d.target.context.0,"invocation":hex(d.invocation.bytes()),"claim":d.applied.map(|k|hex(k.bytes())),"proof":d.proof.map(|k|hex(k.bytes())),"discharged":d.discharged,"complement":"original"}));
    }
    if let Some(record) = record {
        record["applications"] = rows.into();
    }
    Ok(())
}
