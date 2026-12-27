//! Presentation of already checked evidence. Records do not confer proof authority.
use ir_sat::receipt::{Admission, CallPlan, ExactMethod, Plan, wire};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Contract, CutValue, MemoryWord, Output, Predicate, ProofScope,
    RegionKind, Source, WordInit,
};
pub use ir_workbench::claim::receipts::{
    DEFAULT_MXCSR, binding_report, binding_rows, hex, node, refusal,
};
use serde_json::{Value, json};

#[derive(Default)]
pub enum VerificationResult {
    Exact(ProofScope),
    Differential,
    Replay,
    Counterexample,
    #[default]
    Inconclusive,
}

fn evidence_key(method: ExactMethod) -> &'static str {
    match method {
        ExactMethod::ExactSmtUnsat => "exact_smt_unsat",
        ExactMethod::ExactSatDrat => "exact_drat",
        ExactMethod::ExactExhaustive => "exact_exhaustive",
        ExactMethod::ExactInductive => "exact_inductive",
    }
}

#[test]
fn conditional_total_and_partial_verdicts_identify_their_premises() {
    use ir_core::ast::Width;
    use ir_sat::receipt::PremiseId;
    use ir_sat::receipt::{Axiom, PureSymbol, SymbolId};
    let id = PremiseId::declaration(&Axiom::Pure(PureSymbol {
        id: SymbolId::new(1, 2),
        arguments: Box::new([Width::B8]),
        results: Box::new([Width::B1]),
    }));
    use ir_sat::receipt::Termination;
    for (termination, method) in [
        (Termination::Total, ExactMethod::ExactSatDrat),
        (Termination::Partial, ExactMethod::ExactSmtUnsat),
    ] {
        let result = VerificationResult::Exact(ProofScope {
            method,
            termination,
            premises: [id].into(),
            entry: ir_sat::spec::EntryScope::Contract,
        });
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
            Self::Exact(scope) => Rendering {
                heading: match (scope.is_total(), scope.is_conditional()) {
                    (true, false) => "PROVED EQUIVALENT",
                    (true, true) => "PROVED EQUIVALENT (Conditional)",
                    (false, false) => "PROVED PARTIAL",
                    (false, true) => "PROVED PARTIAL (Conditional)",
                },
                verdict: if scope.is_total() {
                    "proved_equivalent"
                } else {
                    "proved_partial"
                },
                termination: if scope.is_total() { "Total" } else { "Partial" },
                evidence_kind: evidence_key(scope.method),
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

    pub fn heading(&self) -> &'static str {
        self.rendering().heading
    }

    pub fn write_json(&self, record: &mut Value) {
        let rendering = self.rendering();
        record["verdict"] = rendering.verdict.into();
        record["termination"] = rendering.termination.into();
        record["evidence_kind"] = rendering.evidence_kind.into();
        match self {
            Self::Exact(scope) => {
                record["exact_method"] = format!("{:?}", scope.method).into();
                record["premises"] = if scope.is_conditional() {
                    "Conditional"
                } else {
                    "Closed"
                }
                .into();
                record["premise_ids"] = scope
                    .premises
                    .iter()
                    .map(|p| Value::from(hex(p.key().bytes())))
                    .collect();
                if scope.entry == ir_sat::spec::EntryScope::FixedStackAndLink {
                    record["entry_scope"] = "FixedStackAndLink".into();
                }
            }
            Self::Counterexample | Self::Replay => {
                record["witness_provenance"] = "ReplayedOriginalBodies".into()
            }
            Self::Differential => record["proof_kind"] = "EmpiricalSample".into(),
            Self::Inconclusive => {
                if record.get("reason").is_some() {
                    record["witness_provenance"] = "Abstract".into();
                }
            }
        }
    }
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

pub fn contract(c: &Contract) -> Value {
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
    let pred_json = |p: &ir_sat::receipt::Predicate| {
        json!({"ir":p.body().function().to_string(),"arguments":p.arguments().iter().map(|arg| match arg {
        ir_sat::receipt::ValueSource::Register { when,reg } => json!({"snapshot":format!("{when:?}"),"register":reg.0}),
        ir_sat::receipt::ValueSource::Bytes { when,range,endian } => json!({"snapshot":format!("{when:?}"),"range":range,"endian":endian}),
        ir_sat::receipt::ValueSource::Parameter(n) => json!({"parameter":n}),
        ir_sat::receipt::ValueSource::Constant(v) => json!({"constant":format!("{v}:{}",v.width())}),
    }).collect::<Vec<_>>()})
    };
    if let Some(req) = &c.requires {
        let items: Vec<_> = req
            .conjuncts
            .iter()
            .filter_map(|r| match r {
                ir_sat::receipt::Requirement::Predicate(p) => Some(pred_json(p)),
                ir_sat::receipt::Requirement::Mapped { .. }
                | ir_sat::receipt::Requirement::Aligned { .. }
                | ir_sat::receipt::Requirement::NonWrapping(_)
                | ir_sat::receipt::Requirement::Disjoint(..)
                | ir_sat::receipt::Requirement::StackCongruent
                | ir_sat::receipt::Requirement::ValidReturnToken
                | ir_sat::receipt::Requirement::Immutable { .. } => None,
            })
            .collect();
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

pub fn checked(
    plan: &Plan,
    out: &mut impl std::io::Write,
    record: &mut Option<Value>,
) -> std::io::Result<()> {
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
            writeln!(
                out,
                "Checked NormalReturns {:#x}: projection of {:?} {term:?} Closed proof={}",
                at.pc,
                evidence.method(),
                hex(evidence.root().bytes())
            )?;
            nodes.push(projected);
        }
    }
    if let Some(record) = record {
        record["proof_dag"] = json!({"format":wire::DAG,"nodes":nodes,"roots":plan.roots().iter().map(|k|hex(k.bytes())).collect::<Vec<_>>()});
    }
    Ok(())
}
pub fn applications(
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
