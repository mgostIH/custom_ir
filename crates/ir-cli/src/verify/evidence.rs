//! Build the JSON verdict from the same decoded inputs and typed certificate as the text report.
use super::cli::{Guest, Input, Options};
use super::load::ElfEntry;
use ir_sat::spec::{BinaryExit, Bus, Byte, Certificate, Contract, CutValue, MemoryWord, Output, Predicate, RegionKind, Source, WordInit};
use serde_json::{Value, json};

#[derive(Clone, Copy, Default)]
pub(super) enum VerificationResult {
    Total(CertificateKind), Partial(CertificateKind), Differential, Replay, Counterexample,
    #[default] Inconclusive,
}

#[derive(Clone, Copy)]
pub(super) enum CertificateKind { SmtUnsat, Drat, Exhaustive, Inductive }

impl From<&Certificate> for CertificateKind {
    fn from(cert: &Certificate) -> Self {
        match cert {
            Certificate::SmtUnsat => Self::SmtUnsat, Certificate::Drat(_) => Self::Drat,
            Certificate::Exhaustive { .. } => Self::Exhaustive, Certificate::Inductive(_) => Self::Inductive,
        }
    }
}

impl CertificateKind {
    fn key(self) -> &'static str {
        match self {
            Self::SmtUnsat => "exact_smt_unsat", Self::Drat => "exact_drat",
            Self::Exhaustive => "exact_exhaustive", Self::Inductive => "exact_inductive",
        }
    }
}

struct Rendering {
    heading: &'static str,
    verdict: &'static str,
    termination: &'static str,
    evidence_kind: &'static str,
}

impl VerificationResult {
    fn rendering(self) -> Rendering {
        match self {
            Self::Total(k) => Rendering {
                heading: "PROVED EQUIVALENT", verdict: "proved_equivalent", termination: "proved", evidence_kind: k.key(),
            },
            Self::Partial(k) => Rendering {
                heading: "PROVED PARTIAL", verdict: "proved_partial", termination: "not_proved", evidence_kind: k.key(),
            },
            Self::Differential => Rendering {
                heading: "DIFFERENTIAL PASSED", verdict: "differential_passed", termination: "not_applicable", evidence_kind: "differential",
            },
            Self::Replay => Rendering {
                heading: "REPLAY MATCH", verdict: "replay_match", termination: "not_applicable", evidence_kind: "replay",
            },
            Self::Counterexample => Rendering {
                heading: "COUNTEREXAMPLE", verdict: "counterexample", termination: "not_applicable", evidence_kind: "counterexample",
            },
            Self::Inconclusive => Rendering {
                heading: "INCONCLUSIVE", verdict: "inconclusive", termination: "not_proved", evidence_kind: "inconclusive",
            },
        }
    }

    pub(super) fn heading(self) -> &'static str { self.rendering().heading }

    pub(super) fn write_json(self, record: &mut Value) {
        let rendering = self.rendering();
        record["verdict"] = rendering.verdict.into();
        record["termination"] = rendering.termination.into();
        record["evidence_kind"] = rendering.evidence_kind.into();
    }
}

pub(super) fn header(options: &Options<'_>) -> Value {
    let (subject, view) = match &options.input {
        Input::Files { guest, spec, contract } => {
            let (source, view) = match guest {
                Guest::Ir(path) => (json!({"ir":path}), "supplied_ir"),
                Guest::Fixture => (json!({"fixture":true,"entry":super::load::FIXTURE_ENTRY}), "l0"),
                Guest::Raw { rom, entry } => (json!({"rom":rom,"entry":entry.address().pc,"context":entry.address().context.0}), "l0"),
                Guest::StackElf { elf, symbol } => (json!({"elf":elf,"entry":symbol}), "stack_return_receipt"),
                Guest::Elf { elf, rom, entry, mode } => (json!({"elf":elf,"rom":rom,"entry":match entry {
                    ElfEntry::Symbol(name) => json!(name), ElfEntry::Address(addr) => json!(addr.code().address().pc),
                },"context":mode.map(|c| c.0)}), "l0"),
            };
            (json!({"guest":source,"spec":spec,"contract":contract}), view)
        }
        Input::Demo { name, real, mutant, .. } => (json!({"demo":name,"real":real.is_some(),"mutant":mutant}), super::demo::domain(name, options.aligned).map_or("demo", |(_, layer)| layer)),
    };
    json!({"format":"custom-ir-verify-v2", "subject":subject,
        "view":if options.callee_summary.is_some() { "composed_l1" } else { view },
        "aligned_loads":options.aligned, "callee_summary":options.callee_summary,
        "observation":"contract_outputs_preserved_registers_and_ordered_stores", "artifacts":{}})
}

fn bus(b: Bus) -> &'static str { match b { Bus::Flat => "flat", Bus::Gba => "gba" } }
fn word(w: MemoryWord) -> Value {
    json!({"address":w.address,"width":w.width.bits(),"endian":match w.endian { ir_core::ast::Endian::Little=>"le",ir_core::ast::Endian::Big=>"be" }})
}
fn output(o: Output) -> Value { match o {
    Output::Return(n)=>json!({"return":n}), Output::Register(id)=>json!({"register":id.0}), Output::Memory(w)=>json!({"memory":word(w)})
} }
fn source(s: &Source) -> Value { match s {
    Source::Constant(v)=>json!({"constant":format!("{v}:{}", v.width())}), Source::Register(id)=>json!({"register":id.0}), Source::Memory(w)=>json!({"memory":word(*w)})
} }

fn cut(v: CutValue) -> Value {
    match v {
        CutValue::Entry(r) => json!({"entry": r.0}), CutValue::Register(r) => json!({"register": r.0}),
        CutValue::Param(i) => json!({"param": i}), CutValue::Memory(w) => json!({"memory": word(w)}),
        CutValue::EntryMemory(w) => json!({"entry_memory": word(w)}),
    }
}

fn predicate(p: &Predicate) -> Value {
    json!({"ir":p.function.to_string(), "args":p.args.iter().copied().map(cut).collect::<Vec<_>>()})
}

fn byte_runs(bytes: &[Byte]) -> Vec<Value> {
    use std::fmt::Write as _;
    bytes.chunk_by(|a, b| a == b || a.free == 0 && b.free == 0).map(|s| {
        if s[0].free == 0 && !s.iter().all(|b| b.value == s[0].value) {
            let mut hex = String::with_capacity(s.len() * 2);
            for byte in s { write!(hex, "{:02x}", byte.value).expect("String write"); }
            json!({"hex":hex})
        } else {
            json!({"fill":{"value":s[0].value,"free":s[0].free,"count":s.len()}})
        }
    }).collect()
}

/// SHA-1 over compact UTF-8 JSON, sorted object keys, no trailing LF.
/// The schema uses only integers, strings, bools, arrays, objects and null.
pub(super) fn contract_sha1(contract: &Value) -> String {
    let bytes = serde_json::to_vec(contract).expect("JSON value is serializable");
    crate::n64::dossier::sha1_hex(arch_common::image_sha1(&bytes))
}

pub(super) fn contract(c: &Contract) -> Value {
    let registers = c.registers.iter().map(|(r, v)| json!({"id":r.0,"init":match v {
        WordInit::Fixed(b)=>json!({"fixed":format!("{b}:{}",b.width())}),
        WordInit::Range {width,lo,hi}=>json!({"range":{"width":width.bits(),"lo":lo,"hi":hi}}),
    }})).collect::<Vec<_>>();
    let regions = c.regions.iter().map(|r| json!({"base":r.base,"kind":match r.kind {
        RegionKind::Ram=>"ram", RegionKind::ObservedRam=>"observed_ram", RegionKind::ReadOnly=>"read_only", RegionKind::MmioWrite=>"mmio_write",
    },"bytes":byte_runs(&r.bytes)})).collect::<Vec<_>>();
    let mut value = json!({"registers":registers,"regions":regions,"preserved":c.preserved.iter().map(|r| r.0).collect::<Vec<_>>(),
        "binary_bus":bus(c.binary_bus),"spec_bus":bus(c.spec_bus),"binary_exit":match c.binary_exit {
            BinaryExit::Return=>json!("return"), BinaryExit::Indirect(a)=>json!({"indirect":{"address":a.pc,"context":a.context.0}}),
        },"binary_args":c.binary_args.iter().map(source).collect::<Vec<_>>(),"spec_args":c.spec_args.iter().map(source).collect::<Vec<_>>(),
        "outputs":c.outputs.iter().map(|&(b,s)| json!({"binary":output(b),"spec":output(s)})).collect::<Vec<_>>(),
        "loops":c.loops.iter().map(|l| json!({"header":l.header,"invariant":predicate(&l.invariant),
            "extra":l.extra.iter().map(predicate).collect::<Vec<_>>(),
            "variant":l.variant.as_ref().map(|m|json!({"ir":m.function.to_string(),"args":m.args.iter().copied().map(cut).collect::<Vec<_>>(),"signed":m.signed})),
            "split":l.split.as_ref().map(|s|json!({"value":cut(s.value),"cases":s.cases}))})).collect::<Vec<_>>()});
    value.sort_all_objects();
    value
}
