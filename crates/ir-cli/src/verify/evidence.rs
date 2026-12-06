//! Build the JSON verdict from the same decoded inputs and typed certificate as the text report.
use super::cli::{Guest, Input, Options};
use super::load::ElfEntry;
use ir_sat::spec::{BinaryExit, Bus, Certificate, Contract, MemoryWord, Output, RegionKind, Source, WordInit};
use serde_json::{Value, json};

#[derive(Default)]
pub(super) enum Decision {
    Total(&'static str), Partial(&'static str), Differential, Replay, Counterexample,
    #[default] Inconclusive,
}

pub(super) fn certificate(cert: &Certificate) -> &'static str {
    match cert {
        Certificate::SmtUnsat => "exact_smt_unsat", Certificate::Drat(_) => "exact_drat",
        Certificate::Exhaustive { .. } => "exact_exhaustive", Certificate::Inductive(_) => "exact_inductive",
    }
}

impl Decision {
    pub fn fields(&self) -> (&'static str, &'static str, &'static str) {
        match self {
            Self::Total(k) => ("proved_equivalent", "proved", k), Self::Partial(k) => ("proved_partial", "not_proved", k),
            Self::Differential => ("differential_passed", "not_applicable", "differential"),
            Self::Replay => ("replay_match", "not_applicable", "replay"),
            Self::Counterexample => ("counterexample", "not_applicable", "counterexample"),
            Self::Inconclusive => ("inconclusive", "not_proved", "inconclusive"),
        }
    }
}

pub(super) fn header(options: &Options<'_>) -> Value {
    let (subject, view) = match &options.input {
        Input::Files { guest, spec, contract } => {
            let (source, view) = match guest {
                Guest::Ir(path) => (json!({"ir":path}), "supplied_ir"),
                Guest::Fixture => (json!({"fixture":true,"entry":super::load::FIXTURE_ENTRY}), "l0"),
                Guest::Raw { rom, entry, mode } => (json!({"rom":rom,"entry":entry,"context":mode.0}), "l0"),
                Guest::Elf { elf, rom, entry, mode } => (json!({"elf":elf,"rom":rom,"entry":match entry {
                    ElfEntry::Symbol(name) => json!(name), ElfEntry::Address(addr) => json!(addr),
                },"context":mode.map(|c| c.0)}), "l0"),
            };
            (json!({"guest":source,"spec":spec,"contract":contract}), view)
        }
        Input::Demo { name, real, mutant, .. } => (json!({"demo":name,"real":real.is_some(),"mutant":mutant}), super::demo::domain(name, options.aligned).map_or("demo", |(_, layer)| layer)),
    };
    json!({"format":"custom-ir-verify-v1", "subject":subject,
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

pub(super) fn contract(c: &Contract) -> Value {
    let registers = c.registers.iter().map(|(r, v)| json!({"id":r.0,"init":match v {
        WordInit::Fixed(b)=>json!({"fixed":format!("{b}:{}",b.width())}),
        WordInit::Range {width,lo,hi}=>json!({"range":{"width":width.bits(),"lo":lo,"hi":hi}}),
    }})).collect::<Vec<_>>();
    let regions = c.regions.iter().map(|r| json!({"base":r.base,"kind":match r.kind {
        RegionKind::Ram=>"ram", RegionKind::ObservedRam=>"observed_ram", RegionKind::ReadOnly=>"read_only", RegionKind::MmioWrite=>"mmio_write",
    },"bytes":r.bytes.chunk_by(|a,b| a==b).map(|s| json!({"fill":{"value":s[0].value,"free":s[0].free,"count":s.len()}})).collect::<Vec<_>>() })).collect::<Vec<_>>();
    json!({"registers":registers,"regions":regions,"preserved":c.preserved.iter().map(|r| r.0).collect::<Vec<_>>(),
        "binary_bus":bus(c.binary_bus),"spec_bus":bus(c.spec_bus),"binary_exit":match c.binary_exit {
            BinaryExit::Return=>json!("return"), BinaryExit::Indirect(a)=>json!({"indirect":{"address":a.pc,"context":a.context.0}}),
        },"binary_args":c.binary_args.iter().map(source).collect::<Vec<_>>(),"spec_args":c.spec_args.iter().map(source).collect::<Vec<_>>(),
        "outputs":c.outputs.iter().map(|&(b,s)| json!({"binary":output(b),"spec":output(s)})).collect::<Vec<_>>(),
        "cut_points":c.loops.iter().map(|l| json!({"header":l.header,"has_measure":l.variant.is_some()})).collect::<Vec<_>>()})
}
