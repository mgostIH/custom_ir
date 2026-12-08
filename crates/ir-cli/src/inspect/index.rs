use super::{Options, Target};
use arch_common::{Abi, Lifted};
use ir_analysis::{discover::{IndirectResolver, Limits, discover_scoped}, frame::FrameContract, project::Project};
use ir_report::dossier::Image;
use ir_index::{Header, Index, ObjectName, driver::DriverTiming, whole};
use ir_core::provenance::Address;
use ir_passes::MemoryContract;
use ir_sat::{path, resolve::PathSatResolver};
use std::{
    collections::BTreeMap,
    io::Write,
    time::{Duration, Instant},
};

pub(super) fn project_contract(
    project: &Project,
    fallback: FrameContract,
) -> Result<FrameContract, String> {
    if project.manifest.memory_contract() == Some(MemoryContract::PreciseFaults) {
        return Err(
            "project requires precise faults; canonical discovery uses normal memory".into(),
        );
    }
    Ok(project.manifest.frame_contract().unwrap_or(fallback))
}

pub(super) struct Input<'a> {
    pub target: Target,
    pub abi: &'a Abi<'a>,
    pub image: Image<'a>,
    pub roots: BTreeMap<Address, String>,
    pub names: &'a BTreeMap<Address, String>,
    pub objects: Vec<ObjectName>,
    pub start: Instant,
}

pub(super) fn build(
    out: &mut impl Write,
    options: &Options,
    input: Input<'_>,
    mut lift: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
) -> Result<(), String> {
    let Input {
        target,
        abi,
        image,
        mut roots,
        names,
        objects,
        start,
    } = input;
    let sha1 = image.digest.ok_or("index requires an image digest")?;
    let (isa, abi_name) = target.identity();
    let project = options.project.as_ref();
    let mut frame = FrameContract::AbiPrivateLocals;
    let clipped;
    let readonly = if let Some(p) = project {
        p.check_image(sha1, isa, abi_name)?;
        frame = project_contract(p, frame)?;
        roots.extend(p.entries.iter().map(|(&at, name)| (at, name.clone())));
        clipped = p.readonly(image.readonly);
        clipped.as_slice()
    } else {
        image.readonly
    };
    if roots.is_empty() {
        return Err("no admitted function roots for index".into());
    }
    let mut limits = options.limits;
    if !options.index.max_functions_explicit {
        limits.max_functions = usize::MAX;
    }
    let one = Limits {
        max_functions: 1,
        ..limits
    };
    let mut contracts=vec![image.origin.to_owned(),format!("frame={frame:?}; memory=Normal; discovery machine-return recognition is ABI-conditional"),
        "tail calls: a constant transfer to another root or to an address the decoder refuses, with the entry stack pointer and return address in place (the same frame contract), is a call whose continuation returns".into(),
        "canonical L1 outside explicitly listed body replacements; no egglog packs, entry-SP specialization or private-stack promotion; indirect closure only where statically established".into(),
        ir_index::CALL_FACT_SCOPE.into()];
    if options.index_sat_indirect {
        contracts.push("sat_local: bounded exhaustive SAT projection of unresolved local transfers; targets may overapproximate execution".into());
    }
    if let Some(p) = project {
        contracts.extend(
            p.manifest
                .contracts
                .iter()
                .map(|c| format!("project declaration: {c}")),
        );
    }
    let mut build = options.index.build_options(frame, &mut contracts)?;
    let declared = ir_index::driver::declared_bodies(project, abi, &|reg| target.register_width(reg), &mut contracts)?;
    ir_index::driver::proved_receipt_contracts(&options.proved, &mut contracts);
    let header = Header { sha1: sha1.into(), isa: isa.into(), abi: abi_name.into(), view: "canonical".into(), contracts };
    ir_index::driver::header_preflight(&header, project)?;
    build.declared = (!declared.is_empty()).then_some(&declared);
    build.proved = (!options.proved.bodies.is_empty()).then_some(&options.proved.bodies);
    let load_us = start.elapsed().as_micros() as u64;
    let mut decode_time = Duration::ZERO;
    let mut canonical_time = Duration::ZERO;
    let mut resolver = PathSatResolver::new(path::Limits {
        max_blocks: 48,
        max_ops: 384,
        max_gates: 25_000,
        max_calls: 160,
        max_ticks: 2_000_000,
        max_table_cells: 4096,
    }).with_discovery_projection();
    let starts = |at: Address| roots.contains_key(&at);
    let tails = ir_analysis::discover::Tails { starts: &starts, contract: frame };
    let (mut functions, mut profile) =
        whole::build_with_options(&roots, abi, readonly, limits, build, |root| {
            let mut decoder = |scope, at| {
                let start = Instant::now();
                let unit = lift(scope, at);
                decode_time += start.elapsed();
                unit
            };
            let resolver = options.index_sat_indirect.then_some(&mut resolver as &mut dyn IndirectResolver);
            let d = if let Some(p) = project {
                p.discover_with_declared(&[root], abi, readonly, one, &mut decoder, resolver, &options.proved.bodies, tails)?
            } else {
                discover_scoped(&[root], abi, readonly, one, &mut decoder, resolver, tails)?
            };
            canonical_time += d.canonical_time;
            Ok(d)
        })?;
    for f in &mut functions {
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.name.clone_from(name);
        }
    }
    for f in &mut profile.functions {
        if let Some(name) = roots
            .get(&f.entry.into())
            .or_else(|| names.get(&f.entry.into()))
        {
            f.name.clone_from(name);
        }
    }
    let index = Index {
        header,
        functions,
        objects,
        annotations: ir_index::driver::annotations(project),
        version: 0,
    };
    options.index.publish(
        &index,
        &profile,
        DriverTiming {
            load_us,
            decode_us: decode_time.as_micros() as u64,
            canonical_us: canonical_time.as_micros() as u64,
        },
        out,
    )
}
