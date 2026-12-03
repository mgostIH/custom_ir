//! Inspect one guest address space; hardware mode also replays captured observations.
use std::{collections::BTreeMap, path::Path};

use arch_common::{Abi, Lifted};
use ir_analysis::{
    analyze_with_readonly,
    discover::{Limits, discover},
    dossier::{Image, Input, IrView, Supplements},
    frame::FrameContract,
};
use ir_core::provenance::Address;
use ir_passes::MemoryContract;
use ir_sat::resolve::PathSatResolver;

#[path = "inspect/dossier.rs"]
mod dossier;
#[path = "inspect/fixture.rs"]
mod fixture;
#[path = "inspect/hybrid.rs"]
mod hybrid;
#[path = "inspect/real.rs"]
mod real;
#[path = "inspect/report.rs"]
mod report;
#[path = "inspect/target.rs"]
mod target;

fn inspect(
    label: &str,
    abi: &Abi<'_>,
    names: &BTreeMap<Address, String>,
    roots: &[Address],
    readonly: &[(u64, &[u8])],
    dossier: Option<(target::Target, Image<'_>)>,
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<(), String> {
    let limits = Limits::default();
    let frame = FrameContract::AbiPrivateLocals;
    let discovered = discover(
        roots,
        abi,
        readonly,
        limits,
        decode,
        Some(&mut PathSatResolver::default()),
    )?;
    let analysis = analyze_with_readonly(
        &discovered.functions, abi, 100_000, &discovered.provenance, frame, readonly,
    )?;
    if let Some((target, image)) = dossier {
        return dossier::write(
            &mut std::io::stdout().lock(),
            target,
            Input {
                module: label,
                abi_name: target.abi_name(),
                abi,
                image,
                discovery: &discovered,
                view: IrView::Canonical,
                functions: &discovered.functions,
                provenance: &discovered.provenance,
                analysis: &analysis,
                memory: MemoryContract::Normal,
                frame,
                limits,
                supplements: Supplements {
                    names: Some(names),
                    ..Default::default()
                },
            },
        );
    }
    report::show(label, abi, names, &discovered, &analysis)
}

const USAGE: &str =
    "inspect_module [--dossier] [--fixture [arm|thumb|x86] | --real [CHECKOUT] | --hardware CHECKOUT TRACE...]";
#[cfg(not(test))]
fn main() -> Result<(), String> {
    run(std::env::args().skip(1))
}

pub(crate) fn run(mut args: impl Iterator<Item = String>) -> Result<(), String> {
    let mut mode = args.next();
    let dossier = mode.as_deref() == Some("--dossier");
    if dossier {
        mode = args.next();
    }
    let selection = args.next();
    if mode.as_deref() == Some("--hardware") {
        let checkout = selection.as_deref().ok_or(USAGE)?;
        return hybrid::run(Path::new(checkout), args.map(std::path::PathBuf::from), dossier);
    }
    if args.next().is_some() {
        return Err(USAGE.into());
    }
    match (mode.as_deref(), selection.as_deref()) {
        (None | Some("--fixture"), mode @ (None | Some("arm" | "thumb" | "x86"))) => {
            fixture::run(mode, dossier)
        }
        (Some("--real"), dir) => real::run(
            Path::new(dir.unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../Github/pokeemerald"))),
            dossier,
        ),
        (Some("--help"), None) if !dossier => {
            println!("{USAGE}");
            Ok(())
        }
        _ => Err(USAGE.into()),
    }
}
