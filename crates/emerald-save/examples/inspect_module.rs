//! Inspect one guest address space; hardware mode also replays captured observations.
use std::{collections::BTreeMap, path::Path};

use arch_common::{Abi, Lifted};
use ir_analysis::{
    analyze_with_provenance,
    discover::{Limits, discover},
};
use ir_core::provenance::Address;
use ir_sat::resolve::PathSatResolver;

#[path = "inspect/fixture.rs"]
mod fixture;
#[path = "inspect/hybrid.rs"]
mod hybrid;
#[path = "inspect/real.rs"]
mod real;
#[path = "inspect/report.rs"]
mod report;

fn inspect(
    label: &str,
    abi: &Abi<'_>,
    names: &BTreeMap<Address, String>,
    roots: &[Address],
    readonly: &[(u64, &[u8])],
    decode: impl FnMut(Address) -> Result<Option<Lifted>, String>,
) -> Result<(), String> {
    let discovered = discover(
        roots,
        abi,
        readonly,
        Limits::default(),
        decode,
        Some(&mut PathSatResolver::default()),
    )?;
    let analysis = analyze_with_provenance(&discovered.functions, abi, &discovered.provenance)?;
    report::show(label, abi, names, &discovered, &analysis)
}

const USAGE: &str =
    "inspect_module [--fixture [arm|thumb|x86] | --real [CHECKOUT] | --hardware CHECKOUT TRACE...]";
fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let mode = args.next();
    let selection = args.next();
    if mode.as_deref() == Some("--hardware") {
        let checkout = selection.as_deref().ok_or(USAGE)?;
        return hybrid::run(Path::new(checkout), args.map(std::path::PathBuf::from));
    }
    if args.next().is_some() {
        return Err(USAGE.into());
    }
    match (mode.as_deref(), selection.as_deref()) {
        (None | Some("--fixture"), mode @ (None | Some("arm" | "thumb" | "x86"))) => {
            fixture::run(mode)
        }
        (Some("--real"), dir) => real::run(Path::new(dir.unwrap_or(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../Github/pokeemerald"
        )))),
        (Some("--help"), None) => {
            println!("{USAGE}");
            Ok(())
        }
        _ => Err(USAGE.into()),
    }
}
