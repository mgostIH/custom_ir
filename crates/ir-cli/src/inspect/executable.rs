//! `inspect --elf PATH` (also `custom-ir elf PATH`): one Linux x86-64 ELF64
//! executable under the loader model of [`crate::elf`].
use std::{collections::{BTreeMap, BTreeSet}, fs, io::Write, path::Path};

use arch_x86::{LONG, SYSV};
use ir_analysis::frame::FrameContract;
use ir_core::provenance::Address;
use ir_report::dossier::Image;

use super::{Inspection, options::Options, target::Target};
use crate::elf::{self, Executable};

/// The function entries `options` selects by symbol (an exact name, else
/// the one function whose name contains it) or by absolute entry address.
fn select(image: &Executable, options: &Options) -> Result<Vec<Address>, String> {
    let mut roots = Vec::new();
    for wanted in &options.symbols {
        let exact: Vec<_> = image.functions.iter().filter(|(_, (name, _))| name == wanted).map(|(&at, _)| at).collect();
        let found = if exact.is_empty() {
            image.functions.iter().filter(|(_, (name, _))| name.contains(wanted.as_str())).map(|(&at, _)| at).collect()
        } else { exact };
        match found.as_slice() {
            [at] => roots.push(*at),
            [] => return Err(format!("no function symbol named or containing {wanted:?}")),
            many => return Err(format!("{} function symbols contain {wanted:?}; give the whole name or --entry", many.len())),
        }
    }
    for &pc in &options.entries {
        if image.code_end(pc).is_none() {
            return Err(format!("entry {pc:#x} is outside the executable segments"));
        }
        roots.push(Address { context: LONG, pc });
    }
    roots.dedup();
    Ok(roots)
}

pub(super) fn run(path: &Path, options: &mut Options, out: &mut impl Write) -> Result<(), String> {
    let started = std::time::Instant::now();
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let image = Executable::load(&bytes, options.base)?;
    let lifter = elf::analysis_lifter(options.assume_default_mxcsr);
    let readonly = image.readonly();
    let mappings = image.mappings();
    let origin = image.origin(options.assume_default_mxcsr);
    let digest = image.digest.clone();
    let mut names: BTreeMap<Address, String> = image.functions.iter().map(|(&at, (name, _))| (at, name.clone())).collect();
    for (&pc, name) in &image.imports {
        names.entry(Address { context: LONG, pc }).or_insert_with(|| name.clone());
    }
    let view = Image { origin: &origin, digest: Some(&digest), mappings: &mappings, readonly: &readonly };
    let selected = select(&image, options)?;
    // Every function entry the loader model knows: the index's roots, and
    // the entries a live report treats as distinct functions (tail calls).
    let starts: BTreeSet<Address> = image.functions.keys().copied()
        .chain([image.entry])
        .chain(image.constructors.iter().chain(image.unwind.keys()).map(|&pc| Address { context: LONG, pc }))
        .filter(|at| image.code_end(at.pc).is_some())
        .collect();
    if options.index.index_out.is_some() {
        let roots: BTreeMap<Address, String> = if selected.is_empty() {
            starts.iter().map(|&at| (at, names.get(&at).cloned().unwrap_or_else(|| format!("{:#x}", at.pc)))).collect()
        } else {
            selected.iter().map(|&at| (at, names.get(&at).cloned().unwrap_or_else(|| format!("{:#x}", at.pc)))).collect()
        };
        return super::index::build(out, options, super::index::Input {
            target: Target::X86, abi: &SYSV, image: view, roots, names: &names, objects: image.objects.clone(), start: started,
        }, |root, at| {
            // A known extent bounds the function on both sides.
            let end = image.extent(root).map(|length| root.pc.saturating_add(length));
            if end.is_some() && at.pc < root.pc { return Ok(None); }
            image.decode(at, end, &lifter)
        });
    }
    let roots = if selected.is_empty() { vec![image.entry] } else { selected };
    let callee_index = super::load_index(options, Target::X86, Some(&digest))?;
    // Absolute placement and the analysis preconditions must both match.
    if callee_index.as_ref().is_some_and(|index| !index.has_contract(&origin)) {
        return Err("the --index snapshot was built under another loader model, load base, or analysis contract of this executable".into());
    }
    let label = if options.assume_default_mxcsr {
        "x86-64 ELF (assumes default MXCSR controls)"
    } else { "x86-64 ELF" };
    super::inspect(out, options, Inspection {
        label, target: Target::X86, abi: &SYSV, names: &names, roots: &roots, image: view,
        frame: FrameContract::AbiPrivateLocals, index: callee_index.as_ref(),
        starts: &|at| starts.contains(&at),
    }, |at| image.decode(at, None, &lifter), true)
}
