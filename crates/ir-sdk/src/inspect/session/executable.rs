use super::{Address, BTreeMap, Lifted, LoadedExecutable, Options};
use crate::inspect::{admitted_decode, admitted_elf_decode};
use arch_common::{Lifter, registers::x86::LONG};
use ir_image::{ReadonlyPurpose, elf};
use ir_report::dossier::ReadonlyContract;
pub(super) use ir_workbench::index_build::initial_for_index;
#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Elf,
    Pe,
}

impl Kind {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Elf => "ELF",
            Self::Pe => "PE",
        }
    }
}
// Scoped listings reproduce the index's function windows. Unscoped
// listings retain their usual extent policy but must guard the same bytes.
pub(super) fn elf_listing_decoder<'a>(
    image: &'a elf::Executable,
    lifter: &'a dyn Lifter,
    options: &Options,
    scoped: bool,
) -> impl Fn(Address, Address) -> Result<Option<Lifted>, String> + 'a {
    let scoped = scoped || options.specialize.is_some();
    let pseudo = options.format.is_pseudo_family();
    move |root, at| {
        if scoped {
            admitted_elf_decode(image, root, at, lifter)
        } else if pseudo {
            admitted_decode(
                |len| image.overlaps_unverified_bytes(at.pc, len),
                || image.decode(at, None, lifter),
            )
        } else {
            image.decode(at, None, lifter)
        }
    }
}

// Specialization replays machine instructions, not analysis-only thunk redirects.

pub(super) fn specialization_origin(kind: Kind, base: u64, mxcsr: bool) -> String {
    format!(
        "x86-64 {} at base {base:#x}: eval immutable mappings only; no synthetic import bytes or thunk redirects; assumes 48-bit canonical dynamic data spans and near control targets{}",
        kind.name(),
        if mxcsr { elf::DEFAULT_MXCSR_NOTE } else { "" }
    )
}

pub(super) fn compact_pseudo(options: &Options) -> bool {
    options.format.is_pseudo_family() && !options.pseudo_strict
}

// Indexed compact listings need the dispatch bytes to reproduce the
// archive digest, then analyze with the concrete subset (report_image).
// Other pseudo listings, including strict L1, can use it from the outset.
pub(super) fn readonly<'a>(
    image: LoadedExecutable<'a>,
    options: &Options,
    scoped: bool,
) -> (Vec<(u64, &'a [u8])>, ReadonlyContract) {
    let strict_elf = matches!(image, LoadedExecutable::Elf(_)) && options.format.is_pseudo_family();
    if options.specialize.is_some() || !scoped && (compact_pseudo(options) || strict_elf) {
        let relro = matches!(image, LoadedExecutable::Elf(elf) if elf.eval_relro.is_some());
        (image.numeric().into_spans(), eval_contract(options, relro))
    } else {
        (
            image.static_dispatch().into_spans(),
            ReadonlyContract::LoadBound,
        )
    }
}

pub(super) fn pe_decode_purpose(options: &Options) -> ReadonlyPurpose {
    if options.specialize.is_some() || compact_pseudo(options) {
        ReadonlyPurpose::EvalNumeric
    } else {
        ReadonlyPurpose::StaticDispatch
    }
}

pub(super) fn eval_contract(options: &Options, relro: bool) -> ReadonlyContract {
    ReadonlyContract::Eval {
        relro,
        initial_data: options
            .specialize
            .as_ref()
            .is_some_and(|s| s.include_initial_data),
    }
}

pub(crate) fn mxcsr(assumed: bool) -> ir_index::MxcsrAssumption {
    if assumed {
        ir_index::MxcsrAssumption::DefaultControlsAtOpSites
    } else {
        ir_index::MxcsrAssumption::Checked
    }
}

pub(super) fn label(kind: Kind, assume_default_mxcsr: bool) -> String {
    let mxcsr_note = if assume_default_mxcsr {
        elf::DEFAULT_MXCSR_NOTE
    } else {
        ""
    };
    format!("x86-64 {}{mxcsr_note}", kind.name())
}

pub(super) fn names(
    functions: &BTreeMap<Address, (String, u64)>,
    imports: &BTreeMap<u64, String>,
) -> BTreeMap<Address, String> {
    let mut names: BTreeMap<_, _> = functions
        .iter()
        .map(|(&at, (name, _))| (at, name.clone()))
        .collect();
    for (&pc, name) in imports {
        names
            .entry(Address { context: LONG, pc })
            .or_insert_with(|| name.clone());
    }
    names
}
