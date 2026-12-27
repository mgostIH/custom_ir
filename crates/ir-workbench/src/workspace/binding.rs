use std::{borrow::Cow, path::Path};

use arch_common::MachineTarget;
use ir_analysis::{frame::FrameContract, project::{CodeRange, Manifest, Project, ReceiptAccess}};
use ir_image::{AdmittedImage, RevisionId};
use ir_index::{Header, ImagePlacement, SemanticContract, overlay::Overlay, trace::Trace};

/// Coordinates of an already admitted image, a static loader view or an archive.
/// A digest alone is insufficient: declarations contain absolute addresses.
#[derive(Clone, Copy)]
pub struct Identity<'a> {
    sha1: &'a str,
    isa: &'a str,
    abi: &'a str,
    placement: ImagePlacement,
    revision_id: RevisionId,
}

impl<'a> Identity<'a> {
    pub fn image(image: &'a AdmittedImage) -> Self {
        let (isa, abi) = image.target().identity();
        Self {
            sha1: image.digest(),
            isa,
            abi,
            placement: crate::claim::index_placement(image.mapping().placement()),
            revision_id: image.revision_id(),
        }
    }

    pub fn target(sha1: &'a str, target: MachineTarget, placement: ImagePlacement) -> Self {
        let (isa, abi) = target.identity();
        Self { sha1, isa, abi, placement, revision_id: RevisionId::BASE }
    }

    pub fn index(header: &'a Header) -> Self {
        let contract = &header.semantic_contract;
        Self { sha1: &contract.sha1, isa: &contract.isa, abi: &contract.abi, placement: contract.placement, revision_id: RevisionId::BASE }
    }

    /// For independently normalized runtime coordinates only. Not sufficient
    /// for address-bearing declarations or arbitrary byte reads.
    pub fn same_target(self, contract: &SemanticContract) -> bool {
        self.revision_id.is_base()
            && self.sha1.eq_ignore_ascii_case(&contract.sha1)
            && self.isa == contract.isa
            && self.abi == contract.abi
    }

    pub fn check_index(self, contract: &SemanticContract) -> Result<(), String> {
        if !self.revision_id.is_base() {
            return Err(format!(
                "Index identity mismatch:\n  patched revision {} cannot bind to unpatched base index {}",
                self.revision_id.short(),
                contract.sha1
            ));
        }
        let mut diffs = Vec::new();
        match ir_index::AdmissionCapabilities(contract).identity(self.sha1, self.isa, self.abi) {
            Ok(()) => (),
            Err(ir_index::IdentityMismatch::Digest) => diffs.push(format!(
                "  digest:\n    index: {}\n    requested: {}", contract.sha1, self.sha1
            )),
            Err(ir_index::IdentityMismatch::Isa) => diffs.push(format!(
                "  isa:\n    index: {}\n    requested: {}", contract.isa, self.isa
            )),
            Err(ir_index::IdentityMismatch::Abi) => diffs.push(format!(
                "  abi:\n    index: {}\n    requested: {}", contract.abi, self.abi
            )),
        }
        if !self.placement.same_mapping(contract.placement) {
            diffs.push(format!(
                "  mapping_placement:\n    index: {}\n    requested: {}",
                fmt_placement(contract.placement),
                fmt_placement(self.placement)
            ));
        }
        if diffs.is_empty() {
            return Ok(());
        }
        Err(format!(
            "Index identity mismatch:\n{}\n\nRebuild the index for this image and load placement.",
            diffs.join("\n")
        ))
    }

    pub fn check_executable(self, contract: &SemanticContract, mxcsr: ir_index::MxcsrAssumption) -> Result<(), String> {
        if !self.revision_id.is_base() {
            return Err(format!(
                "Index contract mismatch:\n  patched revision {} cannot bind to unpatched base index {}",
                self.revision_id.short(),
                contract.sha1
            ));
        }
        let mut diffs = Vec::new();
        let mut hints = Vec::new();
        match ir_index::AdmissionCapabilities(contract).identity(self.sha1, self.isa, self.abi) {
            Ok(()) => (),
            Err(ir_index::IdentityMismatch::Digest) => {
                diffs.push(format!("  digest:\n    index: {}\n    requested: {}", contract.sha1, self.sha1));
                hints.push("Rebuild the index for this executable.");
            }
            Err(ir_index::IdentityMismatch::Isa) => {
                diffs.push(format!("  isa:\n    index: {}\n    requested: {}", contract.isa, self.isa));
                hints.push("Rebuild the index for this target ISA.");
            }
            Err(ir_index::IdentityMismatch::Abi) => {
                diffs.push(format!("  abi:\n    index: {}\n    requested: {}", contract.abi, self.abi));
                hints.push("Rebuild the index for this target ABI.");
            }
        }
        let caps = ir_index::AdmissionCapabilities(contract);
        if caps.placement(self.placement).is_err() {
            diffs.push(format!(
                "  placement:\n    index: {}\n    requested: {}",
                fmt_placement(contract.placement),
                fmt_placement(self.placement)
            ));
            hints.push("Match --base / loader placement or rebuild the index.");
        }
        let index_mxcsr = contract.assumptions.assume_default_mxcsr;
        if index_mxcsr != mxcsr {
            let label = |m| match m {
                ir_index::MxcsrAssumption::Checked => "checked",
                ir_index::MxcsrAssumption::DefaultControlsAtOpSites => "default_controls_at_op_sites",
            };
            diffs.push(format!(
                "  assume_default_mxcsr:\n    index: {}\n    requested: {}", label(index_mxcsr), label(mxcsr)
            ));
            hints.push(match mxcsr {
                ir_index::MxcsrAssumption::DefaultControlsAtOpSites =>
                    "Remove --assume-default-mxcsr or rebuild the index with it.",
                ir_index::MxcsrAssumption::Checked =>
                    "Pass --assume-default-mxcsr (or explicit --use-index-assumptions) or rebuild the index without it.",
            });
        }
        if diffs.is_empty() {
            return Ok(());
        }
        Err(format!("Index contract mismatch:\n{}\n\n{}", diffs.join("\n"), hints.join(" ")))
    }

    fn check(self, manifest: &Manifest, analysis: bool) -> Result<(), String> {
        manifest.check_image(self.sha1, self.isa, self.abi)?;
        // x86 manifests require an explicit `load_base`; synthetic `--fixture x86`
        // images use `Unmapped` (load_base 0) while rejecting any non-zero base.
        manifest.check_placement(self.placement.load_base())?;
        if analysis && manifest.memory_contract() == Some(ir_core::memory::MemoryContract::PreciseFaults) {
            return Err("project requires precise faults; guest queries use normal memory".into());
        }
        Ok(())
    }

    /// Load a project for analysis, resolving any declared receipt package.
    pub fn load_project(self, dir: &Path) -> Result<Project, String> {
        self.load(dir, true, ReceiptAccess::Resolve)
    }

    /// Load a project for static V32 indexing without resolving receipt stores.
    pub fn load_static_project(self, dir: &Path) -> Result<Project, String> {
        self.load(dir, true, ReceiptAccess::Ignore)
    }

    pub fn load_query_project(self, dir: &Path) -> Result<Project, String> {
        self.load(dir, false, ReceiptAccess::Ignore)
    }

    pub(super) fn load(self, dir: &Path, analysis: bool, receipts: ReceiptAccess) -> Result<Project, String> {
        Project::load_with(dir, |manifest| {
            self.check(manifest, analysis)?;
            Ok(receipts)
        })
    }

    pub fn bind(self, project: Option<&Project>) -> Result<Binding<'_>, String> {
        if let Some(project) = project { self.check(&project.manifest, true)?; }
        Ok(Binding { project })
    }

    /// Trace RVAs are relative to the cartridge window; overlay coordinates
    /// on GBA and N64 are already absolute and have zero relocation bias.
    pub fn trace_base(self) -> Option<u64> {
        ir_index::trace::static_base(self.isa, self.placement)
    }

    pub fn overlay_base(self) -> Option<u64> {
        if self.isa == "x86" { self.trace_base() } else { Some(0) }
    }

    pub fn trace(self, path: &Path, supplied: Option<u64>) -> Result<Trace, String> {
        let base = match (self.trace_base(), supplied) {
            (Some(expected), Some(base)) if base != expected => return Err(format!("trace base {base:#x} disagrees with index image base {expected:#x}; omit the explicit trace base")),
            (inferred, supplied) => supplied.or(inferred).ok_or("index image base unavailable; supply the static base when binding the trace")?,
        };
        Trace::load(path, self.sha1, base)?.bind_isa(self.isa)
    }

    pub fn check_overlay(self, overlay: &Overlay) -> Result<(), String> {
        overlay.check_image(self.sha1, false)?;
        overlay.check_base(self.overlay_base())
    }

    pub fn check_trace(self, trace: &Trace) -> Result<(), String> {
        trace.check_static_image(self.sha1, self.isa, self.trace_base())
    }

    pub(super) fn new_overlay(self) -> Result<Overlay, String> {
        let mut overlay = Overlay::new(self.sha1)?;
        overlay.image_base = self.overlay_base();
        Ok(overlay)
    }
}

/// A checked project can restrict the independently admitted machine view,
/// never introduce new executable or immutable bytes.
#[derive(Clone, Copy)]
pub struct Binding<'a> {
    project: Option<&'a Project>,
}

impl Binding<'_> {
    pub fn frame(self, fallback: FrameContract) -> FrameContract {
        self.project.and_then(|p| p.manifest.frame_contract()).unwrap_or(fallback)
    }

    pub fn code(self, ranges: &[CodeRange]) -> Cow<'_, [CodeRange]> {
        match self.project.filter(|p| !p.manifest.code.is_empty()) {
            Some(p) => Cow::Owned(p.intersect_code(ranges)),
            None => Cow::Borrowed(ranges),
        }
    }

    pub fn readonly<'s, 'i>(self, spans: &'s [(u64, &'i [u8])]) -> Cow<'s, [(u64, &'i [u8])]> {
        match self.project.filter(|p| !p.manifest.memory.is_empty()) {
            Some(p) => Cow::Owned(p.readonly(spans)),
            None => Cow::Borrowed(spans),
        }
    }
}

fn fmt_placement(placement: ImagePlacement) -> String {
    match placement {
        ImagePlacement::Unmapped => "Unmapped".into(),
        ImagePlacement::Elf64 { mode, load_base, relro, pltgot } => {
            format!("Elf64 {{ mode: {mode:?}, load_base: {load_base:#x}, relro: {relro:?}, pltgot: {pltgot:?} }}")
        }
        ImagePlacement::Pe32Plus { load_base, loader } => {
            format!("Pe32Plus {{ load_base: {load_base:#x}, loader: {loader:?} }}")
        }
        ImagePlacement::Cartridge { load_base } => {
            format!("Cartridge {{ load_base: {load_base:#x} }}")
        }
        ImagePlacement::MappedBoot { entry, memory } => {
            format!("MappedBoot {{ entry: {entry:#x}, memory: {memory:?} }}")
        }
    }
}

pub(super) fn read_overlay(explicit: Option<&Path>, project: Option<&Path>) -> Result<Option<Overlay>, String> {
    if let Some(path) = explicit {
        return super::tx::read_consistent_overlay_shared(path, None, None)?
            .ok_or_else(|| format!("{}: overlay file not found", path.display()))
            .map(Some);
    }
    if let Some(dir) = project {
        return super::tx::read_consistent_overlay_shared(&dir.join("overlay.json"), None, None);
    }
    Ok(None)
}

/// Static-only projection for V32 index construction, stripping resolved
/// receipt packages at the workspace boundary while preserving `ir-index`'s
/// fail-closed guard on raw `Project` values.
pub fn static_project(project: &Project) -> Project {
    project.static_only()
}

/// Only for display. A foreign sidecar is never installed on a generation,
/// used for project admission, or eligible for publication.
pub fn presentation_overlay(identity: Option<Identity<'_>>, explicit: Option<&Path>, project: Option<&Path>,
    allow_sha1_mismatch: bool,
) -> Result<Option<Overlay>, String> {
    let overlay = read_overlay(explicit, project)?;
    if let Some(overlay) = &overlay {
        let identity = identity.ok_or("overlay requires an active guest image or index")?;
        overlay.check_image(identity.sha1, allow_sha1_mismatch)?;
        overlay.check_base(identity.overlay_base())?;
    } else if allow_sha1_mismatch {
        return Err("--allow-sha1-mismatch requires an overlay".into());
    }
    Ok(overlay)
}
