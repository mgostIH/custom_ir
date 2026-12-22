use std::{borrow::Cow, path::Path};

use arch_common::MachineTarget;
use ir_analysis::{frame::FrameContract, project::{CodeRange, Manifest, Project, ReceiptAccess}};
use ir_image::AdmittedImage;
use ir_index::{Header, ImagePlacement, SemanticContract, overlay::Overlay, trace::Trace};

/// Coordinates of an already admitted image, a static loader view or an archive.
/// A digest alone is insufficient: declarations contain absolute addresses.
#[derive(Clone, Copy)]
pub struct Identity<'a> {
    sha1: &'a str,
    isa: &'a str,
    abi: &'a str,
    placement: ImagePlacement,
}

impl<'a> Identity<'a> {
    pub fn image(image: &'a AdmittedImage) -> Self {
        Self::target(image.digest(), image.target(), crate::claim::index_placement(image.mapping().placement()))
    }

    pub fn target(sha1: &'a str, target: MachineTarget, placement: ImagePlacement) -> Self {
        let (isa, abi) = target.identity();
        Self { sha1, isa, abi, placement }
    }

    pub fn index(header: &'a Header) -> Self {
        let contract = &header.semantic_contract;
        Self { sha1: &contract.sha1, isa: &contract.isa, abi: &contract.abi, placement: contract.placement }
    }

    /// For independently normalized runtime coordinates only. Not sufficient
    /// for address-bearing declarations or arbitrary byte reads.
    pub fn same_target(self, contract: &SemanticContract) -> bool {
        self.sha1.eq_ignore_ascii_case(&contract.sha1) && self.isa == contract.isa && self.abi == contract.abi
    }

    pub fn check_index(self, contract: &SemanticContract) -> Result<(), String> {
        if !self.same_target(contract) || !self.placement.same_mapping(contract.placement) {
            return Err("guest image digest, target or load placement does not match the index".into());
        }
        Ok(())
    }

    pub fn check_executable(self, contract: &SemanticContract, mxcsr: ir_index::MxcsrAssumption) -> Result<(), String> {
        if self.check_index(contract).is_err() || ir_index::AdmissionCapabilities(contract).executable(self.placement, mxcsr).is_err() {
            return Err("the --index snapshot was built under another loader model, load base, or analysis contract of this executable".into());
        }
        Ok(())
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
        (self.placement != ImagePlacement::Unmapped || self.isa != "x86").then(|| self.placement.load_base())
    }

    pub fn overlay_base(self) -> Option<u64> {
        if self.isa == "x86" { self.trace_base() } else { Some(0) }
    }

    pub fn trace(self, path: &Path, supplied: Option<u64>) -> Result<Trace, String> {
        let base = match (self.trace_base(), supplied) {
            (Some(expected), Some(base)) if base != expected => return Err(format!("--base {base:#x} disagrees with index image base {expected:#x}")),
            (inferred, supplied) => supplied.or(inferred).ok_or("index image base unavailable; supply --base")?,
        };
        Trace::load(path, self.sha1, base)?.bind_isa(self.isa)
    }

    pub fn check_overlay(self, overlay: &Overlay) -> Result<(), String> {
        overlay.check_image(self.sha1, false)?;
        overlay.check_base(self.overlay_base())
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

pub(super) fn read_overlay(explicit: Option<&Path>, project: Option<&Path>) -> Result<Option<Overlay>, String> {
    if let Some(path) = explicit { return Overlay::read(path).map(Some); }
    if let Some(dir) = project { return Overlay::read_optional(&dir.join("overlay.json")); }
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
