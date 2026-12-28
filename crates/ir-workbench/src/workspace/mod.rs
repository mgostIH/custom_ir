//! Image-bound, generation-scoped workspace resources. Only the opening
//! callback can borrow the query engine and the checked receipt session.
mod binding;
mod digest;
pub mod generation;
pub use digest::project_semantic_digest;
pub mod patches;
pub mod refresh;
pub mod tx;
#[cfg(test)]
mod tests;

pub use binding::{Binding, Identity, presentation_overlay, static_project};
use crate::claim::{PreparationError, receipts::{MxcsrAssumption, Session, VerifiedSource}};
use ir_analysis::project::{Project, ReceiptAccess};
use ir_image::AdmittedImage;
use ir_index::{WorkspaceSession, overlay::Overlay};
use std::{borrow::Borrow, path::{Path, PathBuf}, sync::{Arc, atomic::{AtomicU64, Ordering}}};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Capability { QueryOnly, Presentation, ImageAnalysis, Proof, LiveRuntime, WritableOverlay }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mutation { Overlay, SemanticProject, FormalPremise }

#[derive(Clone, Copy, Debug, Default)]
pub struct Capabilities(u8);

impl Capabilities {
    pub fn with(self, capability: Capability) -> Self { Self(self.0 | (1 << capability as u8)) }
    pub fn contains(self, capability: Capability) -> bool { self.0 & (1 << capability as u8) != 0 }
    pub fn permits(self, mutation: Mutation) -> bool {
        match mutation {
            Mutation::Overlay => self.contains(Capability::WritableOverlay),
            Mutation::SemanticProject | Mutation::FormalPremise => false,
        }
    }
}

#[derive(Clone, Copy)]
pub enum Package<'a> { Project(&'a Path), Summary(&'a Path) }

#[derive(Default)]
pub struct OpenOptions<'a> {
    pub capabilities: Capabilities,
    pub input: Option<Package<'a>>,
    pub mxcsr: bool,
    pub index: Option<WorkspaceSession>,
    pub overlay: Option<&'a Path>,
}

/// Explicitly independent, query-only archive handle. Retained solely for
/// archive-only queries alongside another guest or standalone; ineligible for
/// editing, snapshots, or mixed image analysis.
pub struct IndependentIndex(WorkspaceSession);

impl IndependentIndex {
    pub fn new(session: WorkspaceSession) -> Self { Self(session) }
    pub fn header(&self) -> &ir_index::Header { self.0.header() }
    pub fn scorecard(&mut self) -> Result<ir_index::scorecard::Scorecard<'_>, String> { self.0.scorecard() }
    pub fn query(&mut self, option: &str, arg: Option<&str>, out: impl std::io::Write) -> Result<(), String> {
        self.0.query(option, arg, out)
    }
    pub fn literal_join_index(&mut self) -> Result<ir_index::LiteralJoinIndex, String> {
        self.0.literal_join_index()
    }
    pub fn execute_bound(
        &mut self,
        query: &ir_index::ValidatedQuery,
        presentation: ir_index::QueryPresentation<'_>,
        out: impl std::io::Write,
    ) -> Result<(), String> {
        self.0.execute_bound(query, presentation, out)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn run_bound_query(
        &mut self,
        options: &ir_index::driver::IndexOptions,
        out: &mut impl std::io::Write,
        hardware: Option<ir_index::driver::HardwareNames<'_>>,
        image: Option<&ir_index::display::ImageReader<'_>>,
        overlay: Option<&Overlay>,
        trace: Option<&ir_index::trace::Trace>,
        project: Option<&Project>,
    ) -> Result<(), String> {
        options.run_bound_query(&mut self.0, out, hardware, image, overlay, trace, project)
    }
}

/// Non-swappable borrow of a generation-pinned archive session. Exposes lazy
/// queries and caches without allowing callers to swap archives.
pub struct PinnedIndex<'a>(&'a mut WorkspaceSession);

impl PinnedIndex<'_> {
    pub fn header(&self) -> &ir_index::Header { self.0.header() }
    pub fn scorecard(&mut self) -> Result<ir_index::scorecard::Scorecard<'_>, String> { self.0.scorecard() }
    pub fn report_snapshot(&mut self) -> Result<&ir_index::Index, String> { self.0.report_snapshot() }
    pub fn query(&mut self, option: &str, arg: Option<&str>, out: impl std::io::Write) -> Result<(), String> {
        self.0.query(option, arg, out)
    }
    pub fn literal_join_index(&mut self) -> Result<ir_index::LiteralJoinIndex, String> {
        self.0.literal_join_index()
    }
    pub fn resolve_xref_target(
        &mut self,
        value: &str,
        overlay: Option<&Overlay>,
        project: Option<&Project>,
        hardware: Option<ir_index::driver::HardwareNames<'_>>,
    ) -> Result<(u64, Option<ir_analysis::Pc>), String> {
        self.0.resolve_xref_target(value, overlay, project, hardware)
    }
    pub fn resolve_xref_address(
        &mut self,
        value: &str,
        overlay: Option<&Overlay>,
        project: Option<&Project>,
        hardware: Option<ir_index::driver::HardwareNames<'_>>,
    ) -> Result<u64, String> {
        self.0.resolve_xref_address(value, overlay, project, hardware)
    }
    pub fn execute_bound(
        &mut self,
        query: &ir_index::ValidatedQuery,
        presentation: ir_index::QueryPresentation<'_>,
        out: impl std::io::Write,
    ) -> Result<(), String> {
        self.0.execute_bound(query, presentation, out)
    }
    /// Lend the pinned session to an internal workbench/CLI helper while
    /// asserting its semantic contract identity cannot be swapped.
    pub fn with_session<R>(&mut self, f: impl FnOnce(&mut WorkspaceSession) -> R) -> R {
        let before = self.0.header().semantic_contract.clone();
        let result = f(self.0);
        assert_eq!(
            self.0.header().semantic_contract, before,
            "generation-pinned WorkspaceSession semantic contract was swapped"
        );
        result
    }
    #[allow(clippy::too_many_arguments)]
    pub fn run_bound_query_with_xrefs(
        &mut self,
        options: &ir_index::driver::IndexOptions,
        out: &mut impl std::io::Write,
        hardware: Option<ir_index::driver::HardwareNames<'_>>,
        image: Option<&ir_index::display::ImageReader<'_>>,
        overlay: Option<&Overlay>,
        trace: Option<&ir_index::trace::Trace>,
        project: Option<&Project>,
        enrich_xref: Option<&mut ir_index::driver::XrefEnricher<'_>>,
        slot_probe: Option<&ir_index::ImageWordProbe<'_>>,
    ) -> Result<(), String> {
        options.run_bound_query_with_xrefs(self.0, out, hardware, image, overlay, trace, project, enrich_xref, slot_probe)
    }
    #[allow(clippy::too_many_arguments)]
    pub fn run_bound_query(
        &mut self,
        options: &ir_index::driver::IndexOptions,
        out: &mut impl std::io::Write,
        hardware: Option<ir_index::driver::HardwareNames<'_>>,
        image: Option<&ir_index::display::ImageReader<'_>>,
        overlay: Option<&Overlay>,
        trace: Option<&ir_index::trace::Trace>,
        project: Option<&Project>,
    ) -> Result<(), String> {
        options.run_bound_query(self.0, out, hardware, image, overlay, trace, project)
    }
}

/// Valid only for the lifetime of the opening. The query session's handle
/// permits lazy caches without exposing `&mut WorkspaceSession` for replacement.
pub struct Sessions<'a> {
    pub index: Option<PinnedIndex<'a>>,
    pub receipts: Option<Session<'a>>,
    /// A writable copy is a separate presentation transaction, not a mutation
    /// of the semantic project or the checked receipt plan.
    pub overlay: Option<Overlay>,
    pub overlay_output: Option<PathBuf>,
}

/// Monotonic within this process. Not a content hash or a persisted revision.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct GenerationId(u64);
impl GenerationId {
    pub fn get(self) -> u64 { self.0 }
}

/// Owns the backing storage for a single opening. `I` permits the caller to
/// retain loader metadata alongside an admitted image, without copying bytes.
pub struct WorkspaceGeneration<I = AdmittedImage> {
    id: GenerationId,
    capabilities: Capabilities,
    image: Option<I>,
    source: Option<Arc<[u8]>>,
    project: Option<Project>,
}

impl<I: Borrow<AdmittedImage>> WorkspaceGeneration<I> {
    pub fn id(&self) -> GenerationId { self.id }
    pub fn capabilities(&self) -> Capabilities { self.capabilities }
    pub fn image(&self) -> Option<&I> { self.image.as_ref() }
    pub fn source(&self) -> Option<&[u8]> { self.source.as_deref() }
    pub fn project(&self) -> Option<&Project> { self.project.as_ref() }

    /// All file selection and receipt admission finish before the callback.
    /// Neither session can escape its backing storage or outlive this opening.
    pub fn open<R>(image: Option<I>, source: Option<Vec<u8>>, options: OpenOptions<'_>,
        use_generation: impl FnOnce(&Self, Sessions<'_>) -> R,
    ) -> Result<R, PreparationError> {
        Self::open_shared(image, source.map(Arc::from), options, use_generation)
    }

    /// Zero-copy counterpart to [`Self::open`] for callers that already own
    /// shared source bytes in an `Arc<[u8]>`.
    pub fn open_shared<R>(image: Option<I>, source: Option<Arc<[u8]>>, options: OpenOptions<'_>,
        use_generation: impl FnOnce(&Self, Sessions<'_>) -> R,
    ) -> Result<R, PreparationError> {
        use Capability::*;
        let OpenOptions { capabilities, input, mxcsr, mut index, overlay } = options;
        let proof = capabilities.contains(Proof);
        let analysis = capabilities.contains(ImageAnalysis) || proof;
        if capabilities.contains(QueryOnly) && (analysis || capabilities.contains(LiveRuntime) || capabilities.contains(WritableOverlay)) {
            return Err("query-only workspace cannot request image analysis, proof, live runtime or writable overlay".into());
        }
        if analysis && image.is_none() { return Err("image analysis requires a startup image".into()); }
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| "workspace generation counter exhausted")?;
        let mut generation = Self { id: GenerationId(id), capabilities, image, source, project: None };
        let admitted = generation.image.as_ref().map(Borrow::borrow);
        let source = match admitted {
            Some(image) => Some(VerifiedSource::verify(image, generation.source.as_deref())
                .map_err(|_| "source bytes do not match the admitted image SHA-1")?),
            None if generation.source.is_some() => return Err("source bytes require an admitted image".into()),
            None => None,
        };
        let header = index.as_ref().map(WorkspaceSession::header);
        let identity = admitted.map(Identity::image).or_else(|| header.map(Identity::index));
        if let (Some(image), Some(header)) = (admitted, header) {
            Identity::image(image).check_index(&header.semantic_contract)?;
        }
        let mut project_dir = None;
        let mut package = None;
        let project = match input {
            None => None,
            Some(Package::Summary(_)) if !proof => return Err("receipt admission requires Proof".into()),
            Some(Package::Summary(dir)) => { package = Some(dir); None }
            Some(Package::Project(dir)) if proof && is_package(dir)? => { package = Some(dir); None }
            Some(Package::Project(dir)) => {
                project_dir = Some(dir);
                let identity = identity.ok_or("--project requires a startup image or index")?;
                let receipts = if proof { ReceiptAccess::Resolve } else { ReceiptAccess::Ignore };
                Some(identity.load(dir, analysis, receipts)?)
            }
        };
        let writable = capabilities.permits(Mutation::Overlay);
        let (overlay, overlay_output) = if writable {
            let path = overlay.ok_or("--writable-overlay requires --overlay PATH")?;
            let identity = identity.ok_or("--writable-overlay requires a startup image or index")?;
            let value = match tx::read_consistent_shared(path, None, None)?.0 {
                Some(value) => value,
                None => identity.new_overlay()?,
            };
            (Some(value), Some(path.to_owned()))
        } else if capabilities.contains(Presentation) {
            (binding::read_overlay(overlay, project_dir)?, None)
        } else if overlay.is_some() {
            return Err("overlay requires presentation capability".into());
        } else { (None, None) };
        if let Some(overlay) = &overlay {
            identity.ok_or("overlay requires an active guest image or index")?.check_overlay(overlay)?;
        }
        generation.project = project;
        let receipts = if proof {
            let package = package.or_else(|| generation.project()?.receipt_package.as_deref());
            let policy = if mxcsr { MxcsrAssumption::DefaultControlsAtOpSites } else { MxcsrAssumption::Checked };
            package.map(|dir| Session::load_with_verified_source(
                dir, source.expect("proof image"), generation.project(), policy,
            )).transpose()?
        } else { None };
        Ok(use_generation(&generation, Sessions { index: index.as_mut().map(PinnedIndex), receipts, overlay, overlay_output }))
    }
}

/// Reject writable overlay hypothesis status strings as checked proof or
/// declaration authority. Overlay statuses are presentation labels only.
pub fn reject_overlay_hypothesis_authority(
    status: ir_index::overlay::HypothesisStatus,
) -> Result<(), String> {
    use ir_index::overlay::HypothesisStatus;
    match status {
        HypothesisStatus::ProvedReceipt => Err(
            "overlay hypothesis status 'proved-receipt' is a presentation label, never checked proof authority".into(),
        ),
        HypothesisStatus::DeclaredContract => Err(
            "overlay hypothesis status 'declared-contract' is a presentation label, never admitted declaration authority".into(),
        ),
        HypothesisStatus::Hypothesis | HypothesisStatus::Refuted => Err(
            "overlay hypothesis status is untrusted presentation metadata, never checked proof authority".into(),
        ),
    }
}

/// `--project` historically accepts a standalone v5 package on proof commands.
/// Query-only opening never probes a package, including a project reference.
fn is_package(dir: &Path) -> Result<bool, String> {
    let path = dir.join("manifest.json");
    let meta = path.symlink_metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() { return Err("invalid project manifest".into()); }
    let bytes = ir_core::io::read_file(&path, ir_sat::receipt::wire::MAX_RECORD).map_err(|e| e.to_string())?;
    let header: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
    Ok(header["format"] == ir_sat::receipt::wire::PACKAGE)
}
