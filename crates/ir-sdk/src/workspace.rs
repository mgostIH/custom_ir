//! Scoped workspace openings for mutable caches, receipt sessions, and atomic
//! overlay annotation transactions.
//!
//! Ordinary image-only operations work directly on [`Program`](crate::program::Program) or
//! [`Revision`](crate::program::Revision). Base-only receipt and annotation sessions require
//! [`Code::with_workspace`], which borrows `BaseData` without copying the
//! source bytes and prevents sessions from escaping the opening closure.

use std::{marker::PhantomData, path::PathBuf, sync::Arc};

use ir_image::AdmittedImage;
use ir_index::{
    WorkspaceSession,
    overlay::{Overlay, Stamped, pc_key},
};
pub use ir_index::overlay::OverlayProvenance;
use ir_workbench::workspace::{
    Capabilities, Capability, GenerationId, Identity, OpenOptions, Package, PinnedIndex, Sessions,
    WorkspaceGeneration, tx,
};
pub use ir_workbench::workspace::{
    generation::{Refresh, Publication, Status, status},
    project_semantic_digest,
    refresh::{AcceptedPremise, AcceptedPremisesFile, BuildProvenance, RefreshAction, RefreshPlan,
        accept_premise_by_proposal_id_bound, read_accepted_premises, read_build_provenance, revoke_premise_bound},
    tx::{ConflictPolicy, EditOp, Revision as OverlayRevision, read_assumptions_consistent_shared,undo_checked,migrate_v1_to_v2},
};
pub use ir_index::overlay::{AssumptionProposal,HypothesisRecord};

use crate::{
    error::{Result, SdkError},
    program::{Base, Code},
    target::Target,
    view::FuncRef,
};

/// Options passed to [`Code::with_workspace`].
#[derive(Default)]
pub struct WorkspaceOptions {
    pub capabilities: Capabilities,
    pub project: Option<PathBuf>,
    pub summary_package: Option<PathBuf>,
    pub overlay: Option<PathBuf>,
    pub index: Option<WorkspaceSession>,
    pub mxcsr: bool,
}

impl WorkspaceOptions {
    /// Configure a writable presentation overlay at `path`.
    pub fn writable_overlay(path: impl Into<PathBuf>) -> Self {
        Self {
            capabilities: Capabilities::default().with(Capability::WritableOverlay),
            overlay: Some(path.into()),
            ..Self::default()
        }
    }
}

/// Active generation-scoped workspace borrowed inside [`Code::with_workspace`].
///
/// Overlay edits committed through [`Self::annotate`] are presentation metadata
/// only and never become accepted semantic premises.
pub struct Workspace<'a, T: Target> {
    generation: &'a WorkspaceGeneration<&'a AdmittedImage>,
    sessions: Sessions<'a>,
    _target: PhantomData<T>,
}

impl<'a, T: Target> Workspace<'a, T> {
    /// Monotonic process-local workspace generation identifier.
    pub fn id(&self) -> GenerationId {
        self.generation.id()
    }

    /// Capabilities admitted for this opening.
    pub fn capabilities(&self) -> Capabilities {
        self.generation.capabilities()
    }

    /// Borrow the pinned query index session when one was supplied.
    pub fn index(&mut self) -> Option<&mut PinnedIndex<'a>> {
        self.sessions.index.as_mut()
    }

    /// Borrow the loaded project manifest bound to this workspace, if any.
    pub fn project(&self) -> Option<&ir_analysis::project::Project> {
        self.generation.project()
    }

    /// Borrow the loaded v5 receipt session when `Capability::Proof` was granted.
    ///
    /// Pass directly into [`CheckBuilder::with_receipts`](crate::check::CheckBuilder::with_receipts)
    /// or [`CompareRequest::with_left_receipts`](crate::compare::CompareRequest::with_left_receipts)
    /// / [`with_right_receipts`](crate::compare::CompareRequest::with_right_receipts) /
    /// [`with_receipts`](crate::compare::CompareRequest::with_receipts).
    pub fn receipts(&self) -> Option<&ir_workbench::claim::receipts::Session<'a>> {
        self.sessions.receipts.as_ref()
    }

    /// Borrow the currently loaded presentation overlay, if any.
    pub fn overlay(&self) -> Option<&Overlay> {
        self.sessions.overlay.as_ref()
    }

    /// Read the current durable overlay revision consistently under the shared store lock.
    ///
    /// Returns [`OverlayRevision`]`(0)` when no overlay file exists yet, and refuses
    /// pending/torn commits or identity/placement mismatches.
    pub fn annotation_revision(&self) -> Result<OverlayRevision> {
        let (path, expected_sha1, expected_base) = self.writable_overlay_target()?;
        let (ov, _) = tx::read_consistent_shared(path, Some(expected_sha1), expected_base)
            .map_err(SdkError::workspace)?;
        if expected_base.is_none()
            && ov.as_ref().is_some_and(|o| o.image_base.is_some())
        {
            return Err(SdkError::workspace(
                "overlay image_base is set for an unmapped placement",
            ));
        }
        Ok(ov.map_or(tx::Revision(0), |o| tx::Revision(o.revision)))
    }

    /// Build a presentation-only [`EditOp::SetFunction`] targeting `func` in this workspace's image.
    ///
    /// Verifies that `func` belongs to the exact base image bound to this workspace
    /// and keys the edit with canonical `pc_key(func.address().into())` so ARM/Thumb
    /// and MIPS FR0/FR1 contexts stay distinct.
    pub fn function_annotation(
        &self,
        func: FuncRef<'_, T, Base>,
        name: impl Into<String>,
        comment: Option<String>,
        provenance: OverlayProvenance,
    ) -> Result<EditOp> {
        let image = self
            .generation
            .image()
            .ok_or_else(|| SdkError::workspace("function annotation requires an admitted image"))?;
        if !std::ptr::eq(func.code().image(), *image) {
            return Err(SdkError::invalid_argument(
                "function handle belongs to a different Program instance than this workspace",
            ));
        }
        let name = name.into();
        if name.trim().is_empty() {
            return Err(SdkError::invalid_argument(
                "function annotation name must be nonempty",
            ));
        }
        Ok(EditOp::SetFunction {
            key: pc_key(func.address().into()).to_string(),
            name: Some(Stamped::new(name, provenance)),
            comment: comment.map(|c| Stamped::new(c, provenance)),
            return_hint: None,
            param_names: Default::default(),
            param_types: Default::default(),
            locals: Vec::new(),
        })
    }

    /// Preview typed presentation edits atomically without modifying disk state.
    ///
    /// Requires `Capability::WritableOverlay` and an explicit overlay path.
    pub fn preview_annotations(
        &self,
        expected_revision: Option<tx::Revision>,
        policy: tx::ConflictPolicy,
        ops: &[tx::EditOp],
    ) -> Result<tx::PreviewReport> {
        let (path, expected_sha1, expected_base) = self.writable_overlay_target()?;
        tx::preview_with_placement(path, expected_sha1, tx::PlacementExpectation::from_bound_base(expected_base), expected_revision, policy, ops)
            .map_err(SdkError::workspace)
    }

    /// Commit typed presentation edits atomically using `ir_workbench::workspace::tx`.
    ///
    /// Requires `Capability::WritableOverlay` and an explicit overlay path.
    /// Committed edits remain presentation metadata and never become semantic premises.
    pub fn annotate(
        &mut self,
        expected_revision: Option<tx::Revision>,
        policy: tx::ConflictPolicy,
        ops: &[tx::EditOp],
    ) -> Result<tx::CommitResult> {
        let (path, expected_sha1, expected_base) = self.writable_overlay_target()?;
        let (committed, updated_overlay, _hyps) = tx::commit_returning_state_with_placement(
            path,
            expected_sha1,
            tx::PlacementExpectation::from_bound_base(expected_base),
            expected_revision,
            policy,
            ops,
        )
        .map_err(SdkError::workspace)?;
        if let Some(ov) = updated_overlay {
            self.sessions.overlay = Some(ov);
        }
        Ok(committed)
    }

    fn writable_overlay_target(&self) -> Result<(&std::path::Path, &str, Option<u64>)> {
        if !self.generation.capabilities().contains(Capability::WritableOverlay) {
            return Err(SdkError::workspace(
                "overlay annotation requires Capability::WritableOverlay",
            ));
        }
        let path = self
            .sessions
            .overlay_output
            .as_deref()
            .ok_or_else(|| SdkError::workspace("writable overlay requires an overlay path"))?;
        let image = self
            .generation
            .image()
            .ok_or_else(|| SdkError::workspace("writable overlay requires an admitted image"))?;
        Ok((path, image.digest(), Identity::image(image).overlay_base()))
    }
}

impl<T: Target> Code<T, Base> {
    /// Open a generation-scoped workspace bound to this base program.
    ///
    /// Only unmodified [`Program`](crate::program::Program) (`Base`) values may open receipt-capable
    /// workspaces; patched [`Revision<T>`](crate::program::Revision) values are
    /// excluded at compile time so base receipts can never bind to patched code.
    pub fn with_workspace<R>(
        &self,
        opts: WorkspaceOptions,
        use_ws: impl FnOnce(&mut Workspace<'_, T>) -> Result<R>,
    ) -> Result<R> {
        if opts.project.is_some() && opts.summary_package.is_some() {
            return Err(SdkError::invalid_argument(
                "cannot specify both project and summary_package in WorkspaceOptions",
            ));
        }
        let input = match (opts.project.as_deref(), opts.summary_package.as_deref()) {
            (Some(dir), None) => Some(Package::Project(dir)),
            (None, Some(dir)) => Some(Package::Summary(dir)),
            (None, None) => None,
            (Some(_), Some(_)) => unreachable!("checked above"),
        };
        let open_opts = OpenOptions {
            capabilities: opts.capabilities,
            input,
            mxcsr: opts.mxcsr,
            index: opts.index,
            overlay: opts.overlay.as_deref(),
        };
        let image = self.base.admitted();
        let source = self.base.source().map(Arc::clone);
        let mut outcome: Option<Result<R>> = None;
        WorkspaceGeneration::open_shared(Some(image), source, open_opts, |generation, sessions| {
            let mut ws = Workspace {
                generation,
                sessions,
                _target: PhantomData,
            };
            outcome = Some(use_ws(&mut ws));
        })?;
        outcome.expect("workspace callback invoked")
    }
}
