//! Offline queries are validated before they reach the retained QIDX session.
//! Image previews and overlay names are presentation-only.
use crate::error::{Result, SdkError};
pub use crate::inspect::{
    SearchReport, SearchRequest, pointer_matches_for_xref, search_image_report,
};
use arch_gba::{
    bus::{Region, region},
    hardware::Label,
};
use ir_core::ast::Width;
use ir_image::AdmittedImage;
use ir_index::WorkspaceSession;
pub use ir_index::{QueryPresentation, QueryRequest, ValidatedQuery};

fn hardware(address: u32) -> bool {
    matches!(
        region(address),
        Region::Io | Region::Palette | Region::Vram | Region::Oam | Region::GamePakSave
    )
}

fn gba_label(address: u64, width: Width) -> Option<String> {
    let address = u32::try_from(address)
        .ok()
        .filter(|&address| hardware(address))?;
    Some(Label(address, width.bits().div_ceil(8)).to_string())
}

fn indexed_hardware(isa: &str) -> Option<ir_index::driver::HardwareNames<'static>> {
    fn register(name: &str) -> Option<(u64, u64)> {
        arch_gba::hardware::REGISTERS
            .iter()
            .find(|r| r.name == name || r.name.split('/').any(|alias| alias == name))
            .map(|r| (u64::from(r.address), u64::from(r.bytes)))
    }
    (isa == "gba").then_some(ir_index::driver::HardwareNames {
        label: &gba_label,
        resolve_register: &register,
    })
}

pub use crate::options::ReportFormat as Format;

#[derive(Default, Clone, Copy)]
pub struct Resources<'a> {
    pub format: Format,
    pub overlay: Option<&'a ir_index::overlay::Overlay>,
    pub trace: Option<&'a ir_index::trace::Trace>,
    pub image: Option<&'a AdmittedImage>,
    pub project: Option<&'a ir_analysis::project::Project>,
}

pub fn execute(
    session: &mut WorkspaceSession,
    request: QueryRequest,
    resources: Resources<'_>,
    out: impl std::io::Write,
) -> Result<()> {
    let query = request.validate().map_err(SdkError::invalid_argument)?;
    let header = session.header();
    let identity = ir_workbench::workspace::Identity::index(header);
    identity.bind(resources.project)?;
    if let Some(overlay) = resources.overlay {
        identity.check_overlay(overlay)?;
    }
    let presentation = QueryPresentation {
        json: resources.format == Format::Json,
        hardware: indexed_hardware(&header.semantic_contract.isa),
        overlay: resources.overlay,
        trace: resources.trace,
        project: resources.project,
        ..Default::default()
    };
    if let Some(image) = resources.image {
        super::check_index_binding(image, header)?;
        let preview =
            |at, len| crate::inspect::exact_preview(image, at, crate::options::ByteLen::new(len));
        crate::inspect::with_image_word_probe(image, |probe| {
            session.execute_bound(
                &query,
                QueryPresentation {
                    image: Some(&preview),
                    slot_probe: Some(probe),
                    ..presentation
                },
                out,
            )
        })?;
    } else {
        session.execute_bound(&query, presentation, out)?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchPolicy {
    StopOnError,
    Continue,
}

/// Deliver only complete responses. The caller chooses framing and can stream
/// large batches without retaining every row. Row numbers are one-based.
pub fn batch(
    session: &mut WorkspaceSession,
    requests: impl IntoIterator<Item = QueryRequest>,
    resources: Resources<'_>,
    policy: BatchPolicy,
    mut receive: impl FnMut(usize, Result<&[u8]>) -> Result<()>,
) -> Result<()> {
    let mut buffer = Vec::new();
    for (n, request) in requests.into_iter().enumerate() {
        buffer.clear();
        match execute(session, request, resources, &mut buffer) {
            Ok(()) => receive(n + 1, Ok(&buffer))?,
            Err(e) => {
                let error = SdkError::analysis(format!("query {}: {e}", n + 1));
                if policy == BatchPolicy::StopOnError {
                    return Err(error);
                }
                receive(n + 1, Err(error))?;
            }
        }
    }
    Ok(())
}
