//! A caller envelope is a premise even for a closed caller set.
use super::MachineSubject;
use ir_index::{NumericAdmission, NumericRejection};

#[derive(serde::Serialize)]
pub struct CallerPremise<'a> {
    #[serde(flatten)]
    pub ranges: &'a ir_index::CallerRanges,
    pub scope: &'static str,
    pub image_sha1: &'a str,
    pub entry: ir_analysis::Pc,
    pub contracts_sha256: String,
    pub declared_callers: bool,
    pub proved_receipt_callers: bool,
}

/// Authenticate the snapshot before projecting observed caller ranges as premises.
pub fn caller_premise<'a>(
    session: &'a mut ir_index::WorkspaceSession,
    subject: &MachineSubject<'_>,
) -> Result<CallerPremise<'a>, String> {
    let index = session.report_snapshot()?;
    let contract = &index.header.semantic_contract;
    let image = subject.image();
    crate::workspace::Identity::image(image).check_index(contract)?;
    super::audit_boot_ranges(image, &index.header)?;

    if subject.boot_mapping.is_some_and(|region| {
        contract.memory_regions != [region]
            || !contract.boot_rodata.is_empty()
            || contract.admission.readonly_sha256.is_some()
    }) {
        return Err("caller-range index mapping or analysis assumptions do not match check".into());
    }
    let token = match ir_index::AdmissionCapabilities::numeric(
        index,
        subject.placement,
        subject.aligned,
        if subject.mxcsr {
            ir_index::MxcsrAssumption::DefaultControlsAtOpSites
        } else {
            ir_index::MxcsrAssumption::Checked
        },
        || {
            subject
                .admission
                .ok_or(NumericRejection::MissingConcreteEvidence)
        },
    ) {
        NumericAdmission::Admitted(token) => token,
        NumericAdmission::Withheld(reason) => {
            return Err(format!(
                "caller-range index mapping or analysis assumptions do not match check: {reason}"
            ));
        }
    };
    let entry = subject
        .entry
        .ok_or("caller ranges require a guest entry")?
        .into();
    let f = index
        .functions
        .iter()
        .find(|f| f.entry == entry)
        .ok_or("function absent from caller-range index")?;
    let ranges = token
        .callers(f)
        .ok_or("no observed caller ranges for this entry")?;
    Ok(CallerPremise {
        ranges,
        scope: if ranges.callers_closed {
            "closed_callers"
        } else {
            "observed_callers_only"
        },
        entry,
        image_sha1: &contract.sha1,
        contracts_sha256: ir_index::display::contracts_sha256(&index.header)
            .map_err(|e| e.to_string())?,
        declared_callers: f.joined().declared_callers,
        proved_receipt_callers: f.joined().proved_receipt_callers,
    })
}
