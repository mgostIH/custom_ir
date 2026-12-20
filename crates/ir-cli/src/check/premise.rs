use super::*;

#[derive(serde::Serialize)]
pub(super) struct CallerPremise<'a> {
    #[serde(flatten)]
    pub(super) ranges: &'a ir_index::CallerRanges,
    scope: &'static str,
    image_sha1: &'a str,
    entry: ir_analysis::Pc,
    contracts_sha256: String,
    declared_callers: bool,
    proved_receipt_callers: bool,
}

pub(super) fn caller_premise<'a>(
    index: &'a ir_index::Index,
    subject: &Subject<'_, '_>,
    source: &Source<'_>,
) -> Result<CallerPremise<'a>, String> {
    let contract = &index.header.semantic_contract;
    let Source::Bound { image, .. } = source else {
        return Err("caller ranges require a guest image".into());
    };
    image.check_index(&index.header)?;
    claim::audit_boot_ranges(image,&index.header)?;
    let mxcsr = source.mxcsr();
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
        source.aligned(),
        executable::mxcsr(mxcsr),
        || subject.admission.ok_or(NumericRejection::MissingConcreteEvidence),
    ) {
        NumericAdmission::Admitted(token) => token,
        NumericAdmission::Withheld(reason) => {
            return Err(format!("caller-range index mapping or analysis assumptions do not match check: {reason}"));
        }
    };
    let entry = subject.entry.ok_or("caller ranges require a guest entry")?.into();
    let f = index.functions.iter().find(|f| f.entry == entry).ok_or("function absent from caller-range index")?;
    let ranges = token.callers(f).ok_or("no observed caller ranges for this entry")?;
    Ok(CallerPremise {
        ranges,
        scope: if ranges.callers_closed { "closed_callers" } else { "observed_callers_only" },
        entry,
        image_sha1: &contract.sha1,
        contracts_sha256: ir_index::display::contracts_sha256(&index.header).map_err(|e| e.to_string())?,
        declared_callers: f.joined().declared_callers,
        proved_receipt_callers: f.joined().proved_receipt_callers,
    })
}
