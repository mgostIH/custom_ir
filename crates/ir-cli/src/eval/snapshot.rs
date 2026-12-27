//! CLI snapshot replay delegating capture checks and execution to `ir_sdk::eval`.

use super::*;

pub(super) use ir_sdk::eval::check_boot_code;

impl ValidatedSnapshot {
    pub(crate) fn evaluate(
        self,
        image: &Image,
        index: Option<&mut WorkspaceSession>,
        trace: &ir_index::trace::Trace,
    ) -> Result<Value, String> {
        let Self { id, entry_override, single } = self;
        trace.check_image(image.digest())?;
        if let Some(index) = &index {
            trace.check_image(&index.header().semantic_contract.sha1)?;
        }
        if trace.image_base != crate::trace_audit::image_base(image)
            || trace.module_base != trace.image_base
        {
            return Err(format!(
                "snapshot runtime base {:#x} does not match guest image base {:#x}",
                trace.module_base,
                crate::trace_audit::image_base(image)
            ));
        }
        let capture = trace
            .snapshots
            .get(&id)
            .ok_or_else(|| format!("unknown trace snapshot id {id:?}"))?;
        let mut result = single_run(
            image,
            index,
            single,
            RunOptions {
                captured: Some((capture, entry_override)),
                ..Default::default()
            },
        )?;
        result["snapshot_id"] = json!(id);
        result["provenance"] = json!(ir_index::trace::PROVENANCE);
        Ok(result)
    }
}
