//! Thin CLI adapter validating `ir_sdk::concolic` seeds against `eval --seed` schema v1.

use serde_json::Value;

pub(super) fn validate_emitted_seed(payload: &Value) -> Result<(), String> {
    let mut encoded = serde_json::to_vec(payload).map_err(|e| e.to_string())?;
    encoded.push(b'\n');
    crate::eval::validate_seed_json(&encoded)
        .map_err(|e| format!("emitted seed failed eval --seed admission check: {e}"))
}
