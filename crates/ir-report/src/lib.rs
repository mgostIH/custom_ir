//! Human and LLM presentation of analyzed modules: compact text briefs, the
//! deterministic NDJSON dossier, focused slice queries, and project overlays.
//! Rendering never feeds back into analysis or the index.
pub mod brief;
pub mod dossier;
pub mod ir_json;
pub mod pseudo;
mod render;
