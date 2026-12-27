//! Machine, project and archive contracts exercised through the owning libraries and CLI.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "support/revision_views.rs"]
mod revision_views;
use ir_analysis::Pc;
use ir_index::Index;
use serde_json::{Value, json};
use std::fs::{self, File};

#[path = "support/eval_elf.rs"]
mod eval_elf;
#[path = "support/fixtures.rs"]
mod fixtures;
use fixtures::{TempDir, boot_payload, cli_output, path_text, symbol_index};
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(
    dead_code,
    reason = "only the baked PE and split-loader fixtures are used"
)]
mod pe_fixture;

#[path = "support/archive_queries.rs"]
mod archive_queries;
#[path = "support/bound_views.rs"]
mod bound_views;
#[path = "support/contract_matrix.rs"]
mod contract_matrix;
#[path = "support/guest_coordinates.rs"]
mod guest_coordinates;
#[path = "support/guest_queries.rs"]
mod guest_queries;
#[path = "support/presentation.rs"]
mod presentation;
