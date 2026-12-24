use std::fs::{self, File};

use ir_analysis::Pc;
use ir_index::Index;
use serde_json::{Value, json};

use helpers::{Client, TempDir, assert_tool_bytes, binary, boot_payload, cli_output, output, path_text};

#[path = "../support/eval_elf.rs"]
mod eval_elf;

#[path = "../support/contract_matrix.rs"]
mod contract_matrix;

#[path = "../support/guest_coordinates.rs"]
mod guest_coordinates;

#[path = "../support/schema_coverage.rs"]
mod schema_coverage;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../support/runtime_elf.rs"]
mod runtime_elf;

#[path = "../../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs the baked PE fixture")]
mod pe_fixture;

mod audit_learn;
mod check;
mod evaluate;
mod helpers;
mod inspection;
mod patch;
mod query;
mod runtime_overlay;
mod startup;
mod trace;
