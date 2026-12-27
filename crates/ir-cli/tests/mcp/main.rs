#[path = "../support/eval_elf.rs"]
mod eval_elf;

#[path = "../../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs the baked PE fixture")]
mod pe_fixture;

mod check;
mod evaluate;
mod helpers;
mod inspection;
mod patch;
mod query;
mod runtime_overlay;
mod startup;
