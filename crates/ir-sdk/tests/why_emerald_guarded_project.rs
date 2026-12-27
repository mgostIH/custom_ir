//! Opt-in binary-only test for exact export and composition on paired Emerald images.
use std::{error::Error, path::Path};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

use ir_sdk::{
    Gba, MxcsrPolicy, Program,
    index::why::{self, Kind, Request, Settings},
    verify::ReceiptSession,
};
use serde_json::{Value, json};
#[test]
#[ignore = "requires IR_TEST_GUARDED_PROJECT and POKEEMERALD_DIR"]
fn guarded_project_consumer_observations() -> Result<()> {
    let checkout = std::path::PathBuf::from(std::env::var("POKEEMERALD_DIR")?);
    let packages = std::env::var("IR_TEST_GUARDED_PROJECT")?;
    let p = Program::<Gba>::open_gba(
        checkout.join("pokeemerald.gba"),
        Some(&checkout.join("pokeemerald.elf")),
    )?;
    let receipts = ReceiptSession::load_program(Path::new(&packages), &p, MxcsrPolicy::Checked)
        .map_err(|e| e.to_string())?;
    let guard = |name: &str| -> Result<Value> {
        let report = why::machine(
            p.function_by_name(name)?,
            Request {
                kind: Kind::GuardedReturn,
                site: None,
                value: None,
                verify: false,
            },
            &Settings {
                receipts: Some(receipts.as_session()),
                ..Default::default()
            },
        )?;
        Ok(report.observations().clone())
    };
    let name = "GetNatureFromPersonality";
    let nature = guard(name)?;
    let binding = &nature["observations"][0];
    assert_eq!(binding["receipt"]["method"], "ExactInductive", "{nature}");
    assert_eq!(
        binding["postcondition"]["projection"]["method"],
        "ExactInductive"
    );
    assert_ne!(
        binding["postcondition"]["claim"],
        binding["receipt"]["claim"]
    );
    assert_eq!(
        binding["required_guards"][0]["unsigned"],
        json!([4, 4294967295u64]),
        "{binding}"
    );
    assert_eq!(binding["entry_values"], json!([25]));
    assert_eq!(binding["discharge"], "proved");
    assert_eq!(binding["proof_scope"], "lifted_cfg_only");
    let random = guard("ScrCmd_random")?;
    let residual = &random["observations"][0];
    assert_eq!(residual["zero_possible"], json!([true]), "{random}");
    assert_eq!(residual["discharge"], "residual_required");
    assert_eq!(residual["complement"], "original_body");

    let check = p
        .function_by_name(name)?
        .check()
        .with_receipts(receipts.as_session())
        .bounds("return", "r0")
        .require_reachable()
        .run()?;
    assert_eq!(check.outcome(), ir_workbench::claim::Outcome::Unknown);
    let row = serde_json::to_value(&check.results()[0])?;
    assert_eq!(row["evidence_kind"], "inconclusive_open_cfg", "{row}");
    assert!(row["outer"].is_null());
    assert_eq!(
        row["lifted_cfg"]["property"]["outer"]["unsigned"],
        json!([0, 24]),
        "{row}"
    );
    assert_eq!(row["status"], "unknown", "{row}");
    assert_eq!(row["lifted_cfg"]["status"], "proved", "{row}");
    assert_eq!(row["site_reachability"], "witnessed", "{row}");
    assert_eq!(
        row["reachability_witness"]["provenance"], "original_body_replay",
        "{row}"
    );
    Ok(())
}
