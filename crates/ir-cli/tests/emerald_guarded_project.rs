//! Opt-in binary-only test for exact export and composition on paired Emerald images.
use std::{error::Error, path::Path};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

#[path="support/guarded.rs"] mod guarded;

#[test]
#[ignore = "requires IR_TEST_GUARDED_PROJECT and POKEEMERALD_DIR"]
fn guarded_project_consumer_observations() -> Result<()> {
    guarded::consume(Path::new(&std::env::var("POKEEMERALD_DIR")?),Path::new(&std::env::var("IR_TEST_GUARDED_PROJECT")?))
}
