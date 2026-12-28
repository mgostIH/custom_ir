//! The mutations must reach and refute their intended proof obligations;
//! an unsupported instruction, empty domain or solver timeout is not success.
#![forbid(unsafe_code)]

#[path = "../examples/12_industrial_crc32_proof/proof/mod.rs"]
mod proof;

// Pure original-IR checks: no assembler, compiler or machine image needed.
#[test]
fn barrett_equals_manual_projection() -> proof::Result<()> {
    proof::projection::prove_barrett()
}

#[test]
fn barrett_rejects_flipped_column_bit() -> proof::Result<()> {
    proof::projection::reject_bad_column()
}

#[test]
#[ignore = "slow in debug (~296s) and requires x86-64 pclmul assembler; run `cargo test --release -p ir-sdk --test proof_industrial_crc32 factored_observers_stream_combine_detect_and_reject_corrupt_elfs -- --ignored` or `examples/run_all.sh`"]
fn factored_observers_stream_combine_detect_and_reject_corrupt_elfs() -> proof::Result<()> {
    assert_eq!(
        proof::run()?,
        ["lane transition", "lane transition", "all bytes consumed"]
    );
    Ok(())
}
