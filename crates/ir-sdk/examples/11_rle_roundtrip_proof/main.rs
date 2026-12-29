//! `cargo run --release -p ir-sdk --example 11_rle_roundtrip_proof`
//!
//! Requires an x86-64 ELF GCC matching the annotated register allocation
//! (tested with GCC 16, select with CC). Machine evidence is the linked .text
//! mapping. Both the two-call wrapper and the inlined driver are checked.
//! Set RLE_PROOF_OUT to save the wrapper's canonical live comparison record.
#![forbid(unsafe_code)]

mod proof;

fn main() -> proof::Result<()> {
    proof::run().map(drop)
}
