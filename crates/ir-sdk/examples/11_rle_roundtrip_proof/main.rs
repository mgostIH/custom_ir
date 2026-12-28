//! `cargo run --release -p ir-sdk --example 11_rle_roundtrip_proof`
//!
//! Requires an x86-64 ELF GCC matching the annotated register allocation
//! (tested with GCC 16, select with CC). Machine evidence is the linked .text
//! mapping. The roundtrip theorem is for the inlined driver, not the two calls.
#![forbid(unsafe_code)]

mod proof;

fn main() -> proof::Result<()> {
    proof::run().map(drop)
}
