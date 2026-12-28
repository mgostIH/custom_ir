//! Four-way CRC32C, two independently proposed projections, and a compact
//! matrix-squaring combine. Requires an x86-64 ELF compiler, not host SIMD.
#![forbid(unsafe_code)]

mod proof;

fn main() -> proof::Result<()> {
    proof::run()?;
    Ok(())
}
