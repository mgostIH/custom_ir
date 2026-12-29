//! Four-way PCLMULQDQ and scalar CRC32B refine the same CRC32C stream.
//! Requires an x86-64 ELF compiler, not host SIMD.
#![forbid(unsafe_code)]

mod proof;

fn main() -> proof::Result<()> {
    proof::run()?;
    Ok(())
}
