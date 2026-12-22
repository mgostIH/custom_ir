//! Bounded reads for on-disk inputs to the analysis tools.
use std::{fs::File, io::{self, Read}, path::Path};

/// Reject overlarge files before allocating. Also enforce the limit while reading:
/// metadata alone cannot bound a file that grows after opening.
pub fn read_file(path: &Path, limit: usize) -> io::Result<Vec<u8>> {
    // Stat before opening so non-regular paths (such as FIFOs without a writer)
    // fail immediately instead of blocking inside `File::open`.
    let pre = std::fs::metadata(path)?;
    if !pre.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    let mut file = File::open(path)?;
    let too_large = || io::Error::new(io::ErrorKind::InvalidData, format!("file exceeds {limit}-byte limit"));
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    let len = meta.len();
    if len > limit as u64 { return Err(too_large()); }
    let mut bytes = Vec::with_capacity(len as usize);
    (&mut file).take(limit as u64).read_to_end(&mut bytes)?;
    if bytes.len() == limit {
        match file.read_exact(&mut [0]) {
            Ok(()) => return Err(too_large()),
            Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => (),
            Err(error) => return Err(error),
        }
    }
    Ok(bytes)
}
