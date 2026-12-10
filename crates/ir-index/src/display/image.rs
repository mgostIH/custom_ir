use std::fmt;

use serde::Serialize;

/// Bytes from the loaded image before execution, never a runtime read.
#[derive(Serialize)]
pub struct ImagePreview {
    pub address: u64,
    pub length: usize,
    pub section: String,
    pub section_start: u64,
    pub section_end: u64,
    pub immutable: bool,
    pub hex: String,
    pub utf8: String,
    pub utf16le: String,
}

impl fmt::Display for ImagePreview {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "initial-image-bytes at {:#x} ({} bytes, {:?} [{:#x}..{:#x}), immutable={}): {}",
            self.address, self.length, self.section, self.section_start, self.section_end, self.immutable, self.hex)?;
        if !self.utf8.is_empty() { write!(out, "; UTF-8 {:?}", self.utf8)?; }
        if !self.utf16le.is_empty() { write!(out, "; UTF-16LE {:?}", self.utf16le)?; }
        Ok(())
    }
}

pub type ImageReader<'a> = dyn Fn(u64, usize) -> Option<ImagePreview> + 'a;
