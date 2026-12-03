//! Image identity and lifting assumptions shared by fixture loading and inspection.
#[derive(Clone, Copy)]
pub(super) enum Target {
    Gba,
    X86,
}

impl Target {
    pub(super) const fn fixture_origin(self) -> &'static str {
        match self {
            Self::Gba => "embedded ARMv4T fixture; manifest authorizes code windows and immutable data separately",
            Self::X86 => "embedded x86-64 fixture; assumes 48-bit canonical dynamic data memory spans and canonical dynamic near control targets; other host faults and static noncanonical guards retained",
        }
    }
}

pub(super) fn hex_digest(digest: [u8; 20]) -> String {
    let mut repr = String::with_capacity(40);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(repr, "{byte:02x}");
    }
    repr
}
