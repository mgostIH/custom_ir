use std::fmt;

use crate::{Header, ObjectName};

/// Human-facing JSON retains numeric small values but never rounds a wide
/// address through a consumer's IEEE-754 number representation.
pub fn write_address_json(out: &mut impl std::io::Write, value: &impl serde::Serialize) -> serde_json::Result<()> {
    struct Addresses;
    impl serde_json::ser::Formatter for Addresses {
        fn write_u64<W: ?Sized + std::io::Write>(&mut self, out: &mut W, value: u64) -> std::io::Result<()> {
            if value > (1u64 << 53) - 1 { write!(out, "\"{value:#x}\"") }
            else { serde_json::ser::CompactFormatter.write_u64(out, value) }
        }
    }
    value.serialize(&mut serde_json::Serializer::with_formatter(out, Addresses))
}

mod image;
pub use image::{ImagePreview, ImageReader};

/// Image identity and prose for reports whose format is independent of the archive.
#[derive(serde::Serialize)]
pub struct HeaderMetadata<'a> {
    sha1: &'a str,
    isa: &'a str,
    abi: &'a str,
    view: &'static str,
    contracts: &'a [String],
}

impl<'a> From<&'a Header> for HeaderMetadata<'a> {
    fn from(header: &'a Header) -> Self {
        let semantic = &header.semantic_contract;
        Self { sha1: &semantic.sha1, isa: &semantic.isa, abi: &semantic.abi,
            view: semantic.view.as_str(), contracts: &header.contracts }
    }
}

/// Fingerprint the ordered contract prose as a compact JSON array.
pub fn contracts_sha256(header: &Header) -> Result<String, serde_json::Error> {
    let mut digest = crate::session::sha256::Sha256::new();
    serde_json::to_writer(&mut digest, &header.contracts)?;
    use std::fmt::Write as _;
    let mut hex = String::with_capacity(64);
    for byte in digest.finish() {
        write!(hex, "{byte:02x}").expect("write to string");
    }
    Ok(hex)
}

/// A signed hexadecimal byte offset, including an explicit sign at zero.
pub struct Offset(pub i128);

impl fmt::Display for Offset {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}{:#x}", if self.0 < 0 { "-" } else { "+" }, self.0.unsigned_abs())
    }
}

/// A count with its noun: `1 function`, `0 functions`, `3 functions`.
pub struct Count<'a>(pub usize, pub &'a str);

impl fmt::Display for Count<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{} {}{}", self.0, self.1, if self.0 == 1 { "" } else { "s" })
    }
}

/// An access's address arithmetic as the index spells it, with the
/// displacement added outside a sign-extended word as a signed hex offset
/// like every other displacement (the stored form keeps it decimal).
pub struct Arithmetic<'a>(pub &'a str);

impl fmt::Display for Arithmetic<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let parsed = self.0.strip_prefix("sext_word:").and_then(|form| form.split_once(':'))
            .and_then(|(word, outer)| Some((word, outer.parse::<i64>().ok()?)));
        match parsed {
            Some((word, outer)) => write!(out, "sext_word:{word}:{}", Offset(i128::from(outer))),
            None => out.write_str(self.0),
        }
    }
}

fn last_byte(object: &ObjectName) -> u64 {
    object.base.saturating_add(object.size.saturating_sub(1))
}

/// Lookup over an index's ELF object labels, including overlapping extents and
/// zero-sized symbols (which label exactly one address).
pub struct ObjectLabels<T> {
    objects: T,
    order: Vec<usize>,
    last: Vec<u64>,
}

impl<T: AsRef<[ObjectName]>> ObjectLabels<T> {
    pub fn new(objects: T) -> Self {
        let symbols = objects.as_ref();
        let mut order: Vec<_> = (0..symbols.len()).collect();
        order.sort_unstable_by(|&a, &b| {
            let (a, b) = (&symbols[a], &symbols[b]);
            a.base.cmp(&b.base).then_with(|| a.name.cmp(&b.name)).then_with(|| b.size.cmp(&a.size))
        });
        // The largest extent already covers smaller extents with the same base and name.
        order.dedup_by(|a, b| {
            let (a, b) = (&symbols[*a], &symbols[*b]);
            a.base == b.base && a.name == b.name
        });
        let mut last = vec![0; order.len()];
        Self::index(symbols, &order, &mut last);
        Self { objects, order, last }
    }

    // Implicit balanced tree: each midpoint stores its subtree's last byte.
    fn index(objects: &[ObjectName], order: &[usize], last: &mut [u64]) -> u64 {
        if order.is_empty() { return 0; }
        let mid = order.len() / 2;
        let (left, tail) = last.split_at_mut(mid);
        let (last, right) = tail.split_first_mut().expect("nonempty subtree");
        *last = last_byte(&objects[order[mid]])
            .max(Self::index(objects, &order[..mid], left))
            .max(Self::index(objects, &order[mid + 1..], right));
        *last
    }

    pub fn visit<E>(&self, address: u64, mut found: impl FnMut(&ObjectName) -> Result<(), E>) -> Result<(), E> {
        fn matching<E>(
            objects: &[ObjectName], order: &[usize], last: &[u64], address: u64,
            found: &mut impl FnMut(&ObjectName) -> Result<(), E>,
        ) -> Result<(), E> {
            let mid = order.len() / 2;
            if order.is_empty() || address > last[mid] || address < objects[order[0]].base { return Ok(()); }
            matching(objects, &order[..mid], &last[..mid], address, found)?;
            let object = &objects[order[mid]];
            if address >= object.base {
                if address <= last_byte(object) { found(object)?; }
                matching(objects, &order[mid + 1..], &last[mid + 1..], address, found)?;
            }
            Ok(())
        }
        matching(self.objects.as_ref(), &self.order, &self.last, address, &mut found)
    }

    /// Render `0xADDR (symbol+0xN)` when an object is known, or plain hex otherwise.
    pub fn address(&self, address: u64) -> impl fmt::Display + '_ {
        object_address(Some(self), address)
    }
}

pub fn object_address<T: AsRef<[ObjectName]>>(
    labels: Option<&ObjectLabels<T>>, address: u64,
) -> impl fmt::Display + '_ {
    fmt::from_fn(move |out| {
        write!(out, "{address:#x}")?;
        if let Some(labels) = labels {
            let mut first = true;
            labels.visit(address, |object| -> fmt::Result {
                out.write_str(if first { " (" } else { ", " })?;
                first = false;
                out.write_str(&object.name)?;
                if object.size != 0 { write!(out, "{}", Offset(i128::from(address - object.base)))?; }
                Ok(())
            })?;
            if !first { out.write_str(")")?; }
        }
        Ok(())
    })
}

/// Absolute, half-open byte range. The endpoint may exceed the address width.
pub struct HexRange(pub u128, pub u128);

impl fmt::Display for HexRange {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let space = if out.alternate() { " " } else { "" };
        write!(out, "[{:#x},{space}{:#x})", self.0, self.1)
    }
}
