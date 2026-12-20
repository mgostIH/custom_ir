use std::fmt;

use crate::{Header, ObjectName, SemanticContract};
use ir_analysis::Pc;

/// Keep the boundaries between fields visible even for user-supplied labels.
pub fn text_token(text: &str) -> impl fmt::Display + '_ {
    fmt::from_fn(move |out| {
        if text.is_empty() || text.chars().any(|c| c.is_control() || matches!(c, '=' | ',' | '{' | '}' | '[' | ']' | '"' | '\\')) {
            write!(out, "{text:?}")
        } else { out.write_str(text) }
    })
}

/// A discovery union can combine ordinary host candidates with a linked
/// dispatch. Only attribute the exact edge or validated table word to the DLL.
pub fn linked_targets<'a>(site: &'a crate::IndirectRecord, calls: &'a [crate::CallEdge],
    tables: &'a [crate::DispatchTable]) -> impl Iterator<Item = Pc> + 'a {
    let evidence = &site.evidence;
    let edges = site.source.filter(|_| evidence.conditions.linked_library).into_iter().flat_map(move |source| {
        calls.iter().filter(move |edge| edge.source == source && edge.kind == crate::EdgeKind::IndirectLinked)
            .map(|edge| edge.target)
    });
    let slots = evidence.linked_table.into_iter().chain(evidence.linked_exports.iter().map(|e| e.stamp.table))
        .filter_map(move |base| crate::dispatch::layout(tables, base)?.slot(evidence.slot?.offset));
    edges.chain(slots).filter(|pc| site.targets.binary_search(pc).is_ok())
}

/// Corroborate an annotated undefined-flag read with the complete original
/// instruction, not just a nonempty source annotation. This checks the
/// encoding, not the authenticity of a supplied function or its provenance.
pub fn x86_undefined_flags(source: &ir_core::provenance::SourceInst) -> bool {
    use arch_common::{Lifter, Window};
    use ir_core::ast::{Op, Width};
    !source.bytes.is_empty() && arch_x86::X86.lift(Window { address: source.address, bytes: &source.bytes })
        .is_ok_and(|unit| unit.len == source.bytes.len() && unit.function.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| i.op == Op::ReadInput(arch_x86::UNDEFINED_FLAGS, Width::B16)))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnEncoding {
    Machine,
    Native { link_bit: Option<bool> },
}

impl ReturnEncoding {
    /// Recognizing a conventional encoding is not a machine-return proof.
    pub fn is_native(abi: &arch_common::Abi<'_>, inst: &ir_core::provenance::SourceInst) -> bool {
        match abi.return_address {
            arch_common::ReturnAddress::Stack { context, .. } => inst.address.context == context
                && ir_analysis::frame::has_stack_return(abi) && arch_x86::is_return_encoding(&inst.bytes),
            arch_common::ReturnAddress::Link { reg, .. } => arch_mips::Vr4300::is_return_encoding(inst, reg),
            arch_common::ReturnAddress::Interwork { reg } => reg == arch_common::registers::gba::LR && arch_common::registers::gba::return_encoding(inst) == Some(arch_common::registers::gba::ReturnEncoding::Conventional),
            arch_common::ReturnAddress::None => false,
        }
    }

    pub fn label(self) -> &'static str {
        match self { Self::Machine => "machine_return", Self::Native { .. } => "native_return_encoding" }
    }
}

/// A display coordinate, never a new address in the indexed program.
#[derive(Clone, Copy)]
pub struct LinkedAddress<'a> {
    pub name: &'a str,
    pub rva: u64,
    pub va: u64,
}

impl fmt::Display for LinkedAddress<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}+{:#x} ({:#x})", text_token(self.name), self.rva, self.va)
    }
}

impl LinkedAddress<'_> {
    pub fn pc(self, context: u32) -> impl fmt::Display {
        fmt::from_fn(move |out| {
            write!(out, "{self}")?;
            if context != 0 { write!(out, "/ctx{context}")?; }
            Ok(())
        })
    }
}

/// Only the placed image extent, not the unused part of its window, has a native VA.
pub fn linked_address(contract: &SemanticContract, address: u64) -> Option<LinkedAddress<'_>> {
    let library = contract.library_for(address)?;
    let rva = address - library.placement.window;
    Some(LinkedAddress { name: &library.name, rva, va: library.placement.start + rva })
}

pub fn pc(contract: Option<&SemanticContract>, pc: Pc) -> impl fmt::Display + '_ {
    fmt::from_fn(move |out| {
        if let Some(link) = contract.and_then(|c| linked_address(c, pc.1)) {
            write!(out, "{}", link.pc(pc.0))
        } else { write!(out, "{pc}") }
    })
}

#[test]
fn linked_pc_keeps_context_and_escapes_control_characters() {
    let link = LinkedAddress { name: "shared\nlib\t\u{1b}", rva: 0x40, va: 0x2040 };
    assert_eq!(link.pc(1).to_string(), r#""shared\nlib\t\u{1b}"+0x40 (0x2040)/ctx1"#);
}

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
    let mut digest = arch_common::sha256::Sha256::new();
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

/// Address arithmetic with a signed hexadecimal displacement outside the word.
pub struct Arithmetic(pub crate::AddressArithmetic);

impl fmt::Display for Arithmetic {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            crate::AddressArithmetic::Native => out.write_str("native"),
            crate::AddressArithmetic::SignExtended { word, outer_offset } =>
                write!(out, "sext_word:{}:{}", word.bits(), Offset(i128::from(outer_offset))),
        }
    }
}

/// Address arithmetic with a decimal displacement outside the word.
pub struct DecimalArithmetic(pub crate::AddressArithmetic);

impl fmt::Display for DecimalArithmetic {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            crate::AddressArithmetic::Native => out.write_str("native"),
            crate::AddressArithmetic::SignExtended { word, outer_offset } =>
                write!(out, "sext_word:{}:{outer_offset}", word.bits()),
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
