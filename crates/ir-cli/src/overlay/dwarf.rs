//! Bounded DWARF reader for presentation-only ELF metadata. Unrecognized form
//! encodings fail closed; unsupported location programs are never executed.
use std::collections::BTreeMap;

use ir_analysis::Pc;
use ir_index::overlay::{FunctionNote, Overlay, OverlayProvenance, StructDef, StructField, pc_key};
use object::{Object, ObjectSection};

pub(super) const MAX_ELF_BYTES: usize = 256 << 20;
const MAX_DEBUG_BYTES: usize = 64 << 20;
const MAX_DIES: usize = 262_144;
const MAX_ABBREVS: usize = 16_384;
const MAX_ATTRS: usize = 128;
const MAX_DEPTH: usize = 128;
const MAX_NAME: usize = 4096;
type Result<T, E = String> = std::result::Result<T, E>;

#[derive(Clone, Copy)]
struct Reader<'a> { bytes: &'a [u8], at: usize, little: bool }

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], little: bool) -> Self { Self { bytes, at: 0, little } }
    fn empty(self) -> bool { self.at == self.bytes.len() }
    fn take(&mut self, n: usize) -> Result<&'a [u8]> {
        let end = self.at.checked_add(n).ok_or("DWARF offset overflow")?;
        let bytes = self.bytes.get(self.at..end).ok_or("truncated DWARF data")?;
        self.at = end;
        Ok(bytes)
    }
    fn byte(&mut self) -> Result<u8> { Ok(self.take(1)?[0]) }
    fn number(&mut self, n: usize) -> Result<u64> {
        let bytes = self.take(n)?;
        let mut word = [0; 8];
        if self.little { word[..n].copy_from_slice(bytes); Ok(u64::from_le_bytes(word)) }
        else { word[8 - n..].copy_from_slice(bytes); Ok(u64::from_be_bytes(word)) }
    }
    fn unsigned(&mut self) -> Result<u64> {
        let mut value = 0;
        for shift in (0..=63).step_by(7) {
            let byte = self.byte()?;
            if shift == 63 && byte > 1 { return Err("DWARF ULEB128 overflow".into()); }
            value |= u64::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 { return Ok(value); }
        }
        Err("unterminated DWARF ULEB128".into())
    }
    fn signed(&mut self) -> Result<i64> {
        let mut value = 0i128;
        for shift in (0..=63).step_by(7) {
            let byte = self.byte()?;
            value |= i128::from(byte & 0x7f) << shift;
            if byte & 0x80 == 0 {
                if byte & 0x40 != 0 { value -= 1i128 << (shift + 7); }
                return i64::try_from(value).map_err(|_| "DWARF SLEB128 overflow".into());
            }
        }
        Err("unterminated DWARF SLEB128".into())
    }
    fn string(&mut self) -> Result<&'a str> {
        let tail = &self.bytes[self.at..];
        let n = tail.iter().take(MAX_NAME + 1).position(|&b| b == 0).ok_or("unterminated or oversized DWARF string")?;
        let bytes = self.take(n + 1)?;
        std::str::from_utf8(&bytes[..n]).map_err(|_| "DWARF string is not UTF-8".into())
    }
    fn at(bytes: &'a [u8], offset: u64, little: bool) -> Result<Self> {
        let at = usize::try_from(offset).map_err(|_| "DWARF offset overflow")?;
        if at > bytes.len() { return Err("DWARF offset outside section".into()); }
        Ok(Self { bytes, at, little })
    }
}

struct Sections<'a> {
    info: &'a [u8], abbrev: &'a [u8], strings: &'a [u8], line_strings: &'a [u8],
    string_offsets: &'a [u8], addresses: &'a [u8], little: bool,
}

struct Attribute { name: u64, form: u64, implicit: i64 }
struct Abbrev { tag: u64, children: bool, attrs: Vec<Attribute> }
type Abbrevs = BTreeMap<u64, Abbrev>;

fn abbreviations(reader: &mut Reader<'_>, budget: &mut usize) -> Result<Abbrevs> {
    let mut result = BTreeMap::new();
    loop {
        let code = reader.unsigned()?;
        if code == 0 { return Ok(result); }
        *budget = budget.checked_sub(1).ok_or("DWARF abbreviation limit exceeded")?;
        let tag = reader.unsigned()?;
        if tag == 0 { return Err("invalid zero DWARF tag".into()); }
        let children = match reader.byte()? { 0 => false, 1 => true, _ => return Err("invalid DWARF child flag".into()) };
        let mut attrs = Vec::new();
        loop {
            let (name, form) = (reader.unsigned()?, reader.unsigned()?);
            if name == 0 && form == 0 { break; }
            if name == 0 || form == 0 || attrs.len() >= MAX_ATTRS { return Err("invalid or oversized DWARF abbreviation".into()); }
            let implicit = if form == 0x21 { reader.signed()? } else { 0 };
            attrs.push(Attribute { name, form, implicit });
        }
        if result.insert(code, Abbrev { tag, children, attrs }).is_some() {
            return Err("duplicate DWARF abbreviation code".into());
        }
    }
}

struct Unit {
    offset: u64, offset_size: usize, address_size: usize, version: u64,
    string_base: Option<u64>, address_base: Option<u64>,
}

#[derive(Clone, Copy)]
enum Value<'a> {
    Unused, Number(u64), Signed(i64), Text(&'a str), Bytes(&'a [u8]), Reference(u64), StringIndex(u64), AddressIndex(u64),
}

impl Value<'_> {
    fn number(self) -> Option<u64> {
        match self {
            Self::Number(n) => Some(n),
            Self::Signed(n) => n.try_into().ok(),
            Self::Unused | Self::Text(_) | Self::Bytes(_) | Self::Reference(_) | Self::StringIndex(_) | Self::AddressIndex(_) => None,
        }
    }
    fn reference(self) -> Option<u64> { if let Self::Reference(at) = self { Some(at) } else { None } }
}

fn form<'a>(reader: &mut Reader<'a>, sections: &Sections<'a>, unit: &Unit, attr: &Attribute) -> Result<Value<'a>> {
    let mut form = attr.form;
    if form == 0x16 {
        form = reader.unsigned()?;
        if matches!(form, 0x16 | 0x21) { return Err("invalid indirect DWARF form".into()); }
    }
    let offset_size = unit.offset_size;
    let offset = |raw: u64| unit.offset.checked_add(raw).ok_or("DWARF reference overflow");
    let length = |n: u64| usize::try_from(n).map_err(|_| "DWARF block too large".to_owned());
    Ok(match form {
        0x01 => Value::Number(reader.number(unit.address_size)?),
        0x03 | 0x04 | 0x09 | 0x0a | 0x18 => {
            let len = match form { 0x03 => reader.number(2)?, 0x04 => reader.number(4)?, 0x0a => reader.number(1)?, _ => reader.unsigned()? };
            Value::Bytes(reader.take(length(len)?)?)
        }
        0x05 => Value::Number(reader.number(2)?), 0x06 => Value::Number(reader.number(4)?),
        0x07 => Value::Number(reader.number(8)?), 0x0b => Value::Number(reader.number(1)?),
        0x08 => Value::Text(reader.string()?),
        0x0c => match reader.byte()? { flag @ (0 | 1) => Value::Number(flag.into()), _ => return Err("invalid DWARF flag".into()) },
        0x0d => Value::Signed(reader.signed()?),
        0x0e | 0x1f => {
            let bytes = if form == 0x0e { sections.strings } else { sections.line_strings };
            Value::Text(Reader::at(bytes, reader.number(offset_size)?, reader.little)?.string()?)
        }
        0x0f | 0x22 | 0x23 => Value::Number(reader.unsigned()?),
        0x10 => Value::Reference(reader.number(if unit.version == 2 { unit.address_size } else { offset_size })?),
        0x11..=0x14 => Value::Reference(offset(reader.number(1 << (form - 0x11))?)?),
        0x15 => Value::Reference(offset(reader.unsigned()?)?),
        0x17 => Value::Number(reader.number(offset_size)?),
        0x19 => Value::Number(1),
        0x1a => Value::StringIndex(reader.unsigned()?),
        0x1b => Value::AddressIndex(reader.unsigned()?),
        0x1c => { reader.take(4)?; Value::Unused }
        0x1d | 0x1f20 | 0x1f21 => { reader.take(offset_size)?; Value::Unused }
        0x1e => { reader.take(16)?; Value::Unused }
        0x20 | 0x24 => { reader.take(8)?; Value::Unused }
        0x21 => Value::Signed(attr.implicit),
        0x25..=0x28 => Value::StringIndex(reader.number((form - 0x24) as usize)?),
        0x29..=0x2c => Value::AddressIndex(reader.number((form - 0x28) as usize)?),
        0x1f01 => Value::AddressIndex(reader.unsigned()?),
        0x1f02 => Value::StringIndex(reader.unsigned()?),
        _ => return Err(format!("unsupported DWARF form {form:#x}")),
    })
}

impl<'a> Sections<'a> {
    fn resolve(&self, unit: &Unit, value: Value<'a>) -> Result<Value<'a>> {
        let indexed = |section, base: Option<u64>, index: u64, width: usize| {
            let at = index.checked_mul(width as u64).and_then(|off| base?.checked_add(off)).ok_or("invalid DWARF index or missing base")?;
            Reader::at(section, at, self.little)?.number(width)
        };
        Ok(match value {
            Value::StringIndex(index) => {
                let offset = indexed(self.string_offsets, unit.string_base, index, unit.offset_size)?;
                Value::Text(Reader::at(self.strings, offset, self.little)?.string()?)
            }
            Value::AddressIndex(index) => Value::Number(indexed(self.addresses, unit.address_base, index, unit.address_size)?),
            value @ (Value::Unused | Value::Number(_) | Value::Signed(_) | Value::Text(_) | Value::Bytes(_) | Value::Reference(_)) => value,
        })
    }
}

#[derive(Default)]
struct Die<'a> {
    tag: u64, parent: Option<usize>, name: Option<&'a str>, low_pc: Option<u64>, size: Option<u64>,
    ty: Option<u64>, origin: Option<u64>, member: Option<i64>, declaration: bool, bit_field: bool,
    encoding: Option<u64>, register: Option<u64>, calling: Option<u64>,
}

fn member(value: Value<'_>, little: bool) -> Result<Option<i64>> {
    Ok(match value {
        Value::Signed(n) => Some(n),
        Value::Number(n) => Some(i64::try_from(n).map_err(|_| "DWARF member offset overflow")?),
        Value::Bytes(bytes) if !bytes.is_empty() => {
            let mut reader = Reader::new(bytes, little);
            let offset = match reader.byte()? {
                0x10 | 0x23 => i64::try_from(reader.unsigned()?).map_err(|_| "DWARF member offset overflow")?,
                0x11 => reader.signed()?,
                opcode @ 0x30..=0x4f => i64::from(opcode - 0x30),
                _ => return Ok(None),
            };
            reader.empty().then_some(offset)
        }
        Value::Unused | Value::Text(_) | Value::Bytes(_) | Value::Reference(_) | Value::StringIndex(_) | Value::AddressIndex(_) => None,
    })
}

fn direct_register(bytes: &[u8], little: bool) -> Result<Option<u64>> {
    let mut reader = Reader::new(bytes, little);
    if reader.empty() { return Ok(None); }
    let reg = match reader.byte()? {
        op @ 0x50..=0x6f => u64::from(op - 0x50),
        0x90 => reader.unsigned()?,
        _ => return Ok(None),
    };
    Ok(reader.empty().then_some(reg))
}

fn register_name(arch: object::Architecture, reg: u64) -> Option<&'static str> {
    use arch_common::Lifter;
    use object::Architecture::{Arm, Mips, Mips64, X86_64};
    use ir_core::ast::RegId;
    match (arch, reg) {
        (X86_64, 0..=15) => Some([
            "rax", "rdx", "rcx", "rbx", "rsi", "rdi", "rbp", "rsp",
            "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
        ][reg as usize]),
        (X86_64, 17..=32) => Some([
            "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7",
            "xmm8", "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ][(reg - 17) as usize]),
        (Arm, 0..=15) => arch_gba::Gba.register(RegId(reg as u16)).map(|reg| reg.name),
        (Mips | Mips64, 0..=31) => arch_mips::Vr4300.register(RegId(reg as u16)).map(|reg| reg.name),
        _ => None,
    }
}

struct Entries<'a> { dies: Vec<Die<'a>>, at: BTreeMap<u64, usize> }

impl<'a> Entries<'a> {
    fn get(&self, offset: u64) -> Option<&Die<'a>> { self.dies.get(*self.at.get(&offset)?) }

    fn type_of(&self, die: &Die<'a>) -> Option<&Die<'a>> {
        self.get(die.ty.or_else(|| self.get(die.origin?)?.ty)?)
    }

    fn integer_scalar(&self, die: &Die<'a>) -> bool {
        let mut ty = self.type_of(die);
        for _ in 0..MAX_DEPTH {
            let Some(die) = ty else { return false; };
            match die.tag {
                0x0f | 0x10 | 0x42 => return die.size.is_some_and(|size| size <= 8),
                0x24 => return die.size.is_some_and(|size| size <= 8) && matches!(die.encoding, Some(0x02 | 0x05..=0x08)),
                0x16 | 0x26 | 0x35 | 0x37 | 0x47 => ty = self.type_of(die),
                _ => return false,
            }
        }
        false
    }

    fn name<'s>(&'s self, mut die: &'s Die<'a>) -> Option<&'a str> {
        for _ in 0..MAX_DEPTH {
            if let Some(name) = die.name.filter(|name| !name.trim().is_empty()) { return Some(name); }
            die = self.get(die.origin?)?;
        }
        None
    }

    fn member_type<'s>(&'s self, mut ty: &'s Die<'a>) -> (Option<u64>, Option<&'a str>) {
        let hint = self.name(ty);
        for _ in 0..MAX_DEPTH {
            if let Some(size) = ty.size { return (Some(size), hint.or_else(|| self.name(ty))); }
            if !matches!(ty.tag, 0x16 | 0x26 | 0x35 | 0x37 | 0x47) { break; }
            let Some(next) = ty.ty.and_then(|offset| self.get(offset)) else { break; };
            ty = next;
        }
        (None, hint)
    }
}

fn parse<'a>(sections: &Sections<'a>) -> Result<Entries<'a>> {
    let mut info = Reader::new(sections.info, sections.little);
    let mut entries = Entries { dies: Vec::new(), at: BTreeMap::new() };
    let mut tables = BTreeMap::new();
    let mut abbrev_budget = MAX_ABBREVS;
    let mut attribute_budget = 2_000_000usize;
    let mut string_budget = MAX_DEBUG_BYTES;
    while !info.empty() {
        let offset = info.at as u64;
        let (offset_size, len) = match info.number(4)? {
            0xffff_ffff => (8, info.number(8)?),
            0xffff_fff0..=0xffff_fffe => return Err("reserved DWARF unit length".into()),
            len => (4, len),
        };
        let data_start = info.at as u64;
        let len = usize::try_from(len).map_err(|_| "DWARF unit length overflow")?;
        let mut reader = Reader::new(info.take(len)?, sections.little);
        let version = reader.number(2)?;
        if !(2..=5).contains(&version) { return Err(format!("unsupported DWARF version {version}")); }
        let (address_size, abbrev_at) = if version < 5 {
            let abbrev = reader.number(offset_size)?;
            (reader.byte()?, abbrev)
        } else {
            let unit_type = reader.byte()?;
            let size = reader.byte()?;
            let abbrev = reader.number(offset_size)?;
            match unit_type {
                1 | 3 => {}
                2 | 6 => { reader.take(8 + offset_size)?; }
                4 | 5 => { reader.take(8)?; }
                _ => return Err("unsupported DWARF unit type".into()),
            }
            (size, abbrev)
        };
        if !matches!(address_size, 1 | 2 | 4 | 8) { return Err("invalid DWARF address size".into()); }
        let mut unit = Unit { offset, offset_size, address_size: address_size.into(), version, string_base: None, address_base: None };
        let table = match tables.entry(abbrev_at) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => entry.insert(abbreviations(
                &mut Reader::at(sections.abbrev, abbrev_at, sections.little)?, &mut abbrev_budget)?),
        };
        let mut parents = Vec::new();
        let mut root_seen = false;
        let mut attributes = Vec::new();
        while !reader.empty() {
            let die_at = data_start + reader.at as u64;
            let code = reader.unsigned()?;
            if code == 0 {
                if parents.pop().is_none() { return Err("unexpected DWARF child-list terminator".into()); }
                continue;
            }
            if entries.dies.len() == MAX_DIES || parents.len() == MAX_DEPTH { return Err("DWARF DIE budget exceeded".into()); }
            let abbrev = table.get(&code).ok_or("missing DWARF abbreviation")?;
            let parent = parents.last().copied();
            if parent.is_none() && std::mem::replace(&mut root_seen, true) { return Err("multiple roots in DWARF unit".into()); }
            attributes.clear();
            attribute_budget = attribute_budget.checked_sub(abbrev.attrs.len()).ok_or("DWARF attribute budget exceeded")?;
            for attr in &abbrev.attrs {
                let value = form(&mut reader, sections, &unit, attr)?;
                if parent.is_none() {
                    if attr.name == 0x72 { unit.string_base = value.number(); }
                    if attr.name == 0x73 { unit.address_base = value.number(); }
                }
                attributes.push((attr.name, value));
            }
            let mut die = Die { tag: abbrev.tag, parent, ..Default::default() };
            for &(name, value) in &attributes {
                let value = sections.resolve(&unit, value)?;
                if let Value::Text(text) = value {
                    string_budget = string_budget.checked_sub(text.len()).ok_or("DWARF string budget exceeded")?;
                }
                match name {
                    0x02 if die.tag == 0x05 => {
                        if let Value::Bytes(bytes) = value { die.register = direct_register(bytes, sections.little)?; }
                    }
                    0x03 => if let Value::Text(name) = value { die.name = Some(name); },
                    0x0b => die.size = value.number(),
                    0x0c | 0x0d | 0x6b => die.bit_field = true,
                    0x11 => die.low_pc = value.number(),
                    0x3e => die.encoding = value.number(),
                    0x31 | 0x47 => die.origin = value.reference(),
                    0x36 => die.calling = value.number(),
                    0x38 => die.member = member(value, sections.little)?,
                    0x3c => die.declaration = value.number() == Some(1),
                    0x49 => die.ty = value.reference(),
                    _ => {}
                }
            }
            if die.tag == 0x0f && die.size.is_none() { die.size = Some(address_size.into()); }
            let id = entries.dies.len();
            if abbrev.children { parents.push(id); }
            entries.at.insert(die_at, id);
            entries.dies.push(die);
        }
        if !root_seen || !parents.is_empty() { return Err("truncated DWARF DIE tree".into()); }
    }
    if entries.dies.iter().flat_map(|die| die.ty.into_iter().chain(die.origin)).any(|offset| !entries.at.contains_key(&offset)) {
        return Err("DWARF reference does not name a DIE".into());
    }
    Ok(entries)
}

pub(super) fn import(bytes: &[u8], overlay: &mut Overlay, explicit_base: Option<u64>) -> Result<()> {
    let object = object::File::parse(bytes).map_err(|e| e.to_string())?;
    if object.format() != object::BinaryFormat::Elf || !object.is_64() {
        return Err("DWARF import requires ELF64".into());
    }
    let pie = object.kind() == object::ObjectKind::Dynamic;
    if explicit_base.is_some() && !pie { return Err("--base requires a position-independent ELF".into()); }
    let base = explicit_base.unwrap_or_else(|| if pie && object.architecture() == object::Architecture::X86_64 {
        ir_image::elf::DEFAULT_PIE_BASE
    } else { 0 });
    if !base.is_multiple_of(4096) || object.architecture() == object::Architecture::X86_64 && !arch_common::registers::x86::canonical(base) {
        return Err("DWARF load base is not a canonical page address".into());
    }
    overlay.check_base(Some(base))?;
    let mut budget = MAX_DEBUG_BYTES;
    let mut section = |name| {
        let Some(section) = object.section_by_name(name) else { return Ok::<_, String>(&[][..]); };
        if section.relocations().next().is_some() { return Err(format!("unapplied relocations in {name}")); }
        let data = section.data().map_err(|e| format!("{name}: {e}"))?;
        budget = budget.checked_sub(data.len()).ok_or("DWARF section bytes exceed 64 MiB")?;
        Ok(data)
    };
    let sections = Sections { info: section(".debug_info")?, abbrev: section(".debug_abbrev")?, strings: section(".debug_str")?,
        line_strings: section(".debug_line_str")?, string_offsets: section(".debug_str_offsets")?,
        addresses: section(".debug_addr")?, little: object.is_little_endian() };
    if sections.info.is_empty() || sections.abbrev.is_empty() { return Err("ELF lacks uncompressed DWARF info or abbreviations".into()); }
    let entries = parse(&sections)?;
    let mut functions = BTreeMap::new();
    let mut structs = BTreeMap::new();
    let mut children = BTreeMap::new();
    let mut imported_bytes = MAX_DEBUG_BYTES / 4;
    let mut copied = |name: &str| {
        imported_bytes = imported_bytes.checked_sub(name.len()).ok_or("DWARF names exceed overlay size limit")?;
        Ok::<_, String>(name.to_owned())
    };
    let qualified = |die: &Die<'_>, name: &str| {
        let mut path = vec![name];
        let mut parent = die.parent;
        while let Some(scope) = parent.map(|id| &entries.dies[id]) {
            if matches!(scope.tag, 0x02 | 0x13 | 0x17 | 0x1e | 0x2e | 0x39)
                && let Some(part) = entries.name(scope)
            { path.push(part); }
            parent = scope.parent;
        }
        path.reverse();
        path.join("::")
    };
    let struct_pointer = |param: &Die<'_>| {
        let mut ty = entries.type_of(param)?;
        let mut pointer = false;
        for _ in 0..MAX_DEPTH {
            match ty.tag {
                0x0f if !pointer => pointer = true,
                0x13 if pointer => return Some(qualified(ty, entries.name(ty)?)),
                0x16 | 0x26 | 0x35 | 0x37 | 0x47 => {}
                _ => return None,
            }
            ty = entries.get(ty.ty?)?;
        }
        None
    };
    for (id, die) in entries.dies.iter().enumerate() {
        if let Some(parent) = die.parent.filter(|_| matches!(die.tag, 0x05 | 0x0d)) {
            children.entry(parent).or_insert_with(Vec::new).push(id);
        }
    }
    for (id, die) in entries.dies.iter().enumerate().filter(|(_, die)| matches!(die.tag, 0x2e | 0x13) && !die.declaration) {
        let Some(name) = entries.name(die) else { continue; };
        let members = children.get(&id).into_iter().flatten().map(|&id| &entries.dies[id]);
        if die.tag == 0x2e {
            let Some(pc) = die.low_pc else { continue; };
            let pc = pc.checked_add(base).ok_or("DWARF low PC relocation overflow")?;
            let mut note = FunctionNote { name: Some(copied(name)?), provenance: OverlayProvenance::DebugInfo, ..Default::default() };
            // A scalar-only SysV prototype with no hidden aggregate return may be
            // assigned positionally. Everything else needs a direct DWARF register.
            const SYSV_INTEGER: [&str; 6] = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"];
            let params = members.filter(|c| c.tag == 0x05);
            let arch = object.architecture();
            let integer_only = arch == object::Architecture::X86_64 && matches!(die.calling, None | Some(1))
                && (die.ty.is_none() && die.origin.is_none() || entries.integer_scalar(die))
                && params.clone().enumerate().all(|(i, param)| entries.integer_scalar(param)
                    && param.register.is_none_or(|reg| register_name(arch, reg) == SYSV_INTEGER.get(i).copied()));
            for (i, child) in params.enumerate() {
                let register = child.register.and_then(|reg| register_name(arch, reg))
                    .or_else(|| if integer_only { SYSV_INTEGER.get(i).copied() } else { None });
                let Some(register) = register else { continue; };
                if let Some(name) = entries.name(child) { note.param_names.insert(register.into(), copied(name)?); }
                if let Some(hint) = struct_pointer(child) { note.param_types.insert(register.into(), copied(&hint)?); }
            }
            functions.entry(pc_key(Pc(0, pc)).to_string()).or_insert(note);
        } else if let Some(size) = die.size.filter(|&n| n != 0) {
            let mut fields = Vec::new();
            for child in members.filter(|c| c.tag == 0x0d && !c.bit_field) {
                let Some((name, offset)) = entries.name(child).zip(child.member) else { continue; };
                let (ty_size, hint) = child.ty.and_then(|at| entries.get(at)).map_or((None, None), |ty| entries.member_type(ty));
                let Some(width) = child.size.or(ty_size).and_then(|size| size.checked_mul(8))
                    .and_then(|width| u16::try_from(width).ok()).filter(|&width| width != 0) else { continue; };
                fields.push(StructField { offset, width, name: copied(name)?, type_hint: hint.map(&mut copied).transpose()?, comment: None });
            }
            fields.sort_by(|a, b| (a.offset, &a.name).cmp(&(b.offset, &b.name)));
            let name = copied(&qualified(die, name))?;
            let def = StructDef { size: Some(size), fields, provenance: OverlayProvenance::DebugInfo };
            let prior = structs.get(&name).or_else(|| overlay.structs.get(&name));
            if prior.is_some_and(|prior| prior.size != def.size || prior.fields.len() != def.fields.len()
                || prior.fields.iter().zip(&def.fields).any(|(a, b)| {
                    (a.offset, a.width, &a.name, &a.type_hint) != (b.offset, b.width, &b.name, &b.type_hint)
                }))
            {
                return Err(format!("conflicting DWARF layouts for {name:?}"));
            }
            if prior.is_none() { structs.insert(name, def); }
        }
    }
    for (entry, imported) in functions {
        use std::collections::btree_map::Entry;
        match overlay.functions.entry(entry) {
            Entry::Vacant(slot) => { slot.insert(imported); }
            Entry::Occupied(mut slot) => {
                let note = slot.get_mut();
                if note.name.is_none() { note.name = imported.name; }
                for (register, name) in imported.param_names { note.param_names.entry(register).or_insert(name); }
                for (register, hint) in imported.param_types { note.param_types.entry(register).or_insert(hint); }
            }
        }
    }
    overlay.structs.extend(structs);
    overlay.image_base = Some(base);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn patch(bytes: &mut [u8], at: usize, n: u64, width: usize) {
        bytes[at..at + width].copy_from_slice(&n.to_le_bytes()[..width]);
    }

    fn elf(sections: &[(&str, &[u8])]) -> Vec<u8> {
        let count = sections.len() + 2;
        let mut bytes = vec![0; 64 + count * 64];
        bytes[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        patch(&mut bytes, 16, 2, 2);
        patch(&mut bytes, 18, 62, 2);
        patch(&mut bytes, 20, 1, 4);
        patch(&mut bytes, 40, 64, 8);
        patch(&mut bytes, 52, 64, 2);
        patch(&mut bytes, 58, 64, 2);
        patch(&mut bytes, 60, count as u64, 2);
        patch(&mut bytes, 62, 1, 2);
        let mut names = b"\0.shstrtab\0".to_vec();
        let mut append = |index: usize, name: usize, kind: u64, data: &[u8]| {
            let header = 64 + index * 64;
            let offset = bytes.len() as u64;
            patch(&mut bytes, header, name as u64, 4);
            patch(&mut bytes, header + 4, kind, 4);
            patch(&mut bytes, header + 24, offset, 8);
            patch(&mut bytes, header + 32, data.len() as u64, 8);
            patch(&mut bytes, header + 48, 1, 8);
            bytes.extend_from_slice(data);
        };
        for (i, &(name, data)) in sections.iter().enumerate() {
            append(i + 2, names.len(), 1, data);
            names.extend_from_slice(name.as_bytes());
            names.push(0);
        }
        append(1, 1, 3, &names);
        bytes
    }

    const ABBREV: &[u8] = &[
        1, 0x11, 1, 0, 0,
        2, 0x2e, 1, 3, 0x0e, 0x11, 1, 0, 0,
        3, 5, 0, 3, 0x0e, 0x02, 0x18, 0, 0,
        4, 0x13, 1, 3, 0x0e, 0x0b, 0x0b, 0, 0,
        5, 0x0d, 0, 3, 0x0e, 0x38, 0x0b, 0x49, 0x13, 0, 0,
        6, 0x24, 0, 3, 0x0e, 0x0b, 0x0b, 0, 0,
        7, 5, 0, 3, 0x0e, 0x49, 0x13, 0x02, 0x18, 0, 0,
        8, 0x0f, 0, 0x49, 0x13, 0, 0,
        9, 0x24, 0, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0,
        0,
    ];
    const STRINGS: &[u8] = b"sample\0arg\0Example\0word\0uint32_t\0";

    fn unit(version: u16) -> Vec<u8> {
        let mut info = vec![0; 4];
        info.extend_from_slice(&version.to_le_bytes());
        if version == 5 { info.extend_from_slice(&[1, 8, 0, 0, 0, 0]); }
        else { info.extend_from_slice(&[0, 0, 0, 0, 8]); }
        info.extend_from_slice(&[1, 2, 0, 0, 0, 0]);
        info.extend_from_slice(&0x401020u64.to_le_bytes());
        info.extend_from_slice(&[3, 7, 0, 0, 0, 1, 0x55, 0, 4, 11, 0, 0, 0, 8, 5, 19, 0, 0, 0, 4]);
        let base_type = info.len() + 5;
        info.extend_from_slice(&(base_type as u32).to_le_bytes());
        info.extend_from_slice(&[0, 6, 24, 0, 0, 0, 4, 0]);
        let len = info.len() - 4;
        patch(&mut info, 0, len as u64, 4);
        info
    }

    #[test]
    fn imports_dwarf_v2_through_v5_from_synthetic_elf64() {
        for version in 2..=5 {
            let bytes = elf(&[(".debug_info", &unit(version)), (".debug_abbrev", ABBREV), (".debug_str", STRINGS)]);
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            import(&bytes, &mut overlay, None).expect("DWARF import");
            overlay.canonicalize().expect("validate imported data");
            let function = overlay.function(Pc(0, 0x401020)).expect("low PC function");
            assert_eq!(function.name.as_deref(), Some("sample"));
            assert_eq!(function.param_names["rdi"], "arg");
            let def = &overlay.structs["Example"];
            assert_eq!(def.provenance, OverlayProvenance::DebugInfo);
            assert_eq!((def.size, def.fields[0].offset, def.fields[0].width), (Some(8), 4, 32));
            assert_eq!(def.fields[0].type_hint.as_deref(), Some("uint32_t"));
        }
    }

    #[test]
    fn mixed_parameters_use_location_and_preserve_manual_register_hints() {
        let image = |float: bool, pointer_location: &[u8]| {
            let mut info = vec![0, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0];
            info.extend_from_slice(&0x401020u64.to_le_bytes());
            let fp_ref = if float {
                info.extend_from_slice(&[7, 7, 0, 0, 0]);
                let at = info.len();
                info.extend_from_slice(&[0, 0, 0, 0, 2, 0x90, 17]); // DW_OP_regx xmm0
                Some(at)
            } else { None };
            info.extend_from_slice(&[7, 19, 0, 0, 0]);
            let ptr_ref = info.len();
            info.extend_from_slice(&[0, 0, 0, 0]);
            info.push(pointer_location.len() as u8);
            info.extend_from_slice(pointer_location);
            info.push(0);
            let pointer = info.len();
            info.push(8);
            let struct_ref = info.len();
            info.extend_from_slice(&[0, 0, 0, 0]);
            let structure = info.len();
            info.extend_from_slice(&[4, 11, 0, 0, 0, 8, 0]);
            let fp = info.len();
            info.extend_from_slice(&[9, 8, 4, 0]); // DW_ATE_float
            let len = info.len() - 4;
            patch(&mut info, 0, len as u64, 4);
            if let Some(at) = fp_ref { patch(&mut info, at, fp as u64, 4); }
            patch(&mut info, ptr_ref, pointer as u64, 4);
            patch(&mut info, struct_ref, structure as u64, 4);
            elf(&[(".debug_info", &info), (".debug_abbrev", ABBREV), (".debug_str", STRINGS)])
        };
        let entry = Pc(0, 0x401020);
        for (fp, location, binds_pointer) in [(true, &[0x55][..], true), (true, &[][..], false), (false, &[][..], true)] {
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            import(&image(fp, location), &mut overlay, None).expect("DWARF import");
            let note = overlay.function(entry).expect("function");
            assert_eq!(note.param_names.get("xmm0").map(String::as_str), fp.then_some("arg"));
            assert_eq!(note.param_types.get("rdi").map(String::as_str), binds_pointer.then_some("Example"));
            assert!(!note.param_types.contains_key("rsi"));
        }
        let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
        overlay.functions.insert(pc_key(entry).to_string(), FunctionNote {
            name: Some("reviewed_function".into()), comment: Some("analysis note".into()),
            param_names: BTreeMap::from([("rdi".into(), "custom_arg".into())]),
            param_types: BTreeMap::from([("rdi".into(), "Manual".into())]),
            ..Default::default()
        });
        import(&image(true, &[0x55]), &mut overlay, None).expect("merge debug info");
        let note = overlay.function(entry).expect("function");
        assert_eq!(note.name.as_deref(), Some("reviewed_function"));
        assert_eq!(note.comment.as_deref(), Some("analysis note"));
        assert_eq!(note.provenance, OverlayProvenance::Analyst);
        assert_eq!(note.param_names["rdi"], "custom_arg");
        assert_eq!(note.param_types["rdi"], "Manual");
        assert_eq!(note.param_names["xmm0"], "arg");
    }

    #[test]
    fn malformed_dwarf_does_not_publish_partial_data() {
        let info = unit(5);
        for (info, abbrev, strings) in [(&info[..info.len() - 1], ABBREV, STRINGS),
            (&info, &ABBREV[..ABBREV.len() - 1], STRINGS), (&info, ABBREV, &STRINGS[..8])]
        {
            let bytes = elf(&[(".debug_info", info), (".debug_abbrev", abbrev), (".debug_str", strings)]);
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            let previous = overlay.clone();
            assert!(import(&bytes, &mut overlay, None).is_err());
            assert_eq!(overlay, previous);
        }
    }

    #[test]
    fn placement_and_conflicting_layouts_fail_closed() {
        let info = unit(5);
        let mut image = elf(&[(".debug_info", &info), (".debug_abbrev", ABBREV), (".debug_str", STRINGS)]);
        patch(&mut image, 16, 3, 2);
        let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
        import(&image, &mut overlay, Some(0x1000)).expect("placed ELF");
        assert!(overlay.function(Pc(0, 0x402020)).is_some());
        assert!(import(&image, &mut overlay, Some(0x2000)).is_err());
        overlay.structs.get_mut("Example").expect("imported struct").fields[0].comment = Some("reviewed".into());
        import(&image, &mut overlay, Some(0x1000)).expect("same geometry");
        assert_eq!(overlay.structs["Example"].fields[0].comment.as_deref(), Some("reviewed"));
        overlay.structs.get_mut("Example").expect("imported struct").size = Some(16);
        let previous = overlay.clone();
        assert!(import(&image, &mut overlay, Some(0x1000)).expect_err("conflicting layouts").contains("conflicting"));
        assert_eq!(overlay, previous);
    }
}
