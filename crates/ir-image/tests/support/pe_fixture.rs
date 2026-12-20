//! Small synthetic PE32+ images shared by loader and CLI tests. Image addresses
//! are RVAs unless stated otherwise; table and section locations are stable in `fixture`.

use std::ops::Range;

pub const IMAGE_BASE: u64 = 0x1_4000_0000;
pub const ENTRY_RVA: u32 = 0x1000;
pub const ENTRY_END_RVA: u32 = 0x1018;
pub const THUNK_RVA: u32 = 0x1040;
pub const PRIMARY_RVA: u32 = 0x1060;
pub const FRAGMENT_RVA: u32 = 0x1080;
pub const CFG_SLOT_RVA: u32 = 0x2000;
pub const NAMED_IAT_RVA: u32 = 0x2100;
pub const ORDINAL_IAT_RVA: u32 = 0x2110;
pub const DELAY_IAT_RVA: u32 = 0x2180;
pub const RELOCATED_POINTER_RVA: u32 = 0x3000;
pub const PDATA_RVA: u32 = 0x4000;
pub const RELOC_RVA: u32 = 0x5000;

const NT: usize = 0x80;
const COFF: usize = NT + 4;
const OPT: usize = COFF + 20;
const OPTIONAL_SIZE: usize = 0xf0;
const SECTION_TABLE: usize = OPT + OPTIONAL_SIZE;
const FILE_ALIGNMENT: usize = 0x200;
const SECTION_ALIGNMENT: u32 = 0x1000;
const RDATA_RVA: u32 = 0x2000;
const LOAD_CONFIG_RVA: u32 = 0x2200;
const LOAD_CONFIG_SIZE: u32 = 148; // Through GuardFlags.
const METADATA_RVA: u32 = 0x2300;
const DELAY_THUNK_RVA: u32 = 0x10a0;

pub const CODE: u32 = 0x6000_0020;
pub const READ_ONLY: u32 = 0x4000_0040;
pub const READ_WRITE: u32 = 0xc000_0040;

#[derive(Clone, Copy)]
pub enum ImportSymbol<'a> {
    Name(&'a str),
    Ordinal(u16),
}

pub struct ImportModule<'a> {
    pub name: &'a str,
    pub symbols: &'a [ImportSymbol<'a>],
}

pub struct DelayImportModule<'a> {
    pub module: ImportModule<'a>,
    pub handle: u32,
    pub thunk: u32,
}

pub enum ExportTarget<'a> {
    Code(u32),
    Forwarder(&'a str),
}

pub struct Export<'a> {
    pub ordinal: u32,
    pub name: Option<&'a str>,
    pub target: ExportTarget<'a>,
}

pub enum Unwind<'a> {
    Info(&'a [u8]),
    Chain(u32),
}

pub struct RuntimeFunction<'a> {
    pub code: Range<u32>,
    pub unwind: Unwind<'a>,
}

struct Section<'a> {
    name: &'a str,
    rva: u32,
    virtual_size: u32,
    flags: u32,
    bytes: Vec<u8>,
}

/// Place user sections on page boundaries; `.rdata`, `.pdata` and `.reloc`
/// pages are reserved for generated tables. Import lists are grouped by DLL,
/// with IAT slots (including a terminator per module) in declaration order.
pub struct PeBuilder<'a> {
    pub base: u64,
    pub entry: u32,
    pub module_name: &'a str,
    pub imports: Vec<ImportModule<'a>>,
    pub delay_imports: Vec<DelayImportModule<'a>>,
    pub exports: Vec<Export<'a>>,
    pub runtime_functions: Vec<RuntimeFunction<'a>>,
    pub dir64: Vec<u32>,
    pub cfg_dispatch_slot: Option<u32>,
    is_dll: bool,
    sections: Vec<Section<'a>>,
}

impl<'a> PeBuilder<'a> {
    pub fn new(is_dll: bool) -> Self {
        Self {
            base: IMAGE_BASE,
            entry: 0,
            module_name: "fixture-image.dll",
            imports: Vec::new(),
            delay_imports: Vec::new(),
            exports: Vec::new(),
            runtime_functions: Vec::new(),
            dir64: Vec::new(),
            cfg_dispatch_slot: None,
            is_dll,
            sections: Vec::new(),
        }
    }

    pub fn section(&mut self, name: &'a str, rva: u32, virtual_size: u32, flags: u32, bytes: Vec<u8>) {
        assert!(name.len() <= 8 && rva.is_multiple_of(SECTION_ALIGNMENT));
        assert!(bytes.len() <= virtual_size as usize);
        self.sections.push(Section { name, rva, virtual_size, flags, bytes });
    }

    pub fn build(mut self) -> Vec<u8> {
        let mut rdata = Metadata::new();
        let mut directories = [(0, 0); 16];
        if !self.imports.is_empty() {
            let size = 20 * (self.imports.len() as u32 + 1);
            let descriptors = rdata.reserve(size, 4);
            let mut slot = NAMED_IAT_RVA;
            for (i, module) in self.imports.iter().enumerate() {
                let (name, lookup, end) = rdata.import(module, slot, DELAY_IAT_RVA, None);
                for (field, value) in [(0, lookup), (12, name), (16, slot)] {
                    rdata.u32(descriptors + i as u32 * 20 + field, value);
                }
                slot = end;
            }
            directories[1] = (descriptors, size);
            directories[12] = (NAMED_IAT_RVA, slot - NAMED_IAT_RVA);
        }
        if !self.delay_imports.is_empty() {
            let size = 32 * (self.delay_imports.len() as u32 + 1);
            let descriptors = rdata.reserve(size, 4);
            let mut slot = DELAY_IAT_RVA;
            for (i, delay) in self.delay_imports.iter().enumerate() {
                let thunk = self.base + u64::from(delay.thunk);
                let (name, lookup, end) = rdata.import(&delay.module, slot, LOAD_CONFIG_RVA, Some(thunk));
                // The initial delay IAT targets are image VAs, but the normal IAT
                // and all names in the lookup tables are RVAs or ordinal tokens.
                self.dir64.extend((slot..end - 8).step_by(8));
                for (field, value) in [(0, 1), (4, name), (8, delay.handle), (12, slot), (16, lookup)] {
                    rdata.u32(descriptors + i as u32 * 32 + field, value);
                }
                slot = end;
            }
            directories[13] = (descriptors, size);
        }
        if !self.exports.is_empty() {
            directories[0] = rdata.exports(self.module_name, &self.exports);
        }
        if let Some(slot) = self.cfg_dispatch_slot {
            rdata.u32(LOAD_CONFIG_RVA, LOAD_CONFIG_SIZE);
            let dispatch_pointer = LOAD_CONFIG_RVA + 120;
            rdata.u64(dispatch_pointer, self.base + u64::from(slot));
            self.dir64.push(dispatch_pointer);
            directories[10] = (LOAD_CONFIG_RVA, LOAD_CONFIG_SIZE);
        }
        if !self.runtime_functions.is_empty() {
            self.runtime_functions.sort_by_key(|function| function.code.start);
            let records: Vec<_> = self.runtime_functions.iter().map(|function| {
                let size = match function.unwind { Unwind::Info(info) => info.len() as u32, Unwind::Chain(_) => 16 };
                [function.code.start, function.code.end, rdata.reserve(size, 4)]
            }).collect();
            for (function, record) in self.runtime_functions.iter().zip(&records) {
                let unwind = record[2];
                match function.unwind {
                    Unwind::Info(info) => rdata.put(unwind, info),
                    Unwind::Chain(start) => {
                        let parent = records.iter().find(|row| row[0] == start).expect("chain parent");
                        rdata.put(unwind, &[1 | (4 << 3), 0, 0, 0]);
                        for (i, &field) in parent.iter().enumerate() {
                            rdata.u32(unwind + 4 + i as u32 * 4, field);
                        }
                    }
                }
            }
            let pdata: Vec<_> = records.into_iter().flatten().flat_map(u32::to_le_bytes).collect();
            directories[3] = (PDATA_RVA, pdata.len() as u32);
            self.section(".pdata", PDATA_RVA, SECTION_ALIGNMENT, READ_ONLY, pdata);
        }
        if !self.dir64.is_empty() {
            self.dir64.sort_unstable();
            let mut reloc = Vec::new();
            for page in self.dir64.chunk_by(|a, b| a / SECTION_ALIGNMENT == b / SECTION_ALIGNMENT) {
                let page_rva = page[0] & !(SECTION_ALIGNMENT - 1);
                let size = 8 + page.len().next_multiple_of(2) * 2;
                reloc.extend(page_rva.to_le_bytes());
                reloc.extend((size as u32).to_le_bytes());
                for &rva in page {
                    reloc.extend((0xa000 | (rva - page_rva) as u16).to_le_bytes());
                }
                if !page.len().is_multiple_of(2) {
                    reloc.extend([0, 0]); // IMAGE_REL_BASED_ABSOLUTE padding.
                }
            }
            directories[5] = (RELOC_RVA, reloc.len() as u32);
            self.section(".reloc", RELOC_RVA, SECTION_ALIGNMENT, READ_ONLY, reloc);
        }
        self.section(".rdata", RDATA_RVA, SECTION_ALIGNMENT, READ_ONLY, rdata.bytes);
        self.write_image(&directories)
    }

    fn write_image(mut self, directories: &[(u32, u32); 16]) -> Vec<u8> {
        self.sections.sort_by_key(|section| section.rva);
        assert!(self.sections.windows(2).all(|s| s[0].rva + s[0].virtual_size <= s[1].rva));
        let header_size = (SECTION_TABLE + self.sections.len() * 40).next_multiple_of(FILE_ALIGNMENT);
        let size_of_image = self.sections.last().map_or(SECTION_ALIGNMENT, |s| {
            (s.rva + s.virtual_size).next_multiple_of(SECTION_ALIGNMENT)
        });
        let mut bytes = vec![0; header_size];
        bytes[..2].copy_from_slice(b"MZ");
        put_u32(&mut bytes, 0x3c, NT as u32);
        bytes[NT..COFF].copy_from_slice(b"PE\0\0");
        put_u16(&mut bytes, COFF, 0x8664);
        put_u16(&mut bytes, COFF + 2, self.sections.len() as u16);
        put_u16(&mut bytes, COFF + 16, OPTIONAL_SIZE as u16);
        put_u16(&mut bytes, COFF + 18, if self.is_dll { 0x2022 } else { 0x0022 });
        put_u16(&mut bytes, OPT, 0x020b);
        put_u32(&mut bytes, OPT + 16, self.entry);
        put_u64(&mut bytes, OPT + 24, self.base);
        put_u32(&mut bytes, OPT + 32, SECTION_ALIGNMENT);
        put_u32(&mut bytes, OPT + 36, FILE_ALIGNMENT as u32);
        put_u16(&mut bytes, OPT + 40, 6);
        put_u16(&mut bytes, OPT + 48, 6);
        put_u32(&mut bytes, OPT + 56, size_of_image);
        put_u32(&mut bytes, OPT + 60, header_size as u32);
        put_u16(&mut bytes, OPT + 68, 3); // Console subsystem.
        put_u16(&mut bytes, OPT + 70, if self.dir64.is_empty() { 0x100 } else { 0x140 });
        for (offset, size) in [(72, 0x10_0000), (80, 0x1000), (88, 0x10_0000), (96, 0x1000)] {
            put_u64(&mut bytes, OPT + offset, size);
        }
        put_u32(&mut bytes, OPT + 108, directories.len() as u32);
        for (i, &(rva, size)) in directories.iter().enumerate() {
            put_u32(&mut bytes, OPT + 112 + i * 8, rva);
            put_u32(&mut bytes, OPT + 116 + i * 8, size);
        }
        let mut code_size = 0;
        let mut initialized_size = 0;
        for (i, section) in self.sections.into_iter().enumerate() {
            let at = SECTION_TABLE + i * 40;
            let raw = section.bytes.len().next_multiple_of(FILE_ALIGNMENT);
            bytes[at..at + section.name.len()].copy_from_slice(section.name.as_bytes());
            put_u32(&mut bytes, at + 8, section.virtual_size);
            put_u32(&mut bytes, at + 12, section.rva);
            put_u32(&mut bytes, at + 16, raw as u32);
            if raw != 0 {
                let end = bytes.len() + raw;
                let start = bytes.len() as u32;
                put_u32(&mut bytes, at + 20, start);
                bytes.extend(section.bytes);
                bytes.resize(end, 0);
            }
            put_u32(&mut bytes, at + 36, section.flags);
            if section.flags & 0x20 != 0 {
                if code_size == 0 { put_u32(&mut bytes, OPT + 20, section.rva); }
                code_size += raw as u32;
            }
            if section.flags & 0x40 != 0 { initialized_size += raw as u32; }
        }
        put_u32(&mut bytes, OPT + 4, code_size);
        put_u32(&mut bytes, OPT + 8, initialized_size);
        bytes
    }
}

struct Metadata {
    bytes: Vec<u8>,
    next: u32,
}

impl Metadata {
    fn new() -> Self {
        Self { bytes: vec![0; (METADATA_RVA - RDATA_RVA) as usize], next: METADATA_RVA }
    }

    fn reserve(&mut self, size: u32, alignment: u32) -> u32 {
        let rva = self.next.next_multiple_of(alignment);
        self.next = rva + size;
        assert!(self.next <= RDATA_RVA + SECTION_ALIGNMENT, "fixture metadata exceeds .rdata");
        self.bytes.resize((self.next - RDATA_RVA) as usize, 0);
        rva
    }

    fn put(&mut self, rva: u32, bytes: &[u8]) {
        let offset = (rva - RDATA_RVA) as usize;
        self.bytes[offset..offset + bytes.len()].copy_from_slice(bytes);
    }

    fn u32(&mut self, rva: u32, value: u32) { self.put(rva, &value.to_le_bytes()); }
    fn u64(&mut self, rva: u32, value: u64) { self.put(rva, &value.to_le_bytes()); }

    fn string(&mut self, string: &str, hint: bool) -> u32 {
        let prefix = if hint { 2 } else { 0 };
        let rva = self.reserve(prefix + string.len() as u32 + 1, if hint { 2 } else { 1 });
        self.put(rva + prefix, string.as_bytes());
        rva
    }

    fn import(&mut self, module: &ImportModule<'_>, iat: u32, limit: u32, delay_target: Option<u64>) -> (u32, u32, u32) {
        assert!(!module.symbols.is_empty());
        let size = 8 * (module.symbols.len() as u32 + 1);
        let end = iat + size;
        assert!(end <= limit, "fixture import slots exhaust their reserved region");
        let name = self.string(module.name, false);
        let lookup = self.reserve(size, 8);
        for (i, symbol) in module.symbols.iter().enumerate() {
            let token = match symbol {
                ImportSymbol::Name(name) => u64::from(self.string(name, true)),
                ImportSymbol::Ordinal(ordinal) => (1 << 63) | u64::from(*ordinal),
            };
            let slot = i as u32 * 8;
            self.u64(lookup + slot, token);
            self.u64(iat + slot, delay_target.unwrap_or(token));
        }
        (name, lookup, end)
    }

    fn exports(&mut self, module: &str, exports: &[Export<'_>]) -> (u32, u32) {
        let directory = self.reserve(40, 4);
        let ordinal_base = exports.iter().map(|export| export.ordinal).min().expect("exports");
        let count = exports.iter().map(|export| export.ordinal).max().expect("exports") - ordinal_base + 1;
        let targets = self.reserve(count * 4, 4);
        let mut named: Vec<_> = exports.iter().filter_map(|export| Some((export.name?, export.ordinal))).collect();
        named.sort_unstable(); // The PE name pointer table is lexically sorted.
        let names = self.reserve(named.len() as u32 * 4, 4);
        let ordinals = self.reserve(named.len() as u32 * 2, 2);
        let module = self.string(module, false);
        for (field, value) in [(12, module), (16, ordinal_base), (20, count), (24, named.len() as u32),
            (28, targets), (32, names), (36, ordinals)] {
            self.u32(directory + field, value);
        }
        for export in exports {
            let target = match export.target {
                ExportTarget::Code(rva) => rva,
                ExportTarget::Forwarder(forwarder) => self.string(forwarder, false),
            };
            self.u32(targets + (export.ordinal - ordinal_base) * 4, target);
        }
        for (i, (name, ordinal)) in named.into_iter().enumerate() {
            let name = self.string(name, false);
            self.u32(names + i as u32 * 4, name);
            self.put(ordinals + i as u32 * 2, &u16::try_from(ordinal - ordinal_base).expect("ordinal index").to_le_bytes());
        }
        (directory, self.next - directory)
    }
}

pub fn fixture(with_delay_imports: bool) -> Vec<u8> {
    let mut image = PeBuilder::new(false);
    image.entry = ENTRY_RVA;
    image.imports = vec![
        ImportModule { name: "Fixture-A.DLL", symbols: &[ImportSymbol::Name("Acquire")] },
        ImportModule { name: "FIXTURE-B.dll", symbols: &[ImportSymbol::Ordinal(17)] },
    ];
    if with_delay_imports {
        image.delay_imports.push(DelayImportModule {
            module: ImportModule { name: "Fixture-Delay.DLL", symbols: &[ImportSymbol::Name("Later")] },
            handle: RELOCATED_POINTER_RVA + 8,
            thunk: DELAY_THUNK_RVA,
        });
    }
    image.exports = vec![
        Export { name: Some("entry_probe"), ordinal: 1, target: ExportTarget::Code(ENTRY_RVA) },
        Export { name: Some("forwarded_probe"), ordinal: 2, target: ExportTarget::Forwarder("other_module.Forwarded") },
        Export { name: None, ordinal: 3, target: ExportTarget::Code(PRIMARY_RVA) },
    ];
    image.runtime_functions = vec![
        RuntimeFunction { code: ENTRY_RVA..ENTRY_END_RVA, unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]) },
        RuntimeFunction { code: PRIMARY_RVA..PRIMARY_RVA + 2, unwind: Unwind::Info(&[1, 0, 0, 0]) },
        RuntimeFunction { code: FRAGMENT_RVA..FRAGMENT_RVA + 5, unwind: Unwind::Chain(PRIMARY_RVA) },
    ];
    image.cfg_dispatch_slot = Some(CFG_SLOT_RVA);
    image.dir64.push(RELOCATED_POINTER_RVA);

    let text_offset = |rva: u32| (rva - ENTRY_RVA) as usize;
    let mut text = vec![0xcc; text_offset(DELAY_THUNK_RVA) + 1];
    text[..24].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, // sub rsp, 40 (shadow space + alignment)
        0xc6, 0x41, 0x08, 0x2a, // mov byte [rcx+8], 42
        0xff, 0x15, 0, 0, 0, 0, // call qword [rip+NamedIAT]
        0xe8, 0, 0, 0, 0, // call thunk
        0x48, 0x83, 0xc4, 0x28, // add rsp, 40
        0xc3, // ret
    ]);
    let thunk = text_offset(THUNK_RVA);
    text[thunk..thunk + 2].copy_from_slice(&[0xff, 0x25]); // jmp qword [rip+OrdinalIAT]
    for (offset, target) in [(10, NAMED_IAT_RVA), (15, THUNK_RVA), (thunk + 2, ORDINAL_IAT_RVA)] {
        let next = ENTRY_RVA + offset as u32 + 4;
        put_u32(&mut text, offset, target.wrapping_sub(next));
    }
    let primary = text_offset(PRIMARY_RVA);
    text[primary..primary + 2].copy_from_slice(&[0xeb, (FRAGMENT_RVA - PRIMARY_RVA - 2) as u8]);
    let fragment = text_offset(FRAGMENT_RVA);
    text[fragment..fragment + 5].copy_from_slice(&[0xc6, 0x41, 0x08, 0x2a, 0xc3]);
    text[text_offset(DELAY_THUNK_RVA)] = 0xc3;
    image.section(".text", ENTRY_RVA, FILE_ALIGNMENT as u32, CODE, text);
    image.section(".data", RELOCATED_POINTER_RVA, 0x800, READ_WRITE, (IMAGE_BASE + u64::from(ENTRY_RVA)).to_le_bytes().to_vec());
    image.build()
}

/// Offset of a file-backed RVA for unit tests that mutate a particular field.
#[allow(dead_code)] // Only the loader unit tests corrupt fields by file offset.
pub fn file_offset(bytes: &[u8], rva: u32) -> usize {
    let sections = u16::from_le_bytes(bytes[COFF + 2..COFF + 4].try_into().expect("COFF section count"));
    let read = |at| u32::from_le_bytes(bytes[at..at + 4].try_into().expect("section field"));
    for n in 0..usize::from(sections) {
        let at = SECTION_TABLE + n * 40;
        let start = read(at + 12);
        let raw_len = read(at + 16);
        if (start..start + raw_len).contains(&rva) {
            return (read(at + 20) + rva - start) as usize;
        }
    }
    panic!("RVA {rva:#x} is not file-backed in this fixture");
}

fn put_u16(bytes: &mut [u8], at: usize, n: u16) { bytes[at..at + 2].copy_from_slice(&n.to_le_bytes()); }
fn put_u32(bytes: &mut [u8], at: usize, n: u32) { bytes[at..at + 4].copy_from_slice(&n.to_le_bytes()); }
fn put_u64(bytes: &mut [u8], at: usize, n: u64) { bytes[at..at + 8].copy_from_slice(&n.to_le_bytes()); }
