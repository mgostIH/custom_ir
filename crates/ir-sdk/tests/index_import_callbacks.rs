//! End-to-end tests for opt-in import callback discovery,
//! provenance preservation, determinism, replay safety, and negative controls.

#[allow(dead_code)] // The loader and link tests use the rest of the shared builder.
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

use std::{
    collections::BTreeSet,
    error::Error,
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

use ir_index::{Index, PublishedSummary};
use pe_fixture::{
    CODE, DelayImportModule, Export, ExportTarget, ImportModule, ImportSymbol, NAMED_IAT_RVA,
    PeBuilder, READ_ONLY, READ_WRITE, RuntimeFunction, Unwind,
};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

const PAGE: u64 = 0x1000;
const EXEC_BASE: u64 = 0x400000;
const DEFAULT_PIE_BASE: u64 = 0x5555_5555_4000;
const CUSTOM_PIE_BASE: u64 = 0x6000_0000_0000;
const TEXT_OFF: u64 = 0x1000;
const RODATA_OFF: u64 = 0x2000;
const RW_OFF: u64 = 0x3000;
const DATA_OFF: u64 = 0x4000;

const DT_NULL: i64 = 0;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTGOT: i64 = 3;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_PLTREL: i64 = 20;
const DT_JMPREL: i64 = 23;
const DT_BIND_NOW: i64 = 24;
const DT_FLAGS: i64 = 30;
const DF_BIND_NOW: u64 = 8;

const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8;
const R_X86_64_IRELATIVE: u32 = 37;

const STB_LOCAL: u8 = 0;
const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STB_GNU_UNIQUE: u8 = 10;
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const SHN_UNDEF: u16 = 0;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("r82a-import-cb-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }

    fn path(&self, name: &str) -> String {
        self.0
            .join(name)
            .to_str()
            .expect("UTF-8 test path")
            .to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[path = "index_support/mod.rs"]
mod support;
use support::Build;
fn read(path: &str) -> Result<Index> {
    Ok(Index::read(fs::read(path)?.as_slice())?)
}

fn row_at(index: &Index, pc: u64) -> Option<&PublishedSummary> {
    index.functions.iter().find(|row| row.entry.1 == pc)
}

fn callback_notes(row: &PublishedSummary) -> Vec<&str> {
    row.diagnostics()
        .iter()
        .map(String::as_str)
        .filter(|line| line.starts_with("import-callback:"))
        .collect()
}

fn has_edge_to(index: &Index, from_pc: u64, to_pc: u64) -> bool {
    row_at(index, from_pc)
        .is_some_and(|row| row.joined().calls.iter().any(|edge| edge.target.1 == to_pc))
}

#[derive(Clone)]
struct CodeBuf {
    base: u64,
    bytes: Vec<u8>,
}

impl CodeBuf {
    fn new(base: u64) -> Self {
        Self {
            base,
            bytes: Vec::new(),
        }
    }

    fn pc(&self) -> u64 {
        self.base + self.bytes.len() as u64
    }

    fn emit(&mut self, data: &[u8]) -> u64 {
        let start = self.pc();
        self.bytes.extend_from_slice(data);
        start
    }

    fn align(&mut self, to: usize, fill: u8) {
        while !self.bytes.len().is_multiple_of(to) {
            self.bytes.push(fill);
        }
    }

    fn disp(&self, len: u64, target: u64) -> [u8; 4] {
        let next = self.pc() + len;
        let delta = i32::try_from(target as i128 - next as i128).expect("rel32 fits");
        delta.to_le_bytes()
    }

    fn lea_rip(&mut self, prefix: [u8; 3], target: u64) -> u64 {
        let d = self.disp(7, target);
        self.emit(&[prefix[0], prefix[1], prefix[2], d[0], d[1], d[2], d[3]])
    }

    fn lea_rcx(&mut self, target: u64) -> u64 {
        self.lea_rip([0x48, 0x8d, 0x0d], target)
    }

    fn lea_rdx(&mut self, target: u64) -> u64 {
        self.lea_rip([0x48, 0x8d, 0x15], target)
    }

    fn lea_rdi(&mut self, target: u64) -> u64 {
        self.lea_rip([0x48, 0x8d, 0x3d], target)
    }

    fn lea_rsi(&mut self, target: u64) -> u64 {
        self.lea_rip([0x48, 0x8d, 0x35], target)
    }

    fn lea_r8(&mut self, target: u64) -> u64 {
        self.lea_rip([0x4c, 0x8d, 0x05], target)
    }

    fn mov_rcx_mem(&mut self, addr: u64) -> u64 {
        self.lea_rip([0x48, 0x8b, 0x0d], addr)
    }

    fn call_rel(&mut self, target: u64) -> u64 {
        let d = self.disp(5, target);
        self.emit(&[0xe8, d[0], d[1], d[2], d[3]])
    }

    fn jmp_rel(&mut self, target: u64) -> u64 {
        let d = self.disp(5, target);
        self.emit(&[0xe9, d[0], d[1], d[2], d[3]])
    }

    fn call_mem(&mut self, slot: u64) -> u64 {
        let d = self.disp(6, slot);
        self.emit(&[0xff, 0x15, d[0], d[1], d[2], d[3]])
    }

    fn plt_stub(&mut self, slot: u64) -> u64 {
        let start = self.emit(&[0xf3, 0x0f, 0x1e, 0xfa]); // endbr64
        let d = self.disp(6, slot);
        self.emit(&[0xff, 0x25, d[0], d[1], d[2], d[3]]);
        start
    }
}

struct ElfSym {
    name: &'static str,
    info: u8,
    shndx: u16,
    value: u64,
}

struct ElfRel {
    offset: u64,
    sym: u32,
    kind: u32,
    addend: i64,
}

struct ElfSpec {
    pie: bool,
    interp: bool,
    relro: bool,
    bind_now: bool,
    dynamic: bool,
    entry_off: u64,
    text: Vec<u8>,
    rodata: Vec<u8>,
    data: Vec<u8>,
    dynsyms: Vec<ElfSym>,
    rela_dyn: Vec<ElfRel>,
    rela_plt: Vec<ElfRel>,
    static_irelative_slots: Vec<u64>,
    text_flags: u32,
    plt_range: Option<(u64, u64)>,
}

impl ElfSpec {
    fn link_base(&self) -> u64 {
        if self.pie { 0 } else { EXEC_BASE }
    }

    fn build(self) -> Vec<u8> {
        self.build_with_extra_dyn(&[])
    }

    fn build_with_extra_dyn(self, extra_dyn: &[(i64, u64)]) -> Vec<u8> {
        let link = self.link_base();
        let file_size = 0x5000usize;
        let mut buf = vec![0u8; file_size];
        let mut sec_headers: Vec<(u32, u32, u64, u64, u64, u64, u64)> = Vec::new();
        let put_u16 =
            |b: &mut [u8], off: usize, v: u16| b[off..off + 2].copy_from_slice(&v.to_le_bytes());
        let put_u32 =
            |b: &mut [u8], off: usize, v: u32| b[off..off + 4].copy_from_slice(&v.to_le_bytes());
        let put_u64 =
            |b: &mut [u8], off: usize, v: u64| b[off..off + 8].copy_from_slice(&v.to_le_bytes());
        let put_i64 =
            |b: &mut [u8], off: usize, v: i64| b[off..off + 8].copy_from_slice(&v.to_le_bytes());

        // Header + phdrs live in page 0; text in page 1; rodata in page 2; RW/dynamic in page 3.
        assert!(self.text.len() <= PAGE as usize);
        assert!(self.rodata.len() <= PAGE as usize);
        buf[TEXT_OFF as usize..TEXT_OFF as usize + self.text.len()].copy_from_slice(&self.text);
        buf[RODATA_OFF as usize..RODATA_OFF as usize + self.rodata.len()]
            .copy_from_slice(&self.rodata);

        // Place optional PT_INTERP string at start of rodata tail (0x2f00).
        let interp_off = RODATA_OFF + 0xf00;
        let interp_bytes = b"/lib64/ld-linux-x86-64.so.2\0";
        if self.interp {
            buf[interp_off as usize..interp_off as usize + interp_bytes.len()]
                .copy_from_slice(interp_bytes);
        }

        // Lay out RW page 3 (RELRO-eligible metadata/GOT) and writable page 4 (.data).
        // 0x3000..0x3080: .got.plt / .got slots (caller picks slots starting at 0x3018)
        // 0x3100..0x3280: .dynamic
        // 0x3280..0x3480: .dynsym
        // 0x3480..0x3680: .dynstr
        // 0x3680..0x3900: .rela.dyn
        // 0x3900..0x3b80: .rela.plt (or static SHT_RELA)
        // 0x4000..0x5000: writable .data (always outside PT_GNU_RELRO)
        assert!(self.data.len() <= PAGE as usize);
        buf[DATA_OFF as usize..DATA_OFF as usize + self.data.len()].copy_from_slice(&self.data);

        let mut symtab_off = 0x3280usize;
        let mut strtab = vec![0u8];
        let mut sym_offsets = Vec::new();
        for sym in &self.dynsyms {
            let name_off = if sym.name.is_empty() {
                0
            } else {
                let off = strtab.len() as u32;
                strtab.extend_from_slice(sym.name.as_bytes());
                strtab.push(0);
                off
            };
            sym_offsets.push(name_off);
        }
        // Null symbol 0 followed by declared symbols.
        symtab_off += 24;
        for (sym, name_off) in self.dynsyms.iter().zip(sym_offsets) {
            put_u32(&mut buf, symtab_off, name_off);
            buf[symtab_off + 4] = sym.info;
            buf[symtab_off + 5] = 0;
            put_u16(&mut buf, symtab_off + 6, sym.shndx);
            put_u64(&mut buf, symtab_off + 8, sym.value);
            put_u64(&mut buf, symtab_off + 16, 0);
            symtab_off += 24;
        }
        assert!(strtab.len() <= 0x200);
        buf[0x3480..0x3480 + strtab.len()].copy_from_slice(&strtab);

        let write_relas = |buf: &mut [u8], mut off: usize, rels: &[ElfRel]| -> usize {
            let start = off;
            for rel in rels {
                put_u64(buf, off, rel.offset);
                put_u64(
                    buf,
                    off + 8,
                    (u64::from(rel.sym) << 32) | u64::from(rel.kind),
                );
                put_i64(buf, off + 16, rel.addend);
                off += 24;
            }
            off - start
        };
        let rela_dyn_sz = write_relas(&mut buf, 0x3680, &self.rela_dyn);
        let rela_plt_sz = if self.dynamic {
            write_relas(&mut buf, 0x3900, &self.rela_plt)
        } else {
            let irels: Vec<ElfRel> = self
                .static_irelative_slots
                .iter()
                .map(|&slot| ElfRel {
                    offset: slot,
                    sym: 0,
                    kind: R_X86_64_IRELATIVE,
                    addend: 0,
                })
                .collect();
            write_relas(&mut buf, 0x3900, &irels)
        };
        assert!(rela_dyn_sz <= 0x280 && rela_plt_sz <= 0x280);

        let mut dyn_entries = Vec::new();
        if self.dynamic {
            dyn_entries.push((DT_STRTAB, link + 0x3480));
            dyn_entries.push((DT_STRSZ, strtab.len() as u64));
            dyn_entries.push((DT_SYMTAB, link + 0x3280));
            dyn_entries.push((DT_SYMENT, 24));
            dyn_entries.push((DT_PLTGOT, link + 0x3000));
            dyn_entries.push((DT_RELAENT, 24));
            if rela_dyn_sz > 0 {
                dyn_entries.push((DT_RELA, link + 0x3680));
                dyn_entries.push((DT_RELASZ, rela_dyn_sz as u64));
            }
            if rela_plt_sz > 0 {
                dyn_entries.push((DT_JMPREL, link + 0x3900));
                dyn_entries.push((DT_PLTRELSZ, rela_plt_sz as u64));
                dyn_entries.push((DT_PLTREL, DT_RELA as u64));
            }
            if self.bind_now {
                dyn_entries.push((DT_BIND_NOW, 0));
                dyn_entries.push((DT_FLAGS, DF_BIND_NOW));
            }
            dyn_entries.extend_from_slice(extra_dyn);
            dyn_entries.push((DT_NULL, 0));
            let mut off = 0x3100usize;
            for (tag, val) in &dyn_entries {
                put_i64(&mut buf, off, *tag);
                put_u64(&mut buf, off + 8, *val);
                off += 16;
            }
        }
        let dyn_sz = (dyn_entries.len() * 16) as u64;

        // Program headers at offset 0x40 (56 bytes each).
        let text_flags = if self.text_flags == 0 {
            5
        } else {
            self.text_flags
        };
        let mut phdrs: Vec<(u32, u32, u64, u64, u64, u64, u64)> = vec![
            // PT_LOAD[0]: R | X (or overridden flags for RWX negative test) covering header + .text
            (1, text_flags, 0, link, 0x2000, 0x2000, PAGE),
            // PT_LOAD[1]: R covering .rodata
            (1, 4, RODATA_OFF, link + RODATA_OFF, PAGE, PAGE, PAGE),
            // PT_LOAD[2]: R | W covering .got/.got.plt/.dynamic/.dynsym/.dynstr/.rela*
            (1, 6, RW_OFF, link + RW_OFF, PAGE, PAGE, PAGE),
            // PT_LOAD[3]: R | W covering mutable .data (outside PT_GNU_RELRO)
            (1, 6, DATA_OFF, link + DATA_OFF, PAGE, PAGE, PAGE),
        ];
        if self.dynamic {
            phdrs.push((2, 6, 0x3100, link + 0x3100, dyn_sz, dyn_sz, 8)); // PT_DYNAMIC
        }
        if self.interp {
            phdrs.push((
                3,
                4,
                interp_off,
                link + interp_off,
                interp_bytes.len() as u64,
                interp_bytes.len() as u64,
                1,
            ));
        }
        if self.relro {
            phdrs.push((0x6474_e552, 4, RW_OFF, link + RW_OFF, PAGE, PAGE, 1)); // PT_GNU_RELRO
        }

        // Section headers (optional; NO .symtab so image is truly stripped!).
        let mut shstrtab = vec![0u8];
        let mut add_sec = |name: &str,
                           sh_type: u32,
                           sh_flags: u64,
                           sh_addr: u64,
                           sh_off: u64,
                           sh_size: u64,
                           sh_entsize: u64| {
            let name_off = shstrtab.len() as u32;
            shstrtab.extend_from_slice(name.as_bytes());
            shstrtab.push(0);
            sec_headers.push((
                name_off, sh_type, sh_flags, sh_addr, sh_off, sh_size, sh_entsize,
            ));
        };
        if let Some((plt_start, plt_end)) = self.plt_range {
            add_sec(
                ".plt",
                1,
                6,
                link + plt_start,
                plt_start,
                plt_end - plt_start,
                0,
            );
        }
        if self.dynamic {
            add_sec(".got.plt", 1, 3, link + RW_OFF, RW_OFF, 0x80, 0);
        }
        if !self.dynamic && !self.static_irelative_slots.is_empty() {
            add_sec(
                ".rela.iplt",
                4,
                2,
                link + 0x3900,
                0x3900,
                rela_plt_sz as u64,
                24,
            );
        }
        drop(add_sec);
        let shstr_off = 0x3c00u64;
        let shstr_idx = (sec_headers.len() + 1) as u16;
        let shstr_name_off = shstrtab.len() as u32;
        shstrtab.extend_from_slice(b".shstrtab\0");
        sec_headers.push((shstr_name_off, 3, 0, 0, shstr_off, shstrtab.len() as u64, 0));
        buf[shstr_off as usize..shstr_off as usize + shstrtab.len()].copy_from_slice(&shstrtab);
        let shoff = 0x3d00usize;
        // Null section header at index 0.
        let mut cur_sh = shoff + 64;
        for (name_off, sh_type, sh_flags, sh_addr, sh_off, sh_size, sh_entsize) in &sec_headers {
            put_u32(&mut buf, cur_sh, *name_off);
            put_u32(&mut buf, cur_sh + 4, *sh_type);
            put_u64(&mut buf, cur_sh + 8, *sh_flags);
            put_u64(&mut buf, cur_sh + 16, *sh_addr);
            put_u64(&mut buf, cur_sh + 24, *sh_off);
            put_u64(&mut buf, cur_sh + 32, *sh_size);
            put_u64(&mut buf, cur_sh + 56, *sh_entsize);
            cur_sh += 64;
        }
        assert!(cur_sh <= file_size);

        // ELF64 header
        buf[..16].copy_from_slice(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
        put_u16(&mut buf, 16, if self.pie { 3 } else { 2 });
        put_u16(&mut buf, 18, 62); // EM_X86_64
        put_u32(&mut buf, 20, 1);
        put_u64(&mut buf, 24, link + self.entry_off);
        put_u64(&mut buf, 32, 64); // e_phoff
        put_u64(&mut buf, 40, shoff as u64); // e_shoff
        put_u16(&mut buf, 52, 64); // e_ehsize
        put_u16(&mut buf, 54, 56); // e_phentsize
        put_u16(&mut buf, 56, phdrs.len() as u16);
        put_u16(&mut buf, 58, 64); // e_shentsize
        put_u16(&mut buf, 60, (sec_headers.len() + 1) as u16);
        put_u16(&mut buf, 62, shstr_idx);

        let mut ph_off = 64usize;
        for (p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align) in phdrs {
            put_u32(&mut buf, ph_off, p_type);
            put_u32(&mut buf, ph_off + 4, p_flags);
            put_u64(&mut buf, ph_off + 8, p_offset);
            put_u64(&mut buf, ph_off + 16, p_vaddr);
            put_u64(&mut buf, ph_off + 24, p_vaddr);
            put_u64(&mut buf, ph_off + 32, p_filesz);
            put_u64(&mut buf, ph_off + 40, p_memsz);
            put_u64(&mut buf, ph_off + 48, p_align);
            ph_off += 56;
        }
        buf
    }
}

#[test]
fn elf_non_pie_discovers_qsort_and_pthread_create_deterministically_with_replay_safety()
-> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    let qsort_slot = base + RW_OFF + 0x18;
    let pthread_slot = base + RW_OFF + 0x20;
    let cmp_pc = base + TEXT_OFF + 0x100;
    let worker_pc = base + TEXT_OFF + 0x120;
    let qsort_plt = base + TEXT_OFF + 0x140;

    let mut code = CodeBuf::new(base + TEXT_OFF);
    let main_pc = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]); // sub rsp, 0x28
    code.lea_rcx(cmp_pc);
    let src_qsort_1 = code.call_rel(qsort_plt);
    code.lea_rcx(cmp_pc);
    let src_qsort_2 = code.call_mem(qsort_slot); // direct GOT call too
    code.lea_rdx(worker_pc);
    let src_pthread = code.call_mem(pthread_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]); // add rsp, 0x28; ret

    while code.pc() < cmp_pc {
        code.bytes.push(0x90);
    }
    assert_eq!(code.pc(), cmp_pc);
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // mov eax, 1; ret

    while code.pc() < worker_pc {
        code.bytes.push(0x90);
    }
    assert_eq!(code.pc(), worker_pc);
    code.emit(&[0x31, 0xc0, 0xc3]); // xor eax, eax; ret

    while code.pc() < qsort_plt {
        code.bytes.push(0x90);
    }
    assert_eq!(code.pc(), qsort_plt);
    let plt_end = code.plt_stub(qsort_slot) + 10;

    let elf = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![
            ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            },
            ElfSym {
                name: "pthread_create",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            },
        ],
        rela_dyn: vec![],
        rela_plt: vec![
            ElfRel {
                offset: qsort_slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            },
            ElfRel {
                offset: pthread_slot,
                sym: 2,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            },
        ],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: Some((qsort_plt - base, plt_end - base)),
    }
    .build();
    let elf_path = scratch.path("nonpie.elf");
    fs::write(&elf_path, elf)?;

    let default_idx = scratch.path("default.index");
    let optin_j1 = scratch.path("optin-j1.index");
    let optin_j4 = scratch.path("optin-j4.index");
    Build::elf(&elf_path, &default_idx).record().jobs(1).run();
    Build::elf(&elf_path, &optin_j1)
        .callbacks()
        .record()
        .jobs(1)
        .run();
    Build::elf(&elf_path, &optin_j4)
        .callbacks()
        .record()
        .jobs(4)
        .run();

    assert_eq!(
        fs::read(&optin_j1)?,
        fs::read(&optin_j4)?,
        "--jobs 1 must equal --jobs 4"
    );

    let default = read(&default_idx)?;
    assert!(
        row_at(&default, cmp_pc).is_none(),
        "default mode must not discover cmp"
    );
    assert!(
        row_at(&default, worker_pc).is_none(),
        "default mode must not discover worker"
    );
    assert!(
        !default
            .header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callbacks:"))
    );

    let optin = read(&optin_j1)?;
    assert!(
        optin
            .header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callbacks:"))
    );
    assert!(
        !optin
            .header
            .contracts
            .iter()
            .any(|c| c.contains("declared-contract"))
    );

    let cmp = row_at(&optin, cmp_pc).expect("cmp discovered");
    assert!(
        cmp.failure().is_none(),
        "cmp analyzed cleanly: {:?}",
        cmp.failure()
    );
    assert!(!cmp.machine().declared, "must not reuse CalleeContract");
    let cmp_notes = callback_notes(cmp);
    assert_eq!(
        cmp_notes.len(),
        2,
        "multiple witnesses must survive dedup: {cmp_notes:?}"
    );
    let expected_1 = format!(
        "import-callback: caller={main_pc:#x} source={src_qsort_1:#x} import=qsort slot={qsort_slot:#x} role=qsort.comparator arg=3 raw={cmp_pc:#x} target={cmp_pc:#x}"
    );
    let expected_2 = format!(
        "import-callback: caller={main_pc:#x} source={src_qsort_2:#x} import=qsort slot={qsort_slot:#x} role=qsort.comparator arg=3 raw={cmp_pc:#x} target={cmp_pc:#x}"
    );
    assert!(cmp_notes.contains(&expected_1.as_str()), "{cmp_notes:?}");
    assert!(cmp_notes.contains(&expected_2.as_str()), "{cmp_notes:?}");

    let worker = row_at(&optin, worker_pc).expect("worker discovered");
    assert!(
        worker.failure().is_none(),
        "worker analyzed cleanly: {:?}",
        worker.failure()
    );
    assert!(!worker.machine().declared);
    let worker_notes = callback_notes(worker);
    assert_eq!(worker_notes.len(), 1, "{worker_notes:?}");
    let expected_w = format!(
        "import-callback: caller={main_pc:#x} source={src_pthread:#x} import=pthread_create slot={pthread_slot:#x} role=pthread_create.start_routine arg=2 raw={worker_pc:#x} target={worker_pc:#x}"
    );
    assert!(
        worker_notes.contains(&expected_w.as_str()),
        "{worker_notes:?}"
    );

    // Zero fake call edges from registrar/PLT to callbacks.
    assert!(!has_edge_to(&optin, main_pc, cmp_pc));
    assert!(!has_edge_to(&optin, main_pc, worker_pc));
    assert!(!has_edge_to(&optin, qsort_plt, cmp_pc));

    // Replay safety: default -> optin (miss), optin -> default (miss), optin -> optin (hit),
    // and changed --max-functions limit (miss).
    let optin_from_default = scratch.path("optin-from-default.index");
    let optin_from_default_prof = scratch.path("optin-from-default.json");
    let default_from_optin = scratch.path("default-from-optin.index");
    let default_from_optin_prof = scratch.path("default-from-optin.json");
    let optin_from_optin = scratch.path("optin-from-optin.index");
    let optin_profile = scratch.path("optin-profile.json");
    let optin_capped = scratch.path("optin-capped.index");
    let optin_capped_prof = scratch.path("optin-capped.json");
    Build::elf(&elf_path, &optin_from_default)
        .callbacks()
        .record()
        .replay(&default_idx)
        .profile(&optin_from_default_prof)
        .run();
    Build::elf(&elf_path, &default_from_optin)
        .record()
        .replay(&optin_j1)
        .profile(&default_from_optin_prof)
        .run();
    Build::elf(&elf_path, &optin_from_optin)
        .callbacks()
        .record()
        .replay(&optin_j1)
        .profile(&optin_profile)
        .run();
    Build::elf(&elf_path, &optin_capped)
        .callbacks()
        .record()
        .cap(16)
        .replay(&optin_j1)
        .profile(&optin_capped_prof)
        .run();
    assert_eq!(
        fs::read(&optin_from_default)?,
        fs::read(&optin_j1)?,
        "default->optin replay must match fresh optin"
    );
    assert_eq!(
        fs::read(&default_from_optin)?,
        fs::read(&default_idx)?,
        "optin->default replay must match fresh default"
    );
    assert_eq!(
        fs::read(&optin_from_optin)?,
        fs::read(&optin_j1)?,
        "optin->optin replay must match fresh optin"
    );
    let d2o: serde_json::Value = serde_json::from_slice(&fs::read(&optin_from_default_prof)?)?;
    assert_eq!(
        d2o["run"]["reused_sccs"].as_u64(),
        Some(0),
        "default->optin must miss: {d2o}"
    );
    let o2d: serde_json::Value = serde_json::from_slice(&fs::read(&default_from_optin_prof)?)?;
    assert_eq!(
        o2d["run"]["reused_sccs"].as_u64(),
        Some(0),
        "optin->default must miss: {o2d}"
    );
    let profile: serde_json::Value = serde_json::from_slice(&fs::read(&optin_profile)?)?;
    assert!(
        profile["run"]["reused_sccs"].as_u64().unwrap_or(0) > 0,
        "{profile}"
    );
    let capped_prof: serde_json::Value = serde_json::from_slice(&fs::read(&optin_capped_prof)?)?;
    assert_eq!(
        capped_prof["run"]["reused_sccs"].as_u64(),
        Some(0),
        "changed --max-functions must miss: {capped_prof}"
    );

    // Changed registration binding (pthread_create dropped while main bytes stay identical) must miss replay.
    let mut code_no_pthread = CodeBuf::new(base + TEXT_OFF);
    code_no_pthread.emit(&[0x48, 0x83, 0xec, 0x28]);
    code_no_pthread.lea_rcx(cmp_pc);
    code_no_pthread.call_rel(qsort_plt);
    code_no_pthread.lea_rcx(cmp_pc);
    code_no_pthread.call_mem(qsort_slot);
    code_no_pthread.lea_rdx(worker_pc);
    code_no_pthread.call_mem(pthread_slot);
    code_no_pthread.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    while code_no_pthread.pc() < cmp_pc {
        code_no_pthread.bytes.push(0x90);
    }
    code_no_pthread.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    while code_no_pthread.pc() < worker_pc {
        code_no_pthread.bytes.push(0x90);
    }
    code_no_pthread.emit(&[0x31, 0xc0, 0xc3]);
    while code_no_pthread.pc() < qsort_plt {
        code_no_pthread.bytes.push(0x90);
    }
    let plt_end2 = code_no_pthread.plt_stub(qsort_slot) + 10;
    let elf_changed_bind = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code_no_pthread.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![
            ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            },
            ElfSym {
                name: "other_fn",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            },
        ],
        rela_dyn: vec![],
        rela_plt: vec![
            ElfRel {
                offset: qsort_slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            },
            ElfRel {
                offset: pthread_slot,
                sym: 2,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            },
        ],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: Some((qsort_plt - base, plt_end2 - base)),
    }
    .build();
    let changed_path = scratch.path("nonpie-changed-binding.elf");
    let changed_idx = scratch.path("nonpie-changed-binding.index");
    let changed_prof = scratch.path("nonpie-changed-binding.json");
    fs::write(&changed_path, elf_changed_bind)?;
    Build::elf(&changed_path, &changed_idx)
        .callbacks()
        .record()
        .replay(&optin_j1)
        .profile(&changed_prof)
        .run();
    let cb_prof: serde_json::Value = serde_json::from_slice(&fs::read(&changed_prof)?)?;
    assert_eq!(
        cb_prof["run"]["reused_sccs"].as_u64(),
        Some(0),
        "changed binding must miss: {cb_prof}"
    );
    assert!(
        row_at(&read(&changed_idx)?, worker_pc).is_none(),
        "replaced import must not discover worker"
    );
    Ok(())
}

#[test]
fn elf_pie_and_rebased_pie_resolve_runtime_addresses() -> Result<()> {
    let scratch = Scratch::new()?;
    let slot_off = RW_OFF + 0x18;
    let cmp_off = TEXT_OFF + 0x80;
    let plt_off = TEXT_OFF + 0xa0;

    let mut code = CodeBuf::new(TEXT_OFF);
    let main_off = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(cmp_off);
    let src_off = code.call_rel(plt_off);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

    while code.pc() < cmp_off {
        code.bytes.push(0x90);
    }
    assert_eq!(code.pc(), cmp_off);
    code.emit(&[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]);

    while code.pc() < plt_off {
        code.bytes.push(0x90);
    }
    assert_eq!(code.pc(), plt_off);
    let plt_end_off = code.plt_stub(slot_off) + 10;

    let elf = ElfSpec {
        pie: true,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_off,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![ElfSym {
            name: "qsort",
            info: (STB_GLOBAL << 4) | STT_FUNC,
            shndx: SHN_UNDEF,
            value: 0,
        }],
        rela_dyn: vec![],
        rela_plt: vec![ElfRel {
            offset: slot_off,
            sym: 1,
            kind: R_X86_64_JUMP_SLOT,
            addend: 0,
        }],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: Some((plt_off, plt_end_off)),
    }
    .build();
    let elf_path = scratch.path("pie.elf");
    fs::write(&elf_path, elf)?;

    for (label, base) in [("default", DEFAULT_PIE_BASE), ("rebased", CUSTOM_PIE_BASE)] {
        let out = scratch.path(&format!("pie-{label}.index"));
        let build = Build::elf(&elf_path, &out).callbacks();
        if label == "default" {
            build.run();
        } else {
            build.base(base).run();
        }
        let idx = read(&out)?;
        let cmp_pc = base + cmp_off;
        assert!(
            row_at(&idx, cmp_off).is_none(),
            "link-time offset must not be emitted"
        );
        let cmp = row_at(&idx, cmp_pc)
            .unwrap_or_else(|| panic!("{label}: missing callback at {cmp_pc:#x}"));
        assert!(cmp.failure().is_none());
        let expected = format!(
            "import-callback: caller={:#x} source={:#x} import=qsort slot={:#x} role=qsort.comparator arg=3 raw={cmp_pc:#x} target={cmp_pc:#x}",
            base + main_off,
            base + src_off,
            base + slot_off,
        );
        assert_eq!(callback_notes(cmp), vec![expected.as_str()]);
        assert!(!has_edge_to(&idx, base + main_off, cmp_pc));
    }
    Ok(())
}

#[test]
fn pe_win64_enum_windows_and_create_thread_including_rebased() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let enum_slot = base + u64::from(NAMED_IAT_RVA);
    // Module 0 has 1 symbol + terminator (16 bytes), so module 1 starts at +0x10.
    let thread_slot = base + u64::from(NAMED_IAT_RVA + 0x10);
    let enum_cb_rva = 0x1100u32;
    let thread_cb_rva = 0x1120u32;
    let enum_thunk_rva = 0x1140u32;

    let mut code = CodeBuf::new(base + 0x1000);
    let entry_va = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(base + u64::from(enum_cb_rva));
    let src_enum_va = code.call_rel(base + u64::from(enum_thunk_rva));
    code.lea_r8(base + u64::from(thread_cb_rva));
    let src_thread_va = code.call_mem(thread_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let entry_end = (code.pc() - base) as u32;

    code.align(16, 0x90);
    while code.pc() < base + u64::from(enum_cb_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);

    while code.pc() < base + u64::from(thread_cb_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0x31, 0xc0, 0xc3]);

    while code.pc() < base + u64::from(enum_thunk_rva) {
        code.bytes.push(0x90);
    }
    let thunk_end = (code.plt_stub(enum_slot) + 10 - base) as u32;

    let mut pe = PeBuilder::new(false);
    pe.entry = 0x1000;
    pe.imports = vec![
        ImportModule {
            name: "USER32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "KERNEL32.dll",
            symbols: &[ImportSymbol::Name("CreateThread")],
        },
    ];
    pe.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
        RuntimeFunction {
            code: enum_thunk_rva..thunk_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    // Add one DIR64 entry so PE rebasing is admitted cleanly.
    let ptr_rva = 0x3000u32;
    pe.dir64.push(ptr_rva);
    let mut data = vec![0u8; 16];
    data[..8].copy_from_slice(&(base + 0x1000).to_le_bytes());
    pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
    pe.section(".data", ptr_rva, 0x1000, READ_WRITE, data);
    let pe_path = scratch.path("callbacks.exe");
    fs::write(&pe_path, pe.build())?;

    let default_idx = scratch.path("pe-default.index");
    let optin_j1 = scratch.path("pe-optin-j1.index");
    let optin_j4 = scratch.path("pe-optin-j4.index");
    let rebased_idx = scratch.path("pe-rebased.index");
    Build::pe(&pe_path, &default_idx).run();
    Build::pe(&pe_path, &optin_j1).callbacks().jobs(1).run();
    Build::pe(&pe_path, &optin_j4).callbacks().jobs(4).run();
    Build::pe(&pe_path, &rebased_idx)
        .base(support::num("0x200000000"))
        .callbacks()
        .run();
    assert_eq!(
        fs::read(&optin_j1)?,
        fs::read(&optin_j4)?,
        "PE --jobs 1 must equal --jobs 4"
    );

    let default = read(&default_idx)?;
    assert!(row_at(&default, base + u64::from(enum_cb_rva)).is_none());
    assert!(row_at(&default, base + u64::from(thread_cb_rva)).is_none());

    for (idx_path, load_base) in [(&optin_j1, base), (&rebased_idx, 0x2_0000_0000u64)] {
        let idx = read(idx_path)?;
        let enum_cb = load_base + u64::from(enum_cb_rva);
        let thread_cb = load_base + u64::from(thread_cb_rva);
        let enum_row = row_at(&idx, enum_cb).expect("EnumWindows callback discovered");
        let thread_row = row_at(&idx, thread_cb).expect("CreateThread callback discovered");
        assert!(enum_row.failure().is_none());
        assert!(thread_row.failure().is_none());
        let expected_enum = format!(
            "import-callback: caller={:#x} source={:#x} import=user32.dll!EnumWindows slot={:#x} role=EnumWindows.enum_func arg=0 raw={enum_cb:#x} target={enum_cb:#x}",
            load_base + (entry_va - base),
            load_base + (src_enum_va - base),
            load_base + u64::from(NAMED_IAT_RVA),
        );
        let expected_thread = format!(
            "import-callback: caller={:#x} source={:#x} import=kernel32.dll!CreateThread slot={:#x} role=CreateThread.start_address arg=2 raw={thread_cb:#x} target={thread_cb:#x}",
            load_base + (entry_va - base),
            load_base + (src_thread_va - base),
            load_base + u64::from(NAMED_IAT_RVA + 0x10),
        );
        assert_eq!(callback_notes(enum_row), vec![expected_enum.as_str()]);
        assert_eq!(callback_notes(thread_row), vec![expected_thread.as_str()]);
        assert!(!has_edge_to(&idx, load_base + 0x1000, enum_cb));
        assert!(!has_edge_to(&idx, load_base + 0x1000, thread_cb));
    }
    Ok(())
}

#[test]
fn negative_controls_elf() -> Result<()> {
    let scratch = Scratch::new()?;

    // 1. Lookalike local symbol (`qsort` defined in this image, not undefined import).
    {
        let base = EXEC_BASE;
        let slot = base + RW_OFF + 0x18;
        let fake_qsort = base + TEXT_OFF + 0x80;
        let cb = base + TEXT_OFF + 0xa0;
        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.lea_rcx(cb);
        code.call_mem(slot);
        code.emit(&[0xc3]);
        while code.pc() < fake_qsort {
            code.bytes.push(0x90);
        }
        code.emit(&[0xc3]);
        while code.pc() < cb {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        let elf = ElfSpec {
            pie: false,
            interp: true,
            relro: true,
            bind_now: true,
            dynamic: true,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: Vec::new(),
            data: Vec::new(),
            dynsyms: vec![ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: 1,
                value: fake_qsort,
            }],
            rela_dyn: vec![],
            rela_plt: vec![ElfRel {
                offset: slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            }],
            static_irelative_slots: Vec::new(),
            text_flags: 0,
            plt_range: None,
        }
        .build();
        let path = scratch.path("lookalike.elf");
        let out = scratch.path("lookalike.index");
        fs::write(&path, elf)?;
        Build::elf(&path, &out).callbacks().run();
        assert!(
            row_at(&read(&out)?, cb).is_none(),
            "lookalike local qsort must be rejected"
        );
    }

    // 1b. Static ELF without PT_DYNAMIC actually calling through a static R_X86_64_IRELATIVE slot.
    {
        let base = EXEC_BASE;
        let irel_slot = base + DATA_OFF;
        let cb = base + TEXT_OFF + 0xa0;
        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.lea_rcx(cb);
        code.call_mem(irel_slot);
        code.emit(&[0xc3]);
        while code.pc() < cb {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        let elf = ElfSpec {
            pie: false,
            interp: false,
            relro: false,
            bind_now: false,
            dynamic: false,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: Vec::new(),
            data: Vec::new(),
            dynsyms: Vec::new(),
            rela_dyn: Vec::new(),
            rela_plt: Vec::new(),
            static_irelative_slots: vec![irel_slot],
            text_flags: 0,
            plt_range: None,
        }
        .build();
        let path = scratch.path("static-irel.elf");
        let out = scratch.path("static-irel.index");
        fs::write(&path, elf)?;
        Build::elf(&path, &out).callbacks().run();
        let idx = read(&out)?;
        assert!(
            row_at(&idx, cb).is_none(),
            "static ELF / IRELATIVE must not discover cb"
        );
        assert!(
            idx.functions
                .iter()
                .all(|row| callback_notes(row).is_empty())
        );
    }

    // 4. Mutable uncertified GLOB_DAT slot, weak/local/unique imports,
    // DT_PLTGOT reserved header overlap, RWX text/PLT segment,
    // unprotected/lazy JUMP_SLOT variants, dynamic IFUNC, and overlapping reloc.
    for (name, interp, relro, bind_now, text_flags, slot_off, sym_info, kind, overlap) in [
        (
            "mutable-got",
            true,
            false,
            false,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_GLOB_DAT,
            false,
        ),
        (
            "weak-import",
            true,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_WEAK << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "local-undef-import",
            true,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_LOCAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "unique-undef-import",
            true,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_GNU_UNIQUE << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "pltgot-header-overlap",
            true,
            true,
            true,
            0,
            RW_OFF + 0x08,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "rwx-plt-exec",
            true,
            true,
            true,
            7,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "jump-slot-no-relro",
            true,
            false,
            true,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "jump-slot-outside-relro",
            true,
            true,
            true,
            0,
            DATA_OFF,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "jump-slot-lazy",
            true,
            true,
            false,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "jump-slot-no-interp",
            false,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "dynamic-ifunc",
            true,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_GNU_IFUNC,
            R_X86_64_JUMP_SLOT,
            false,
        ),
        (
            "overlap-reloc",
            true,
            true,
            true,
            0,
            RW_OFF + 0x18,
            (STB_GLOBAL << 4) | STT_FUNC,
            R_X86_64_JUMP_SLOT,
            true,
        ),
    ] {
        let base = EXEC_BASE;
        let slot = base + slot_off;
        let cb = base + TEXT_OFF + 0xa0;
        let plt_pc = base + TEXT_OFF + 0xc0;
        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.lea_rcx(cb);
        let plt_range = if text_flags == 7 {
            code.call_rel(plt_pc);
            code.emit(&[0xc3]);
            while code.pc() < cb {
                code.bytes.push(0x90);
            }
            code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
            while code.pc() < plt_pc {
                code.bytes.push(0x90);
            }
            let end = code.plt_stub(slot) + 10;
            Some((plt_pc - base, end - base))
        } else {
            code.call_mem(slot);
            code.emit(&[0xc3]);
            while code.pc() < cb {
                code.bytes.push(0x90);
            }
            code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
            None
        };
        let mut rela_dyn = Vec::new();
        let mut rela_plt = Vec::new();
        if kind == R_X86_64_GLOB_DAT {
            rela_dyn.push(ElfRel {
                offset: slot,
                sym: 1,
                kind,
                addend: 0,
            });
        } else {
            rela_plt.push(ElfRel {
                offset: slot,
                sym: 1,
                kind,
                addend: 0,
            });
        }
        if overlap {
            rela_dyn.push(ElfRel {
                offset: slot + 4,
                sym: 0,
                kind: R_X86_64_RELATIVE,
                addend: 0,
            });
        }
        let elf = ElfSpec {
            pie: false,
            interp,
            relro,
            bind_now,
            dynamic: true,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: Vec::new(),
            data: Vec::new(),
            dynsyms: vec![ElfSym {
                name: "qsort",
                info: sym_info,
                shndx: SHN_UNDEF,
                value: 0,
            }],
            rela_dyn,
            rela_plt,
            static_irelative_slots: Vec::new(),
            text_flags,
            plt_range,
        }
        .build();
        let path = scratch.path(&format!("{name}.elf"));
        let out = scratch.path(&format!("{name}.index"));
        fs::write(&path, elf)?;
        Build::elf(&path, &out).callbacks().run();
        let idx = read(&out)?;
        assert!(row_at(&idx, cb).is_none(), "{name} must be rejected");
        assert!(
            idx.functions
                .iter()
                .all(|row| callback_notes(row).is_empty()),
            "{name} must not emit callback witnesses"
        );
    }

    // 7. Wrong argument ordinal (RDI instead of RCX), 8. mixed branch + mutable .data load,
    // 9. non-executable .rodata target, 10. failed decode target in .text.
    {
        let base = EXEC_BASE;
        let qsort_slot = base + RW_OFF + 0x18;
        let mutable_ptr = base + DATA_OFF;
        let rodata_target = base + RODATA_OFF;
        let bad_decode = base + TEXT_OFF + 0x100;
        let wrong_arg_cb = base + TEXT_OFF + 0x120;
        let mixed_a = base + TEXT_OFF + 0x140;
        let mixed_b = base + TEXT_OFF + 0x160;
        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        // Wrong argument: sets RDI (arg 0), clears RCX (arg 3).
        code.lea_rdi(wrong_arg_cb);
        code.emit(&[0x31, 0xc9]); // xor ecx, ecx
        code.call_mem(qsort_slot);
        // Unknown: loads callback pointer from mutable .data.
        code.mov_rcx_mem(mutable_ptr);
        code.call_mem(qsort_slot);
        // Mixed pointer value: RCX = mixed_a or mixed_b depending on edi.
        code.emit(&[0x85, 0xff, 0x74, 0x09]); // test edi, edi; jz +9 (skip lea+jmp? compute below)
        let patch_at = code.bytes.len() - 1;
        let then_start = code.pc();
        code.lea_rcx(mixed_a);
        code.emit(&[0xeb, 0x07]); // jmp +7
        let else_start = code.pc();
        code.bytes[patch_at] = (else_start - then_start) as u8;
        code.lea_rcx(mixed_b);
        code.call_mem(qsort_slot);
        // Non-executable target in .rodata.
        code.lea_rcx(rodata_target);
        code.call_mem(qsort_slot);
        // Failed decode target (invalid opcode 0x06 in 64-bit mode).
        code.lea_rcx(bad_decode);
        code.call_mem(qsort_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

        while code.pc() < bad_decode {
            code.bytes.push(0x90);
        }
        code.emit(&[0x06, 0xff, 0xff]); // invalid in x86-64
        while code.pc() < wrong_arg_cb {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        while code.pc() < mixed_a {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);
        while code.pc() < mixed_b {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x03, 0x00, 0x00, 0x00, 0xc3]);

        let mut data = vec![0u8; 8];
        data.copy_from_slice(&wrong_arg_cb.to_le_bytes());
        let elf = ElfSpec {
            pie: false,
            interp: true,
            relro: true,
            bind_now: true,
            dynamic: true,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: vec![0xb8, 0x09, 0x00, 0x00, 0x00, 0xc3], // valid code bytes, NOT executable!
            data,
            dynsyms: vec![ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            }],
            rela_dyn: vec![],
            rela_plt: vec![ElfRel {
                offset: qsort_slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            }],
            static_irelative_slots: Vec::new(),
            text_flags: 0,
            plt_range: None,
        }
        .build();
        let path = scratch.path("arg-controls.elf");
        let out = scratch.path("arg-controls.index");
        fs::write(&path, elf)?;
        Build::elf(&path, &out).callbacks().run();
        let idx = read(&out)?;
        for rejected in [wrong_arg_cb, mixed_a, mixed_b, rodata_target, bad_decode] {
            assert!(
                row_at(&idx, rejected).is_none(),
                "target {rejected:#x} must be rejected"
            );
        }
    }

    // 11. Interior target, 12. already-known target, and 13. exhausted function budget.
    {
        let base = EXEC_BASE;
        let qsort_slot = base + RW_OFF + 0x18;
        let host_fn = base + TEXT_OFF + 0x80;
        let interior_pc = host_fn + 0x0a; // strictly inside host_fn
        let jump_into_interior = base + TEXT_OFF + 0xb0;
        let known_cmp = base + TEXT_OFF + 0xd0;
        let new_cb = base + TEXT_OFF + 0xf0;

        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        code.call_rel(host_fn);
        code.call_rel(jump_into_interior);
        code.call_rel(known_cmp); // already known in primary catalog
        code.lea_rcx(interior_pc);
        code.call_mem(qsort_slot);
        code.lea_rcx(known_cmp);
        code.call_mem(qsort_slot);
        code.lea_rcx(new_cb);
        code.call_mem(qsort_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

        while code.pc() < host_fn {
            code.bytes.push(0x90);
        }
        // test edi, edi (2); jz +6 (2); mov eax, 1 (5); ret (1) -> offset 0x0a is interior_pc
        code.emit(&[0x85, 0xff, 0x74, 0x06, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        assert_eq!(code.pc(), interior_pc);
        code.emit(&[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]); // mov eax, 42; ret

        while code.pc() < jump_into_interior {
            code.bytes.push(0x90);
        }
        code.jmp_rel(interior_pc);

        while code.pc() < known_cmp {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x05, 0x00, 0x00, 0x00, 0xc3]);

        while code.pc() < new_cb {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x06, 0x00, 0x00, 0x00, 0xc3]);

        let elf = ElfSpec {
            pie: false,
            interp: true,
            relro: true,
            bind_now: true,
            dynamic: true,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: Vec::new(),
            data: Vec::new(),
            dynsyms: vec![ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            }],
            rela_dyn: vec![],
            rela_plt: vec![ElfRel {
                offset: qsort_slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            }],
            static_irelative_slots: Vec::new(),
            text_flags: 0,
            plt_range: None,
        }
        .build();
        let path = scratch.path("interior-known-budget.elf");
        fs::write(&path, elf)?;

        let default_idx = scratch.path("ikb-default.index");
        let optin_idx = scratch.path("ikb-optin.index");
        Build::elf(&path, &default_idx).run();
        Build::elf(&path, &optin_idx).callbacks().run();

        let default = read(&default_idx)?;
        let optin = read(&optin_idx)?;
        let primary_count = default.functions.len();

        // 11. Existing functions' CFG and tail classifications must be unchanged.
        for pc in [main_pc, host_fn, jump_into_interior] {
            let before = row_at(&default, pc).expect("primary before");
            let after = row_at(&optin, pc).expect("primary after");
            assert_eq!(after.blocks, before.blocks, "blocks unchanged at {pc:#x}");
            assert_eq!(after.ops, before.ops, "ops unchanged at {pc:#x}");
            assert_eq!(
                after.joined().calls,
                before.joined().calls,
                "calls unchanged at {pc:#x}"
            );
            assert_eq!(
                after.call_facts(),
                before.call_facts(),
                "call_facts unchanged at {pc:#x}"
            );
            assert_eq!(
                after.authority(),
                before.authority(),
                "authority unchanged at {pc:#x}"
            );
        }
        assert!(
            row_at(&optin, interior_pc).is_some(),
            "interior callback target {interior_pc:#x} analyzed in secondary partition; rows={:?}",
            optin
                .functions
                .iter()
                .map(|r| (format!("{:#x}", r.entry.1), r.diagnostics()))
                .collect::<Vec<_>>()
        );
        assert!(
            !has_edge_to(&optin, jump_into_interior, interior_pc),
            "must not add tail edge into interior"
        );
        assert!(
            !has_edge_to(&optin, host_fn, interior_pc),
            "must not split host_fn with tail edge"
        );

        // 12. Already-known target must not be duplicated, and its witness is preserved.
        let known_rows: Vec<_> = optin
            .functions
            .iter()
            .filter(|r| r.entry.1 == known_cmp)
            .collect();
        assert_eq!(
            known_rows.len(),
            1,
            "already-known target must not be duplicated"
        );
        assert!(
            !callback_notes(known_rows[0]).is_empty(),
            "already-known target retains witness"
        );
        assert_eq!(
            optin.functions.len(),
            primary_count + 2,
            "only interior_pc and new_cb added"
        );

        // 13. Exhausted function budget: honest header note, zero panic, deferred targets omitted.
        let capped_idx = scratch.path("ikb-capped.index");
        let max_fn = primary_count.to_string();
        Build::elf(&path, &capped_idx)
            .callbacks()
            .cap(max_fn.parse().expect("count"))
            .run();
        let capped = read(&capped_idx)?;
        assert!(
            row_at(&capped, interior_pc).is_none(),
            "deferred interior target not analyzed"
        );
        assert!(
            row_at(&capped, new_cb).is_none(),
            "deferred new_cb not analyzed"
        );
        let budget_line = capped
            .header
            .contracts
            .iter()
            .find(|c| c.starts_with("import-callback-budget:"))
            .expect("budget deferral note required");
        assert!(
            budget_line.contains("admitted=0 deferred=2 limit=0"),
            "{budget_line}"
        );
    }
    Ok(())
}

#[test]
fn negative_controls_pe() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let wrong_dll_slot = base + u64::from(NAMED_IAT_RVA);
    let missing_ext_slot = base + u64::from(NAMED_IAT_RVA + 0x10);
    let evil_dll_slot = base + u64::from(NAMED_IAT_RVA + 0x20);
    let suffix_dll_slot = base + u64::from(NAMED_IAT_RVA + 0x30);
    let mismatch_sym_slot = base + u64::from(NAMED_IAT_RVA + 0x40);
    let ordinal_slot = base + u64::from(NAMED_IAT_RVA + 0x50);
    let delay_slot = base + u64::from(pe_fixture::DELAY_IAT_RVA);
    let real_enum_slot = base + u64::from(NAMED_IAT_RVA + 0x60);
    let mut rejected = BTreeSet::new();

    let mut code = CodeBuf::new(base + 0x1000);
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    let slots = [
        (wrong_dll_slot, 0x1200u32),
        (missing_ext_slot, 0x1220u32),
        (evil_dll_slot, 0x1240u32),
        (suffix_dll_slot, 0x1250u32),
        (mismatch_sym_slot, 0x1260u32),
        (ordinal_slot, 0x1280u32),
        (delay_slot, 0x12a0u32),
    ];
    for (slot, cb_rva) in slots {
        let cb = base + u64::from(cb_rva);
        rejected.insert(cb);
        code.lea_rcx(cb);
        code.call_mem(slot);
    }
    // 7. Win64 RDI and RSI are callee-saved, NOT argument registers.
    let rdi_cb = base + 0x12c0u64;
    let rsi_cb = base + 0x12e0u64;
    rejected.insert(rdi_cb);
    rejected.insert(rsi_cb);
    code.lea_rdi(rdi_cb);
    code.lea_rsi(rsi_cb);
    code.emit(&[0x31, 0xc9]); // xor ecx, ecx
    code.call_mem(real_enum_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let entry_end = (code.pc() - base) as u32;

    let delay_thunk_rva = 0x1180u32;
    while code.pc() < base + u64::from(delay_thunk_rva) {
        code.bytes.push(0x90);
    }
    let delay_thunk_end = (code.emit(&[0xc3]) + 1 - base) as u32;

    for &cb in &rejected {
        while code.pc() < cb {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    }

    let mut pe = PeBuilder::new(false);
    pe.entry = 0x1000;
    pe.imports = vec![
        ImportModule {
            name: "other.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "user32",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "evil_user32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "user32.dll.evil",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "user32.dll",
            symbols: &[ImportSymbol::Name("CreateThread")],
        },
        ImportModule {
            name: "user32.dll",
            symbols: &[ImportSymbol::Ordinal(1)],
        },
        ImportModule {
            name: "user32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
    ];
    pe.delay_imports = vec![DelayImportModule {
        module: ImportModule {
            name: "user32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        handle: 0x3000,
        thunk: delay_thunk_rva,
    }];
    pe.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
        RuntimeFunction {
            code: delay_thunk_rva..delay_thunk_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
    pe.section(".data", 0x3000, 0x1000, READ_WRITE, vec![0u8; 16]);
    let pe_path = scratch.path("pe-controls.exe");
    let out = scratch.path("pe-controls.index");
    fs::write(&pe_path, pe.build())?;
    Build::pe(&pe_path, &out).callbacks().run();
    let idx = read(&out)?;
    for cb in rejected {
        assert!(
            row_at(&idx, cb).is_none(),
            "PE negative control {cb:#x} must be rejected"
        );
    }
    assert!(
        idx.functions
            .iter()
            .all(|row| callback_notes(row).is_empty()),
        "PE negative controls must not emit callback witnesses"
    );

    // Writable (.data WRITE) and RWX (WRITE | EXECUTE) IAT sections must be rejected.
    let set_rdata_flags = |bytes: &mut [u8], flags: u32| {
        let pe_off = u32::from_le_bytes(bytes[0x3c..0x40].try_into().expect("e_lfanew")) as usize;
        let sections = u16::from_le_bytes(
            bytes[pe_off + 6..pe_off + 8]
                .try_into()
                .expect("num sections"),
        ) as usize;
        let opt_size = u16::from_le_bytes(
            bytes[pe_off + 20..pe_off + 22]
                .try_into()
                .expect("opt size"),
        ) as usize;
        let table = pe_off + 24 + opt_size;
        let mut updated = false;
        for i in 0..sections {
            let hdr = table + i * 40;
            if &bytes[hdr..hdr + 8] == b".rdata\0\0" {
                bytes[hdr + 36..hdr + 40].copy_from_slice(&flags.to_le_bytes());
                updated = true;
            }
        }
        assert!(updated, ".rdata section header found");
    };
    let iat_slot = base + u64::from(NAMED_IAT_RVA);
    let iat_cb = base + 0x1100;
    let mut iat_code = CodeBuf::new(base + 0x1000);
    iat_code.emit(&[0x48, 0x83, 0xec, 0x28]);
    iat_code.lea_rcx(iat_cb);
    iat_code.call_mem(iat_slot);
    iat_code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let iat_entry_end = (iat_code.pc() - base) as u32;
    while iat_code.pc() < iat_cb {
        iat_code.bytes.push(0x90);
    }
    iat_code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    let mut iat_pe = PeBuilder::new(false);
    iat_pe.entry = 0x1000;
    iat_pe.imports = vec![ImportModule {
        name: "USER32.dll",
        symbols: &[ImportSymbol::Name("EnumWindows")],
    }];
    iat_pe.runtime_functions = vec![RuntimeFunction {
        code: 0x1000..iat_entry_end,
        unwind: Unwind::Info(&[1, 0, 0, 0]),
    }];
    iat_pe.section(".text", 0x1000, 0x1000, CODE, iat_code.bytes);
    let iat_bytes = iat_pe.build();
    for (label, flags) in [
        ("writable-data-iat", READ_WRITE),
        ("rwx-iat", CODE | READ_WRITE),
        ("no-read-iat", 0x0000_0040),
    ] {
        let mut patched = iat_bytes.clone();
        set_rdata_flags(&mut patched, flags);
        let path = scratch.path(&format!("{label}.exe"));
        let out = scratch.path(&format!("{label}.index"));
        fs::write(&path, patched)?;
        Build::pe(&path, &out).callbacks().run();
        let idx = read(&out)?;
        assert!(row_at(&idx, iat_cb).is_none(), "{label} must be rejected");
        assert!(
            idx.functions
                .iter()
                .all(|row| callback_notes(row).is_empty()),
            "{label} must not emit callback witnesses"
        );
    }
    Ok(())
}

#[test]
fn non_x86_images_reject_import_callback_discovery() {
    let mut request =
        ir_sdk::index::IndexBuildRequest::fixture(ir_sdk::index::EmbeddedFixture::Thumb);
    request.options.import_callbacks = true;
    assert!(matches!(request.build(),Err(e) if e.to_string().contains("import_callbacks")));
}
#[test]
fn pe_synthetic_dispatch_branch_cannot_hide_alternate_callback() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let iat_slot = base + u64::from(NAMED_IAT_RVA);
    let cb_decoy = base + 0x1100;
    let cb_real = base + 0x1120;

    // Build once to learn the exact synthetic address PE assigns to EnumWindows.
    let build_with_synth = |synth: u64| -> Vec<u8> {
        let mut code = CodeBuf::new(base + 0x1000);
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        // mov rax, qword ptr [rip + iat_slot]
        let d = code.disp(7, iat_slot);
        code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]);
        // mov rdx, imm64 (synthetic import address)
        code.emit(&[0x48, 0xba]);
        code.emit(&synth.to_le_bytes());
        // cmp rax, rdx; je real_arm
        code.emit(&[0x48, 0x39, 0xd0, 0x74, 0x09]);
        let patch_at = code.bytes.len() - 1;
        let then_start = code.pc();
        code.lea_rcx(cb_decoy);
        code.emit(&[0xeb, 0x07]); // jmp past lea cb_real
        let real_arm = code.pc();
        code.bytes[patch_at] = (real_arm - then_start) as u8;
        code.lea_rcx(cb_real);
        code.call_mem(iat_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let entry_end = (code.pc() - base) as u32;
        while code.pc() < cb_decoy {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        while code.pc() < cb_real {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);

        let mut pe = PeBuilder::new(false);
        pe.entry = 0x1000;
        pe.imports = vec![ImportModule {
            name: "USER32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        }];
        pe.runtime_functions = vec![RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        }];
        pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
        pe.build()
    };

    let probe = build_with_synth(0);
    let size_of_image = {
        let pe_off = u32::from_le_bytes(probe[0x3c..0x40].try_into().expect("e_lfanew")) as usize;
        u32::from_le_bytes(
            probe[pe_off + 24 + 56..pe_off + 24 + 60]
                .try_into()
                .expect("SizeOfImage"),
        )
    };
    let synthetic = base + u64::from(size_of_image);
    let path = scratch.path("pe-synth-branch.exe");
    let out = scratch.path("pe-synth-branch.index");
    fs::write(&path, build_with_synth(synthetic))?;
    Build::pe(&path, &out).callbacks().run();
    let idx = read(&out)?;
    assert!(
        row_at(&idx, cb_decoy).is_none(),
        "decoy callback must not be discovered"
    );
    assert!(
        row_at(&idx, cb_real).is_none(),
        "synthetic-branch comparison must not isolate cb_real"
    );
    assert!(
        idx.functions
            .iter()
            .all(|row| callback_notes(row).is_empty())
    );
    Ok(())
}

#[test]
fn pe_leaf_tail_to_iat_reading_callback_preserves_valid_archive() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let iat_slot = base + u64::from(NAMED_IAT_RVA);
    let ctor_rva = 0x1080u32;
    let member_rva = 0x1100u32;
    let leaf_rva = 0x1200u32;
    let cb_rva = 0x1240u32;
    let cb_d_rva = 0x1260u32;
    let vtable_rva = 0x6000u32;

    let mut code = CodeBuf::new(base + 0x1000);
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.call_rel(base + u64::from(ctor_rva));
    code.lea_rcx(base + u64::from(cb_rva));
    code.call_mem(iat_slot);
    code.lea_rcx(base + u64::from(cb_d_rva));
    code.call_mem(iat_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let entry_end = (code.pc() - base) as u32;

    while code.pc() < base + u64::from(ctor_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0x48, 0x83, 0xec, 0x28]); // sub rsp, 0x28
    let d = code.disp(7, base + u64::from(vtable_rva));
    code.emit(&[0x48, 0x8d, 0x05, d[0], d[1], d[2], d[3]]); // lea rax, [vtable]
    code.emit(&[0x48, 0x89, 0x01]); // mov [rcx], rax
    code.emit(&[0x48, 0x8b, 0x01, 0xff, 0x50, 0x08]); // mov rax, [rcx]; call [rax + 8]
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]); // add rsp, 0x28; ret
    let ctor_end = (code.pc() - base) as u32;

    while code.pc() < base + u64::from(member_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0x89, 0xc8, 0xc3]); // mov eax, ecx; ret
    let member_end = (code.pc() - base) as u32;

    while code.pc() < base + u64::from(leaf_rva) {
        code.bytes.push(0x90);
    }
    code.jmp_rel(base + u64::from(cb_rva)); // leaf tail-jumps to cb

    while code.pc() < base + u64::from(cb_rva) {
        code.bytes.push(0x90);
    }
    let d = code.disp(7, iat_slot);
    code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]); // mov rax, [iat_slot]
    code.emit(&[0xc3]);

    // Second restricted callback D reads the IAT and directly calls excluded callback C.
    while code.pc() < base + u64::from(cb_d_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    let d = code.disp(7, iat_slot);
    code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]); // mov rax, [iat_slot]
    code.call_rel(base + u64::from(cb_rva));
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

    let mut vtable = Vec::with_capacity(16);
    vtable.extend((base + u64::from(member_rva)).to_le_bytes());
    vtable.extend((base + u64::from(leaf_rva)).to_le_bytes());

    let mut pe = PeBuilder::new(false);
    pe.entry = 0x1000;
    pe.imports = vec![ImportModule {
        name: "USER32.dll",
        symbols: &[ImportSymbol::Name("EnumWindows")],
    }];
    pe.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
        },
        RuntimeFunction {
            code: ctor_rva..ctor_end,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
        },
        RuntimeFunction {
            code: member_rva..member_end,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    pe.dir64.push(vtable_rva);
    pe.dir64.push(vtable_rva + 8);
    pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
    pe.section(".rodata", vtable_rva, 0x1000, READ_ONLY, vtable);

    let path = scratch.path("pe-leaf-tail-cb.exe");
    let default_out = scratch.path("pe-leaf-tail-default.index");
    let d2o_out = scratch.path("pe-leaf-tail-d2o.index");
    let d2o_prof = scratch.path("pe-leaf-tail-d2o.json");
    let o2d_out = scratch.path("pe-leaf-tail-o2d.index");
    let o2d_prof = scratch.path("pe-leaf-tail-o2d.json");
    fs::write(&path, pe.build())?;
    Build::pe(&path, &default_out).record().run();
    let default_idx = read(&default_out)?;
    assert!(
        row_at(&default_idx, base + u64::from(leaf_rva)).is_some(),
        "default PE index must recover leaf"
    );
    Build::pe(&path, &d2o_out)
        .callbacks()
        .record()
        .replay(&default_out)
        .profile(&d2o_prof)
        .run();
    let idx = read(&d2o_out)?;
    let leaf = row_at(&idx, base + u64::from(leaf_rva)).expect("PE vtable leaf must be recovered");
    assert!(
        !leaf.authority().is_restricted(),
        "leaf stays unrestricted: {:?}",
        leaf.authority()
    );
    assert!(
        leaf.diagnostics()
            .iter()
            .any(|d| d.starts_with("pe-leaf-vtable:")),
        "leaf should carry pe-leaf-vtable diagnostic: {:?}",
        leaf.diagnostics()
    );
    assert!(
        row_at(&idx, base + u64::from(cb_rva)).is_none(),
        "conflicting restricted callback C must be excluded"
    );
    assert!(
        row_at(&idx, base + u64::from(cb_d_rva)).is_none(),
        "dependent restricted callback D must be excluded"
    );
    assert!(
        idx.header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callback-authority: excluded=2 ")),
        "both exclusions must be reported honestly: {:?}",
        idx.header.contracts
    );
    let d2o: serde_json::Value = serde_json::from_slice(&fs::read(&d2o_prof)?)?;
    assert_eq!(
        d2o["run"]["reused_sccs"].as_u64(),
        Some(0),
        "PE leaf default->optin must miss: {d2o}"
    );
    Build::pe(&path, &o2d_out)
        .record()
        .replay(&d2o_out)
        .profile(&o2d_prof)
        .run();
    let o2d: serde_json::Value = serde_json::from_slice(&fs::read(&o2d_prof)?)?;
    assert_eq!(
        o2d["run"]["reused_sccs"].as_u64(),
        Some(0),
        "PE leaf optin->default must miss: {o2d}"
    );
    Ok(())
}

#[test]
fn link_override_and_forwarder_exclude_import_callback_recovery() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let enum_slot = base + u64::from(NAMED_IAT_RVA);
    let thread_slot = base + u64::from(NAMED_IAT_RVA + 0x10);
    let enum_cb_rva = 0x1100u32;
    let thread_cb_rva = 0x1120u32;

    let mut code = CodeBuf::new(base + 0x1000);
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(base + u64::from(enum_cb_rva));
    code.call_mem(enum_slot);
    code.lea_r8(base + u64::from(thread_cb_rva));
    code.call_mem(thread_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let entry_end = (code.pc() - base) as u32;
    while code.pc() < base + u64::from(enum_cb_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    while code.pc() < base + u64::from(thread_cb_rva) {
        code.bytes.push(0x90);
    }
    code.emit(&[0x31, 0xc0, 0xc3]);

    let mut host = PeBuilder::new(false);
    host.entry = 0x1000;
    host.imports = vec![
        ImportModule {
            name: "USER32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        },
        ImportModule {
            name: "KERNEL32.dll",
            symbols: &[ImportSymbol::Name("CreateThread")],
        },
    ];
    host.runtime_functions = vec![RuntimeFunction {
        code: 0x1000..entry_end,
        unwind: Unwind::Info(&[1, 0, 0, 0]),
    }];
    host.section(".text", 0x1000, 0x1000, CODE, code.bytes);
    let host_path = scratch.path("link-host.exe");
    fs::write(&host_path, host.build())?;

    // Build linked library DLLs: one with a real summary for EnumWindows, one with a forwarder (summary = None).
    for (label, target) in [
        ("summary", ExportTarget::Code(0x1000)),
        (
            "forwarder",
            ExportTarget::Forwarder("other.EnumWindowsImpl"),
        ),
    ] {
        let mut dll = PeBuilder::new(true);
        dll.base = 0x1_8000_0000;
        dll.module_name = "user32.dll";
        dll.exports = vec![Export {
            ordinal: 1,
            name: Some("EnumWindows"),
            target,
        }];
        dll.section(".text", 0x1000, 0x1000, CODE, vec![0x31, 0xc0, 0xc3]);
        dll.runtime_functions = vec![RuntimeFunction {
            code: 0x1000..0x1003,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        }];
        let dll_path = scratch.path(&format!("user32-{label}.dll"));
        let dll_idx = scratch.path(&format!("user32-{label}.index"));
        let out = scratch.path(&format!("linked-{label}.index"));
        fs::write(&dll_path, dll.build())?;
        Build::pe(&dll_path, &dll_idx).exports().run();
        let link = format!("user32.dll={dll_idx}");
        Build::pe(&host_path, &out).link(&link).callbacks().run();
        let idx = read(&out)?;
        assert!(
            row_at(&idx, base + u64::from(enum_cb_rva)).is_none(),
            "{label}: linked EnumWindows must be excluded"
        );
        assert!(
            row_at(&idx, base + u64::from(thread_cb_rva)).is_some(),
            "{label}: unlinked CreateThread must remain"
        );
    }
    Ok(())
}

#[test]
fn incomplete_local_cfg_cpuid_sibling_arm_rejects_singleton() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    let qsort_slot = base + RW_OFF + 0x18;
    let cb_a = base + TEXT_OFF + 0xa0;
    let cb_b = base + TEXT_OFF + 0xc0;

    for (label, use_cpuid, arm2_cb, expect_found) in [
        ("cpuid-distinct", true, cb_b, false),
        ("complete-agreeing", false, cb_a, true),
    ] {
        let mut code = CodeBuf::new(base + TEXT_OFF);
        let main_pc = code.pc();
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        // test edi, edi; jz arm2; lea rcx, [cb_a]; jmp call_site
        code.emit(&[0x85, 0xff, 0x74, 0x00]);
        let jz_patch = code.bytes.len() - 1;
        let arm1_start = code.pc();
        code.lea_rcx(cb_a);
        code.emit(&[0xeb, 0x00]);
        let jmp_patch = code.bytes.len() - 1;
        let arm2_start = code.pc();
        code.bytes[jz_patch] = (arm2_start - arm1_start) as u8;
        if use_cpuid {
            code.emit(&[0x0f, 0xa2]); // cpuid (unsupported -> TrapExit)
        } else {
            code.emit(&[0x90, 0x90]); // same length complete sibling arm
        }
        code.lea_rcx(arm2_cb);
        let call_site = code.pc();
        code.bytes[jmp_patch] = (call_site - arm2_start) as u8;
        code.call_mem(qsort_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        while code.pc() < cb_a {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
        while code.pc() < cb_b {
            code.bytes.push(0x90);
        }
        code.emit(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);

        let elf = ElfSpec {
            pie: false,
            interp: true,
            relro: true,
            bind_now: true,
            dynamic: true,
            entry_off: main_pc - base,
            text: code.bytes,
            rodata: Vec::new(),
            data: Vec::new(),
            dynsyms: vec![ElfSym {
                name: "qsort",
                info: (STB_GLOBAL << 4) | STT_FUNC,
                shndx: SHN_UNDEF,
                value: 0,
            }],
            rela_dyn: vec![],
            rela_plt: vec![ElfRel {
                offset: qsort_slot,
                sym: 1,
                kind: R_X86_64_JUMP_SLOT,
                addend: 0,
            }],
            static_irelative_slots: Vec::new(),
            text_flags: 0,
            plt_range: None,
        }
        .build();
        let path = scratch.path(&format!("sibling-{label}.elf"));
        let out = scratch.path(&format!("sibling-{label}.index"));
        fs::write(&path, elf)?;
        Build::elf(&path, &out).callbacks().run();
        let idx = read(&out)?;
        if expect_found {
            assert!(
                row_at(&idx, cb_a).is_some(),
                "{label}: agreeing complete sibling arm must recover cb_a"
            );
            assert!(row_at(&idx, cb_b).is_none());
            assert!(
                idx.functions
                    .iter()
                    .any(|row| !callback_notes(row).is_empty())
            );
        } else {
            assert!(
                row_at(&idx, cb_a).is_none(),
                "{label}: stopped CPUID sibling arm must not emit singleton cb_a"
            );
            assert!(
                row_at(&idx, cb_b).is_none(),
                "{label}: stopped CPUID sibling arm must not emit cb_b"
            );
            assert!(
                idx.functions
                    .iter()
                    .all(|row| callback_notes(row).is_empty())
            );
        }
    }
    Ok(())
}

#[test]
fn incomplete_sibling_tail_jump_to_excluded_code_rejects_singleton() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    let qsort_slot = base + RW_OFF + 0x18;
    let cb_a = base + TEXT_OFF + 0xa0;
    let cb_b = base + TEXT_OFF + 0xc0;
    let excluded_stub = base + TEXT_OFF + 0xe0;

    let mut code = CodeBuf::new(base + TEXT_OFF);
    let main_pc = code.pc();
    // Keep entry RSP intact (stack_at_exit == Some(0)) across both sibling branches;
    // move frame allocation to the common call_site so `jmp excluded_stub` genuinely
    // qualifies for tail rewriting when `Tails::enabled` is true.
    // test edi, edi; jz arm2; lea rcx, [cb_a]; jmp call_site
    code.emit(&[0x85, 0xff, 0x74, 0x00]);
    let jz_patch = code.bytes.len() - 1;
    let arm1_start = code.pc();
    code.lea_rcx(cb_a);
    code.emit(&[0xeb, 0x00]);
    let jmp_patch = code.bytes.len() - 1;
    let arm2_start = code.pc();
    code.bytes[jz_patch] = (arm2_start - arm1_start) as u8;
    code.jmp_rel(excluded_stub);
    let call_site = code.pc();
    code.bytes[jmp_patch] = (call_site - arm2_start) as u8;
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.call_mem(qsort_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let main_end = code.pc();

    while code.pc() < cb_a {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    let cb_a_end = code.pc();

    while code.pc() < cb_b {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);
    let cb_b_end = code.pc();

    while code.pc() < excluded_stub {
        code.bytes.push(0x90);
    }
    code.lea_rcx(cb_b);
    code.jmp_rel(call_site);

    let elf = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![ElfSym {
            name: "qsort",
            info: (STB_GLOBAL << 4) | STT_FUNC,
            shndx: SHN_UNDEF,
            value: 0,
        }],
        rela_dyn: vec![],
        rela_plt: vec![ElfRel {
            offset: qsort_slot,
            sym: 1,
            kind: R_X86_64_JUMP_SLOT,
            addend: 0,
        }],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: None,
    }
    .build();
    let path = scratch.path("excluded-tail.elf");
    fs::write(&path, elf)?;
    let default_idx = scratch.path("excluded-tail-default.index");
    Build::elf(&path, &default_idx).run();
    let default = read(&default_idx)?;

    let project = scratch.0.join("proj-excluded-tail");
    fs::create_dir(&project)?;
    fs::write(
        project.join("manifest.json"),
        serde_json::json!({
            "version": 1,
            "sha1": default.header.semantic_contract.sha1,
            "isa": "x86",
            "abi": "sysv",
            "load_base": 0,
            "code": [
                {"context": 0, "start": main_pc, "end": main_end},
                {"context": 0, "start": cb_a, "end": cb_a_end},
                {"context": 0, "start": cb_b, "end": cb_b_end},
            ],
        })
        .to_string(),
    )?;

    let out = scratch.path("excluded-tail-optin.index");
    Build::elf(&path, &out)
        .project(project.to_str().expect("UTF-8"))
        .callbacks()
        .run();
    let idx = read(&out)?;
    assert!(
        row_at(&idx, cb_a).is_none(),
        "refused sibling tail jump must not emit singleton cb_a"
    );
    assert!(
        row_at(&idx, cb_b).is_none(),
        "excluded sibling target cb_b must not be emitted"
    );
    assert!(
        idx.functions
            .iter()
            .all(|row| callback_notes(row).is_empty())
    );
    Ok(())
}

#[test]
fn elf_unverified_plt_displacement_overlap_rejects_witness() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    let qsort_slot = base + RW_OFF + 0x18;
    let cb = base + TEXT_OFF + 0xa0;
    let plt_pc = base + TEXT_OFF + 0xc0;

    let mut code = CodeBuf::new(base + TEXT_OFF);
    let main_pc = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(cb);
    code.call_rel(plt_pc);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    while code.pc() < cb {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    while code.pc() < plt_pc {
        code.bytes.push(0x90);
    }
    let plt_end = code.plt_stub(qsort_slot) + 10;

    let elf = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![ElfSym {
            name: "qsort",
            info: (STB_GLOBAL << 4) | STT_FUNC,
            shndx: SHN_UNDEF,
            value: 0,
        }],
        // Unresolved IRELATIVE overlaps the disp32 of `jmp [rip + qsort_slot]` after admitted `ENDBR64`.
        rela_dyn: vec![ElfRel {
            offset: plt_pc + 6,
            sym: 0,
            kind: R_X86_64_IRELATIVE,
            addend: 0,
        }],
        rela_plt: vec![ElfRel {
            offset: qsort_slot,
            sym: 1,
            kind: R_X86_64_JUMP_SLOT,
            addend: 0,
        }],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: Some((plt_pc - base, plt_end - base)),
    }
    .build();
    let path = scratch.path("plt-irel-overlap.elf");
    let out = scratch.path("plt-irel-overlap.index");
    fs::write(&path, elf)?;
    Build::elf(&path, &out).callbacks().run();
    let idx = read(&out)?;
    assert!(
        row_at(&idx, cb).is_none(),
        "PLT stub overlapping unverified IRELATIVE must not discover cb"
    );
    assert!(
        idx.functions
            .iter()
            .all(|row| callback_notes(row).is_empty())
    );
    Ok(())
}

#[test]
fn duplicate_dt_pltgot_rejects_witness() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    // Outside the first DT_PLTGOT header [0x3000, 0x3018), inside the second [0x3018, 0x3030).
    let qsort_slot = base + RW_OFF + 0x20;
    let cb = base + TEXT_OFF + 0xa0;

    let mut code = CodeBuf::new(base + TEXT_OFF);
    let main_pc = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(cb);
    code.call_mem(qsort_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    while code.pc() < cb {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);

    let elf = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![ElfSym {
            name: "qsort",
            info: (STB_GLOBAL << 4) | STT_FUNC,
            shndx: SHN_UNDEF,
            value: 0,
        }],
        rela_dyn: vec![],
        rela_plt: vec![ElfRel {
            offset: qsort_slot,
            sym: 1,
            kind: R_X86_64_JUMP_SLOT,
            addend: 0,
        }],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: None,
    }
    .build_with_extra_dyn(&[(DT_PLTGOT, base + RW_OFF + 0x18)]);
    let path = scratch.path("dup-pltgot.elf");
    let out = scratch.path("dup-pltgot.index");
    fs::write(&path, elf)?;
    Build::elf(&path, &out).callbacks().run();
    let idx = read(&out)?;
    assert!(
        row_at(&idx, cb).is_none(),
        "duplicate DT_PLTGOT must fail closed and reject cb"
    );
    assert!(
        idx.functions
            .iter()
            .all(|row| callback_notes(row).is_empty())
    );
    Ok(())
}

#[test]
fn truncated_first_instruction_in_project_code_spends_no_root_slot() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = EXEC_BASE;
    let qsort_slot = base + RW_OFF + 0x18;
    let cb_trunc = base + TEXT_OFF + 0x80;
    let cb_valid = base + TEXT_OFF + 0xa0;
    let mut code = CodeBuf::new(base + TEXT_OFF);
    let main_pc = code.pc();
    code.emit(&[0x48, 0x83, 0xec, 0x28]);
    code.lea_rcx(cb_trunc);
    code.call_mem(qsort_slot);
    code.lea_rcx(cb_valid);
    code.call_mem(qsort_slot);
    code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    let main_end = code.pc();
    while code.pc() < cb_trunc {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]); // 5-byte mov eax, 1 + ret
    while code.pc() < cb_valid {
        code.bytes.push(0x90);
    }
    code.emit(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);
    let valid_end = code.pc();

    let elf = ElfSpec {
        pie: false,
        interp: true,
        relro: true,
        bind_now: true,
        dynamic: true,
        entry_off: main_pc - base,
        text: code.bytes,
        rodata: Vec::new(),
        data: Vec::new(),
        dynsyms: vec![ElfSym {
            name: "qsort",
            info: (STB_GLOBAL << 4) | STT_FUNC,
            shndx: SHN_UNDEF,
            value: 0,
        }],
        rela_dyn: vec![],
        rela_plt: vec![ElfRel {
            offset: qsort_slot,
            sym: 1,
            kind: R_X86_64_JUMP_SLOT,
            addend: 0,
        }],
        static_irelative_slots: Vec::new(),
        text_flags: 0,
        plt_range: None,
    }
    .build();
    let path = scratch.path("trunc-insn.elf");
    fs::write(&path, elf)?;

    let default_idx = scratch.path("trunc-default.index");
    Build::elf(&path, &default_idx).run();
    let default = read(&default_idx)?;
    let primary_count = default.functions.len();

    let project = scratch.0.join("proj");
    fs::create_dir(&project)?;
    fs::write(
        project.join("manifest.json"),
        serde_json::json!({
            "version": 1,
            "sha1": default.header.semantic_contract.sha1,
            "isa": "x86",
            "abi": "sysv",
            "load_base": 0,
            "code": [
                {"context": 0, "start": main_pc, "end": main_end},
                {"context": 0, "start": cb_trunc, "end": cb_trunc + 1},
                {"context": 0, "start": cb_valid, "end": valid_end},
            ],
        })
        .to_string(),
    )?;

    let out = scratch.path("trunc-optin.index");
    let max_fn = (primary_count + 1).to_string();
    Build::elf(&path, &out)
        .project(project.to_str().expect("UTF-8"))
        .callbacks()
        .cap(max_fn.parse().expect("count"))
        .run();
    let idx = read(&out)?;
    assert!(
        row_at(&idx, cb_trunc).is_none(),
        "truncated 1-byte instruction must be rejected"
    );
    assert!(
        row_at(&idx, cb_valid).is_some(),
        "valid callback must receive the unspent root slot"
    );
    assert!(
        !idx.header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callback-budget:")),
        "truncated candidate must not consume the root slot: {:?}",
        idx.header.contracts
    );
    Ok(())
}

#[test]
fn pe_leaf_exclusion_rebuilds_callback_with_foreign_flow_loss() -> Result<()> {
    let scratch = Scratch::new()?;
    let base = pe_fixture::IMAGE_BASE;
    let iat_slot = base + u64::from(NAMED_IAT_RVA);
    let ctor_rva = 0x1080u32;
    let member_rva = 0x1100u32;
    let leaf_rva = 0x1200u32;
    let cb_c_rva = 0x1240u32;
    let cb_d_rva = 0x1260u32;
    let cb_e_rva = 0x1290u32;
    let vtable_rva = 0x6000u32;

    let build_pe = |with_leaf_conflict: bool| -> Vec<u8> {
        let mut code = CodeBuf::new(base + 0x1000);
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        if with_leaf_conflict {
            code.call_rel(base + u64::from(ctor_rva));
        }
        code.lea_rcx(base + u64::from(cb_c_rva));
        code.call_mem(iat_slot);
        code.lea_rcx(base + u64::from(cb_d_rva));
        code.call_mem(iat_slot);
        code.lea_rcx(base + u64::from(cb_e_rva));
        code.call_mem(iat_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let entry_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(ctor_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        let d = code.disp(7, base + u64::from(vtable_rva));
        code.emit(&[0x48, 0x8d, 0x05, d[0], d[1], d[2], d[3]]);
        code.emit(&[0x48, 0x89, 0x01]);
        code.emit(&[0x48, 0x8b, 0x01, 0xff, 0x50, 0x08]);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let ctor_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(member_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x89, 0xc8, 0xc3]);
        let member_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(leaf_rva) {
            code.bytes.push(0x90);
        }
        code.jmp_rel(base + u64::from(cb_c_rva));

        // Restricted leaf-target callback C reads the IAT and returns so
        // `win64_leaf` accepts `leaf_rva -> cb_c_rva`.
        while code.pc() < base + u64::from(cb_c_rva) {
            code.bytes.push(0x90);
        }
        let d = code.disp(7, iat_slot);
        code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]);
        code.emit(&[0xc3]);

        // Restricted callback D forwards an unresolved table pointer loaded from
        // its live incoming [rdx] into E before calling C (since Win64 calls
        // clobber volatile rdx), then reads the IAT and calls C.
        while code.pc() < base + u64::from(cb_d_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        code.emit(&[0x48, 0x8b, 0x0a]); // mov rcx, [rdx]
        code.call_rel(base + u64::from(cb_e_rva));
        let d = code.disp(7, iat_slot);
        code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]);
        code.call_rel(base + u64::from(cb_c_rva));
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

        // Callback E performs a memory-indirect dispatch through its incoming RCX
        // parameter (`call qword ptr [rcx]`), so backward value-flow enters caller D
        // and records a foreign flow loss with `loss.owner == D`.
        while code.pc() < base + u64::from(cb_e_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[
            0x48, 0x83, 0xec, 0x28, 0xff, 0x11, 0x48, 0x83, 0xc4, 0x28, 0xc3,
        ]);

        let mut pe = PeBuilder::new(false);
        pe.entry = 0x1000;
        pe.imports = vec![ImportModule {
            name: "USER32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        }];
        pe.runtime_functions = vec![RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
        }];
        if with_leaf_conflict {
            pe.runtime_functions.push(RuntimeFunction {
                code: ctor_rva..ctor_end,
                unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
            });
            pe.runtime_functions.push(RuntimeFunction {
                code: member_rva..member_end,
                unwind: Unwind::Info(&[1, 0, 0, 0]),
            });
            let mut vtable = Vec::with_capacity(16);
            vtable.extend((base + u64::from(member_rva)).to_le_bytes());
            vtable.extend((base + u64::from(leaf_rva)).to_le_bytes());
            pe.dir64.push(vtable_rva);
            pe.dir64.push(vtable_rva + 8);
            pe.section(".rodata", vtable_rva, 0x1000, READ_ONLY, vtable);
        }
        pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
        pe.build()
    };

    // Positive control without leaf conflict: confirm E really records a foreign
    // flow loss owned by D (`flow_losses.owner == D`).
    let pos_path = scratch.path("pe-leaf-flow-loss-pos.exe");
    let pos_out = scratch.path("pe-leaf-flow-loss-pos.index");
    fs::write(&pos_path, build_pe(false))?;
    Build::pe(&pos_path, &pos_out).callbacks().run();
    let pos_idx = read(&pos_out)?;
    assert!(
        row_at(&pos_idx, base + u64::from(cb_c_rva)).is_some(),
        "positive control C must exist"
    );
    assert!(
        row_at(&pos_idx, base + u64::from(cb_d_rva)).is_some(),
        "positive control D must exist"
    );
    let pos_e =
        row_at(&pos_idx, base + u64::from(cb_e_rva)).expect("positive control E must exist");
    assert!(
        pos_e
            .joined()
            .flow_losses
            .iter()
            .any(|loss| loss.owner.1 == base + u64::from(cb_d_rva)),
        "positive control E must carry a foreign flow loss owned by D: {:?}",
        pos_e.joined().flow_losses
    );

    // Conflict case: leaf tail-jumps to C, excluding C, D, and foreign-dependent E.
    let path = scratch.path("pe-leaf-flow-loss.exe");
    let out = scratch.path("pe-leaf-flow-loss.index");
    fs::write(&path, build_pe(true))?;
    Build::pe(&path, &out).callbacks().run();
    let idx = read(&out)?;
    let leaf = row_at(&idx, base + u64::from(leaf_rva)).expect("PE vtable leaf must be recovered");
    assert!(
        !leaf.authority().is_restricted(),
        "leaf stays unrestricted: {:?}",
        leaf.authority()
    );
    assert!(
        row_at(&idx, base + u64::from(cb_c_rva)).is_none(),
        "conflicting callback C must be excluded"
    );
    assert!(
        row_at(&idx, base + u64::from(cb_d_rva)).is_none(),
        "dependent callback D must be excluded"
    );
    assert!(
        row_at(&idx, base + u64::from(cb_e_rva)).is_none(),
        "foreign flow-loss dependent E must be excluded"
    );
    assert!(
        idx.header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callback-authority: excluded=3 ")),
        "all three exclusions must be reported honestly: {:?}",
        idx.header.contracts
    );
    assert!(
        idx.functions
            .iter()
            .flat_map(|row| &row.joined().flow_losses)
            .all(|loss| loss.owner.1 != base + u64::from(cb_c_rva)
                && loss.owner.1 != base + u64::from(cb_d_rva)),
        "no surviving row may retain a foreign flow loss owned by excluded callback C or D"
    );
    Ok(())
}
