pub fn cartridge(text_bytes: &[u8], symbols: &[(&str, u32, u32, u8)]) -> (Vec<u8>, Vec<u8>) {
    const ROOT: u32 = 0x0800_0100;
    let mut strings = vec![0];
    for (name, ..) in symbols {
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let section_names = b"\0.text\0.strtab\0.symtab\0.shstrtab\0";
    let offset = |buf: &[u8], name: &str| buf.split_inclusive(|&byte| byte == 0)
        .scan(0usize, |offset, word| { let n = *offset; *offset += word.len(); Some((n, word)) })
        .find_map(|(offset, word)| (word.strip_suffix(&[0]) == Some(name.as_bytes())).then_some(offset as u32))
        .expect("fixture symbol is in string table");
    let u16 = |data: &mut [u8], at: usize, n: u16| data[at..at + 2].copy_from_slice(&n.to_le_bytes());
    let u32 = |data: &mut [u8], at: usize, n: u32| data[at..at + 4].copy_from_slice(&n.to_le_bytes());
    let mut elf = vec![0; 52];
    elf[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    u16(&mut elf, 16, 2); // ET_EXEC
    u16(&mut elf, 18, 40); // EM_ARM
    u32(&mut elf, 20, 1);
    u32(&mut elf, 24, ROOT | 1);
    u16(&mut elf, 40, 52);
    u16(&mut elf, 46, 40);
    u16(&mut elf, 48, 5);
    u16(&mut elf, 50, 4);
    let text = elf.len() as u32;
    elf.extend_from_slice(text_bytes);
    let strtab = elf.len() as u32;
    elf.extend_from_slice(&strings);
    elf.resize(elf.len().next_multiple_of(4), 0);
    let symtab = elf.len() as u32;
    elf.extend_from_slice(&[0; 16]);
    for &(name, value, size, info) in symbols {
        let mut sym = [0; 16];
        u32(&mut sym, 0, offset(&strings, name));
        u32(&mut sym, 4, value);
        u32(&mut sym, 8, size);
        sym[12] = info;
        u16(&mut sym, 14, 1);
        elf.extend_from_slice(&sym);
    }
    let shstr = elf.len() as u32;
    elf.extend_from_slice(section_names);
    elf.resize(elf.len().next_multiple_of(4), 0);
    let section_headers = elf.len() as u32;
    u32(&mut elf, 32, section_headers);
    elf.extend_from_slice(&[0; 40]);
    for (name, ty, flags, address, at, size, link, info, align, entsize) in [
        (".text", 1, 6, ROOT, text, text_bytes.len() as u32, 0, 0, 4, 0),
        (".strtab", 3, 0, 0, strtab, strings.len() as u32, 0, 0, 1, 0),
        (".symtab", 2, 0, 0, symtab, shstr - symtab, 2, 4, 4, 16),
        (".shstrtab", 3, 0, 0, shstr, section_names.len() as u32, 0, 0, 1, 0),
    ] {
        let mut section = [0; 40];
        for (i, n) in [offset(section_names, name), ty, flags, address, at, size, link, info, align, entsize].into_iter().enumerate() {
            u32(&mut section, i * 4, n);
        }
        elf.extend_from_slice(&section);
    }
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(text_bytes);
    (elf, rom)
}
