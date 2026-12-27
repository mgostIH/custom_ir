pub const DECRYPT: u64 = 0x4010c0;
pub const RODATA: u64 = 0x402000;
const TEXT: u64 = 0x401000;
const DATA: u64 = 0x403000;

fn u32_at(bytes: &mut [u8], at: usize, n: u32) {
    bytes[at..at + 4].copy_from_slice(&n.to_le_bytes());
}
fn u64_at(bytes: &mut [u8], at: usize, n: u64) {
    bytes[at..at + 8].copy_from_slice(&n.to_le_bytes());
}

fn displacement(code: &mut Vec<u8>, pc: u64, target: u64) {
    let next = pc + code.len() as u64 + 4;
    code.extend_from_slice(
        &i32::try_from(target as i64 - next as i64)
            .expect("rel32")
            .to_le_bytes(),
    );
}

fn caller(pc: u64, target: u64, pointer: Option<u64>, len: u32, key: u8) -> Vec<u8> {
    let mut code = vec![0x48, 0x83, 0xec, 0x28]; // sub rsp,40
    if let Some(pointer) = pointer {
        code.push(0xbf); // mov edi, pointer
        code.extend_from_slice(&(pointer as u32).to_le_bytes());
    }
    code.push(0xbe); // mov esi,len
    code.extend_from_slice(&len.to_le_bytes());
    code.push(0xba); // mov edx,key
    code.extend_from_slice(&u32::from(key).to_le_bytes());
    code.extend_from_slice(&[0x48, 0x8d, 0x0c, 0x24, 0xe8]); // lea rcx,[rsp]; call rel32
    displacement(&mut code, pc, target);
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]); // add rsp,40; ret
    code
}

pub fn image() -> Vec<u8> {
    let mut image = vec![0; 0x3d00];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, 0x3400);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 3, 0, 64, 0, 7, 0, 6, 0]);
    for (i, (file, pc, flags, size)) in [
        (0x1000, TEXT, 5, 0x400),
        (0x2000, RODATA, 4, 0x80),
        (0x3000, DATA, 6, 0x10),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 64 + i * 56;
        u32_at(&mut image, at, 1);
        u32_at(&mut image, at + 4, flags);
        u64_at(&mut image, at + 8, file);
        u64_at(&mut image, at + 16, pc);
        u64_at(&mut image, at + 24, pc);
        u64_at(&mut image, at + 32, size);
        u64_at(&mut image, at + 40, size);
        u64_at(&mut image, at + 48, 0x1000);
    }
    for (offset, key, plain) in [
        (0x2000, 0x5a, &b"Alpha\0"[..]),
        (0x2020, 0x31, &b"second!\0"[..]),
    ] {
        for (byte, plain) in image[offset..offset + plain.len()].iter_mut().zip(plain) {
            *byte = *plain ^ key;
        }
    }
    image[0x3000] = 17;

    let (inline_pc, noop, fail, spin, mutate) = (
        TEXT + 0x100,
        TEXT + 0x140,
        TEXT + 0x1c0,
        TEXT + 0x200,
        TEXT + 0x240,
    );
    let mut inline = vec![0x48, 0x83, 0xec, 0x28, 0x48, 0xb8]; // allocate frame; movabs rax,imm64
    inline.extend(b"Inline\0".iter().map(|b| b ^ 0x69));
    inline.push(0);
    inline.extend_from_slice(&[0x48, 0x89, 0x04, 0x24, 0x48, 0x8d, 0x3c, 0x24, 0x31, 0xc0]); // [rsp]=rax; rdi=rsp; eax=0
    inline.extend_from_slice(&[
        0x80, 0x34, 0x07, 0x69, 0xff, 0xc0, 0x83, 0xf8, 7, 0x72, 0xf5,
    ]); // XOR loop
    inline.push(0xe8);
    displacement(&mut inline, inline_pc, noop);
    inline.extend_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

    let mut unavailable = vec![0xe8];
    displacement(&mut unavailable, fail, 0x406000);
    unavailable.push(0xc3);
    let mut call_unavailable = vec![0x41, 0xb8, 0, 0, 0, 0, 0x41, 0xb9, 0, 0, 0, 0]; // mov r8d,0; mov r9d,0
    call_unavailable.extend(caller(
        TEXT + 0x190 + call_unavailable.len() as u64,
        fail,
        Some(RODATA),
        1,
        0,
    ));
    let mut mutation = vec![0xfe, 0x05]; // inc byte ptr [rip+disp32]
    displacement(&mut mutation, mutate, DATA);
    mutation.extend_from_slice(&[0x0f, 0xb6, 0x05]); // movzx eax,byte ptr [rip+disp32]
    displacement(&mut mutation, mutate, DATA);
    mutation.push(0xc3);
    let frame_read = TEXT + 0x2a0;
    let frame_alias = TEXT + 0x370;
    let frame_caller = |pc: u64, target: u64| {
        let mut code = vec![
            0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x3c, 0x24, // sub rsp,40; lea rdi,[rsp]
            0x48, 0x8d, 0x74, 0x24, 0x10,
        ]; // lea rsi,[rsp+16]
        if target == frame_alias {
            code.push(0xe8);
            displacement(&mut code, pc, noop); // Preserve both volatile argument registers.
        }
        code.push(0xe8);
        displacement(&mut code, pc, target);
        code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        code
    };
    let opaque_call = TEXT + 0x320;
    let mut conditional = vec![
        0x8d, 0x47, 0x01, 0x0f, 0xaf, 0xc7, 0xa8, 1, 0x75, 6, 0xb8, 42, 0, 0, 0, 0xc3, 0x48, 0x83,
        0xec, 8, 0xe8,
    ]; // if x*(x+1) is odd, call consume
    displacement(&mut conditional, opaque_call, noop);
    conditional.extend([0x48, 0x83, 0xc4, 8, 0xc3]);

    let functions = [
        (
            TEXT,
            "first_caller",
            caller(TEXT, DECRYPT, Some(RODATA), 6, 0x5a),
        ),
        (
            TEXT + 0x40,
            "second_caller",
            caller(TEXT + 0x40, DECRYPT, Some(RODATA + 0x20), 8, 0x31),
        ),
        (
            TEXT + 0x80,
            "unknown_caller",
            caller(TEXT + 0x80, DECRYPT, None, 6, 0x5a),
        ),
        (
            DECRYPT,
            "decrypt",
            vec![
                0x85, 0xf6, 0x74, 0x14, 0x31, 0xc0, 0x44, 0x0f, 0xb6, 0x04, 0x07, 0x41, 0x31, 0xd0,
                0x44, 0x88, 0x04, 0x01, 0xff, 0xc0, 0x39, 0xf0, 0x72, 0xee, 0xc3,
            ],
        ),
        (inline_pc, "inline_decode", inline),
        (noop, "consume", vec![0xc3]),
        (
            TEXT + 0x150,
            "opaque",
            vec![
                0x8d, 0x47, 0x01, 0x0f, 0xaf, 0xc7, 0xa8, 1, 0x75, 6, 0xb8, 42, 0, 0, 0, 0xc3,
                0xb8, 99, 0, 0, 0, 0xc3,
            ],
        ), // x*(x+1) is even
        (
            TEXT + 0x180,
            "input_dependent",
            vec![0x48, 0x89, 0xf8, 0xc3],
        ), // mov rax,rdi; ret
        (TEXT + 0x190, "caller_unavailable", call_unavailable),
        (fail, "unavailable", unavailable),
        (
            TEXT + 0x1d0,
            "caller_spin",
            caller(TEXT + 0x1d0, spin, Some(RODATA), 1, 0),
        ),
        (spin, "spin", vec![0xeb, 0xfe]),
        (mutate, "mutate_initial", mutation),
        (
            TEXT + 0x280,
            "undefined_branch",
            vec![0x0f, 0xaf, 0xc7, 0x74, 1, 0xc3, 0xc3],
        ), // imul makes ZF undefined.
        (frame_read, "read_frame", vec![0x0f, 0xb6, 0x07, 0xc3]), // movzx eax,byte [rdi]; ret
        (frame_read, "load_frame_alias", vec![]),
        (
            frame_alias,
            "alias_frame",
            vec![
                0x48, 0x8d, 0x44, 0x24, 0x18, 0x48, 0x39, 0xc6, 0x75,
                0x0a, // require rsi == entry rsp+24
                0xc6, 0x47, 0x10, 0x37, 0x0f, 0xb6, 0x06, 0x48, 0x29, 0xfe, 0xc3,
            ],
        ),
        (
            TEXT + 0x2c0,
            "caller_alias_frame",
            frame_caller(TEXT + 0x2c0, frame_alias),
        ),
        (
            TEXT + 0x2e0,
            "caller_read_frame",
            frame_caller(TEXT + 0x2e0, frame_read),
        ),
        (
            TEXT + 0x300,
            "backward_stop",
            vec![0xeb, 4, 0x48, 0x83, 0xc0, 1, 0xeb, 0xfa],
        ),
        (opaque_call, "opaque_call", conditional),
        (
            TEXT + 0x350,
            "masked_result",
            vec![0x89, 0xf8, 0x83, 0xe0, 31, 0xc3],
        ), // eax = edi & 31
    ];
    let mut strings = vec![0];
    let mut symbols = vec![0; 24];
    for (pc, name, code) in functions {
        let file = (pc - TEXT) as usize + 0x1000;
        image[file..file + code.len()].copy_from_slice(&code);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]); // GLOBAL FUNC, .text
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(code.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let section_names = b"\0.text\0.rodata\0.data\0.symtab\0.strtab\0.shstrtab\0";
    image[0x3600..0x3600 + symbols.len()].copy_from_slice(&symbols);
    image[0x3900..0x3900 + strings.len()].copy_from_slice(&strings);
    image[0x3c00..0x3c00 + section_names.len()].copy_from_slice(section_names);
    for (i, (name, kind, flags, pc, offset, size, link, info, align, entsize)) in [
        (1, 1, 6, TEXT, 0x1000, 0x400, 0, 0, 16, 0),
        (7, 1, 2, RODATA, 0x2000, 0x80, 0, 0, 16, 0),
        (15, 1, 3, DATA, 0x3000, 0x10, 0, 0, 16, 0),
        (21, 2, 0, 0, 0x3600, symbols.len() as u64, 5, 1, 8, 24),
        (29, 3, 0, 0, 0x3900, strings.len() as u64, 0, 0, 1, 0),
        (37, 3, 0, 0, 0x3c00, section_names.len() as u64, 0, 0, 1, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 0x3400 + 64 * (i + 1);
        u32_at(&mut image, at, name);
        u32_at(&mut image, at + 4, kind);
        u64_at(&mut image, at + 8, flags);
        u64_at(&mut image, at + 16, pc);
        u64_at(&mut image, at + 24, offset);
        u64_at(&mut image, at + 32, size);
        u32_at(&mut image, at + 40, link);
        u32_at(&mut image, at + 44, info);
        u64_at(&mut image, at + 48, align);
        u64_at(&mut image, at + 56, entsize);
    }
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn image_after_opaque_call() -> Vec<u8> {
    let mut image = image();
    let mut code = caller(TEXT, DECRYPT, Some(RODATA), 6, 0x5a);
    let mut opaque = vec![0xe8];
    displacement(&mut opaque, TEXT + 4, 0x406000);
    code.splice(4..4, opaque);
    let call = 0x1c;
    code.truncate(call + 1);
    displacement(&mut code, TEXT, DECRYPT);
    code.extend_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
    image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    u64_at(&mut image, 0x3600 + 24 + 16, code.len() as u64);
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn eager_relro(tag: u64, flag: u64, unresolved: bool) -> Vec<u8> {
    let mut image = image();
    image[16] = 3; // ET_DYN
    image[56..58].copy_from_slice(&6u16.to_le_bytes());
    let segment = 64 + 56;
    u32_at(&mut image, segment + 4, 6);
    u64_at(&mut image, segment + 32, 0x1000);
    u64_at(&mut image, segment + 40, 0x1000);
    u64_at(&mut image, 0x3488, 3);
    let interpreter = b"/lib64/ld-linux-x86-64.so.2\0";
    for (i, kind, file, pc, size) in [
        (3, 0x6474_e552, 0x2000, RODATA, 0x1000),
        (4, 2, 0x2080, RODATA + 0x80, 0x60),
        (5, 3, 0x2200, RODATA + 0x200, interpreter.len() as u64),
    ] {
        let at = 64 + i * 56;
        u32_at(&mut image, at, kind);
        u64_at(&mut image, at + 8, file);
        u64_at(&mut image, at + 16, pc);
        u64_at(&mut image, at + 32, size);
        u64_at(&mut image, at + 40, size);
    }
    image[0x2200..0x2200 + interpreter.len()].copy_from_slice(interpreter);
    let rela_size = if unresolved { 48 } else { 24 };
    for (i, (kind, value)) in [
        (tag, flag),
        (7, RODATA + 0xe0),
        (8, rela_size),
        (9, 24),
        (21, 0),
    ]
    .into_iter()
    .enumerate()
    {
        u64_at(&mut image, 0x2080 + i * 16, kind);
        u64_at(&mut image, 0x2088 + i * 16, value);
    }
    u64_at(&mut image, 0x20e0, RODATA + 0x70);
    u64_at(&mut image, 0x20e8, 8); // R_X86_64_RELATIVE.
    u64_at(&mut image, 0x20f0, TEXT + 0x12);
    if unresolved {
        u64_at(&mut image, 0x20f8, RODATA + 0x78);
        u64_at(&mut image, 0x2100, 37); // R_X86_64_IRELATIVE.
        u64_at(&mut image, 0x2108, TEXT);
    }
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn relro_with_external_function() -> Vec<u8> {
    let mut image = eager_relro(24, 0, false);
    let dynamic = 64 + 4 * 56;
    for field in [32, 40] {
        u64_at(&mut image, dynamic + field, 0xa0);
    }
    u64_at(&mut image, 0x2098, RODATA + 0x300);
    for (i, (tag, value)) in [(6, RODATA + 0x400), (5, RODATA + 0x440), (10, 3), (11, 24)]
        .into_iter()
        .enumerate()
    {
        u64_at(&mut image, 0x20d0 + 16 * i, tag);
        u64_at(&mut image, 0x20d8 + 16 * i, value);
    }
    image[0x2110..0x2120].fill(0);
    u64_at(&mut image, 0x2300, RODATA + 0x70);
    u64_at(&mut image, 0x2308, (1 << 32) | 6); // R_X86_64_GLOB_DAT.
    u32_at(&mut image, 0x2418, 1);
    image[0x241c] = 0x12; // Global undefined STT_FUNC.
    image[0x2440..0x2443].copy_from_slice(b"\0f\0");
    image
}

/// Independent verified RELRO data, two bound imports and a loader-owned
/// reserved GOT word. Each reader is a single RIP-relative load and return.
#[allow(dead_code, reason = "only the contract matrix uses this variant")]
pub fn split_relro(concrete: bool) -> Vec<u8> {
    let mut image = relro_with_external_function();
    image[16] = 2;
    u64_at(&mut image, 0x20a8, 72);
    u64_at(&mut image, 0x2300, RODATA + 0x500);
    u64_at(&mut image, 0x2318, RODATA + 0x508);
    u64_at(&mut image, 0x2320, (1 << 32) | 7); // JUMP_SLOT
    u64_at(&mut image, 0x2330, RODATA + 0x70);
    u64_at(&mut image, 0x2338, 8); // RELATIVE
    u64_at(&mut image, 0x2340, 0x1234);
    u64_at(&mut image, 0x2510, 0x5678);
    image[60] = 8;
    image[0x3c40..0x3c49].copy_from_slice(b".got.plt\0");
    u64_at(&mut image, 0x3400 + 6 * 64 + 32, 0x49);
    let got = 0x3400 + 7 * 64;
    u32_at(&mut image, got, 64);
    u32_at(&mut image, got + 4, 1);
    for (field, n) in [
        (8, 3),
        (16, RODATA + 0x500),
        (24, 0x2500),
        (32, 24),
        (48, 8),
    ] {
        u64_at(&mut image, got + field, n);
    }
    for (i, offset, target) in [
        (5, 0x100, RODATA + 0x70),
        (7, 0x150, RODATA + 0x500),
        (13, 0x240, RODATA + 0x508),
        (14, 0x280, RODATA + 0x510),
        (20, 0x300, DATA),
    ] {
        let mut code = vec![0x48, 0x8b, 5];
        displacement(&mut code, TEXT + offset, target);
        code.push(0xc3);
        let at = 0x1000 + offset as usize;
        image[at..at + 8].copy_from_slice(&code);
        u64_at(&mut image, 0x3600 + i * 24 + 16, 8);
    }
    image[0x10c0..0x10c3].copy_from_slice(&[0x89, 0xf0, 0xc3]); // decrypt: eax = esi
    if !concrete {
        u32_at(&mut image, 64 + 4, 7); // no PF_R && !PF_W mapping
        u64_at(&mut image, 0x2080, 30); // DT_FLAGS=0: no verified eager RELRO
    }
    image
}

#[allow(dead_code, reason = "shared by trace and contract tests")]
pub fn split_callers() -> Vec<u8> {
    let mut image = split_relro(true);
    // Both direct and computed callers pass the runtime binding of f in RSI.
    for (offset, call) in [(0, &[0xe8, 0xb4, 0, 0, 0][..]), (0x180, &[0xff, 0xd0][..])] {
        let mut code = vec![0x48, 0x8b, 0x35];
        displacement(&mut code, TEXT + offset, RODATA + 0x500);
        code.extend_from_slice(call);
        code.push(0xc3);
        let start = 0x1000 + offset as usize;
        image[start..start + code.len()].copy_from_slice(&code);
    }
    u64_at(&mut image, 0x3600 + 8 * 24 + 16, 10);
    // Exercise compact transfer proofs about a tainted *callee* as well.
    image[0x1190..0x119b].copy_from_slice(&[0xbf, 42, 0, 0, 0, 0xe8, 0xb6, 0xff, 0xff, 0xff, 0xc3]);
    image
}

#[allow(dead_code, reason = "only the contract matrix exports this variant")]
pub fn split_exports() -> Vec<u8> {
    let mut image = split_relro(true);
    u32_at(&mut image, 0x3504, 11); // Publish the global functions as SHT_DYNSYM.
    // Bind the second GOT slot to g. Different symbol names need not mean
    // different runtime addresses (aliases, interposition).
    u64_at(&mut image, 0x20f8, 5);
    u64_at(&mut image, 0x2320, (2 << 32) | 6);
    u32_at(&mut image, 0x2430, 3);
    image[0x2434] = 0x12;
    image[0x2443..0x2445].copy_from_slice(b"g\0");
    let mut code = vec![0x48, 0x8b, 5];
    displacement(&mut code, TEXT + 0x150, RODATA + 0x500);
    code.extend([0x48, 0x3b, 5]);
    displacement(&mut code, TEXT + 0x150, RODATA + 0x508);
    code.extend([0x74, 6, 0xb8, 42, 0, 0, 0, 0xc3, 0xb8, 99, 0, 0, 0, 0xc3]);
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    u64_at(&mut image, 0x3600 + 7 * 24 + 16, code.len() as u64);
    image
}

#[allow(dead_code, reason = "only the trace suite uses this variant")]
pub fn split_dispatch() -> Vec<u8> {
    let mut image = split_exports();
    // Preserve the two GOT reads and comparison. Distinct slots select
    // decrypt; aliases select the other internal function at 0x401180.
    let mut code = vec![0xb8];
    code.extend((DECRYPT as u32).to_le_bytes());
    code.push(0xb9);
    code.extend(((TEXT + 0x180) as u32).to_le_bytes());
    code.extend([0x48, 0x0f, 0x44, 0xc1, 0xff, 0xd0, 0xc3]); // cmove rax,rcx; call rax; ret
    image[0x115e..0x115e + code.len()].copy_from_slice(&code);
    u64_at(&mut image, 0x3600 + 7 * 24 + 16, 14 + code.len() as u64);
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn relro_import_comparison(in_leaf: bool) -> Vec<u8> {
    let mut image = relro_with_external_function();
    image[16] = 2;
    u64_at(&mut image, 0x20a8, 48); // Two RELA entries.
    u64_at(&mut image, 0x20f8, 5);
    u64_at(&mut image, 0x2318, RODATA + 0x78);
    u64_at(&mut image, 0x2320, (2 << 32) | 6);
    u32_at(&mut image, 0x2430, 3);
    image[0x2434] = 0x12;
    image[0x2443..0x2445].copy_from_slice(b"g\0");
    let compare = |code: &mut Vec<u8>, pc| {
        code.extend_from_slice(&[0x48, 0x8b, 0x05]); // mov rax,[rip+GOT(f)]
        displacement(code, pc, RODATA + 0x70);
        code.extend_from_slice(&[0x48, 0x3b, 0x05]); // cmp rax,[rip+GOT(g)]
        displacement(code, pc, RODATA + 0x78);
    };
    if in_leaf {
        let mut code = Vec::new();
        compare(&mut code, TEXT + 0x140);
        code.extend([0x75, 2, 0x31, 0xf6, 0xc3]); // unequal: preserve rsi; equal: overwrite it.
        image[0x1140..0x1140 + code.len()].copy_from_slice(&code);
        u64_at(&mut image, 0x3600 + 6 * 24 + 16, code.len() as u64);
    } else {
        let direct = caller(TEXT, DECRYPT, Some(RODATA), 6, 0);
        let mut code = direct[..14].to_vec();
        code.extend([0x31, 0xd2]); // xor edx,edx
        compare(&mut code, TEXT);
        code.extend([0x0f, 0x95, 0xc2]); // setne dl
        code.extend_from_slice(&direct[19..24]);
        displacement(&mut code, TEXT, DECRYPT);
        code.extend_from_slice(&direct[28..]);
        image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
        u64_at(&mut image, 0x3600 + 24 + 16, code.len() as u64);
    }
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn image_with_copied_argument(refined: bool) -> Vec<u8> {
    let mut image = image();
    let mut code = vec![0x48, 0x83, 0xec, 0x28]; // sub rsp,40
    let skip = if refined {
        code.extend([0x4c, 0x89, 0xd6, 0x48, 0x83, 0xfe, 6, 0x75, 0]); // mov rsi,r10; cmp rsi,6; jne exit
        Some(code.len() - 1)
    } else {
        code.extend([0x41, 0xba, 6, 0, 0, 0]); // mov r10d,6
        None
    };
    code.push(0xe8);
    displacement(&mut code, TEXT, TEXT + 0x140);
    if !refined {
        code.extend([0x44, 0x89, 0xd6]);
    } // mov esi,r10d
    let direct = caller(TEXT, DECRYPT, Some(RODATA), 6, 0x5a);
    code.extend_from_slice(&direct[4..9]);
    code.extend_from_slice(&direct[14..24]);
    displacement(&mut code, TEXT, DECRYPT);
    if let Some(skip) = skip {
        code[skip] = (code.len() - skip - 1) as u8;
    }
    code.extend_from_slice(&direct[28..]);
    image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    u64_at(&mut image, 0x3600 + 24 + 16, code.len() as u64);
    image
}

#[allow(
    dead_code,
    reason = "only the eval integration suite uses this variant"
)]
pub fn image_with_split_stack_join() -> Vec<u8> {
    let mut image = image();
    let mut code = vec![
        0x48, 0x83, 0xec, 0x28, 0x85, 0xf6, 0x74, 14, // allocate; optionally skip dispatch
        0x83, 0xe0, 1, 0xff, 0x24, 0xc5, 0x40, 0x20, 0x40, 0, // jmp [rax*8+0x402040]
        0xeb, 0x24, 0x90, 0x90, // path through an out-of-extent cold fragment
    ];
    let direct = caller(TEXT, DECRYPT, Some(RODATA), 6, 0x5a);
    code.extend_from_slice(&direct[4..24]);
    displacement(&mut code, TEXT, DECRYPT);
    code.extend_from_slice(&direct[28..]);
    image[0x1000..0x1000 + code.len()].copy_from_slice(&code);
    image[0x1038..0x103e].copy_from_slice(&[0x48, 0x83, 0xec, 0x10, 0xeb, 0xd8]); // sub rsp,16; jump back to setup
    u64_at(&mut image, 0x3600 + 24 + 16, code.len() as u64);
    u64_at(&mut image, 0x2040, TEXT + 22);
    u64_at(&mut image, 0x2048, TEXT + 18);
    image
}
