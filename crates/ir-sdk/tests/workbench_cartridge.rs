use ir_core::provenance::Address;
use serde_json::json;
use std::{fs, path::PathBuf};
struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("custom-ir-workbench-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        Self(dir)
    }
    fn write(&self, name: &str, data: impl AsRef<[u8]>) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).expect("write fixture");
        path
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn thumb_pair() -> (Vec<u8>, Vec<u8>) {
    let mut elf = vec![0; 0x258];
    let word =
        |bytes: &mut [u8], at, value: u32| bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    let code = [1, 0x20, 0x70, 0x47]; // movs r0,#1; bx lr
    elf[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    elf[16..20].copy_from_slice(&[2, 0, 40, 0]); // ET_EXEC, EM_ARM
    word(&mut elf, 20, 1);
    word(&mut elf, 24, 0x0800_0101);
    word(&mut elf, 32, 0x190);
    elf[40..52].copy_from_slice(&[52, 0, 0, 0, 0, 0, 40, 0, 5, 0, 4, 0]);
    elf[0x80..0x84].copy_from_slice(&code);
    word(&mut elf, 0xa0, 1);
    word(&mut elf, 0xa4, 0x0800_0100);
    elf[0xae] = 1;
    elf[0xc0..0xc4].copy_from_slice(b"\0$t\0");
    let section_names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    elf[0xd0..0xd0 + section_names.len()].copy_from_slice(section_names);
    for (i, section) in [
        [1, 1, 6, 0x0800_0100, 0x80, 4, 0, 0, 2, 0],
        [7, 2, 0, 0, 0x90, 32, 3, 2, 4, 16],
        [15, 3, 0, 0, 0xc0, 4, 0, 0, 1, 0],
        [23, 3, 0, 0, 0xd0, section_names.len() as u32, 0, 0, 1, 0],
    ]
    .into_iter()
    .enumerate()
    {
        for (j, value) in section.into_iter().enumerate() {
            word(&mut elf, 0x190 + (i + 1) * 40 + j * 4, value);
        }
    }
    let mut rom = vec![0; 0x2_0000];
    rom[0x100..0x104].copy_from_slice(&code);
    (elf, rom)
}

#[test]
fn project_clips_cartridge_discovery_and_numeric_admission() -> Result<(), String> {
    use ir_workbench::claim::{MachineMemory, MachinePreparation, prepare_machine};
    let (elf, rom) = thumb_pair();
    let image = ir_image::admit(
        ir_image::ImageSource::Gba {
            rom: &rom,
            symbols: Some(&elf),
        },
        Default::default(),
        Default::default(),
    )
    .map_err(|e| e.to_string())?;
    let dir = Temp::new();
    let code = ir_analysis::project::CodeRange {
        context: 1,
        start: 0x0800_0102,
        end: 0x0800_0104,
    };
    dir.write(
        "manifest.json",
        json!({"version":1,"isa":"gba","abi":"aapcs","sha1":image.digest(),"code":[code]})
            .to_string(),
    );
    let project = ir_analysis::project::Project::load(&dir.0)?;
    let memory = MachineMemory::new(&image, Some(&project))?;
    let expected =
        ir_index::ImageAdmission::from_scoped_ranges(&[code], image.executable().scopes(), &[]);
    assert_eq!(
        memory.admission().expect("admission").code_sha256,
        expected.code_sha256
    );
    let at = |pc| Address {
        context: arch_common::registers::gba::THUMB,
        pc,
    };
    assert!(prepare_machine(&image, MachinePreparation::new(&memory, at(code.start - 2))).is_err());
    let admitted = prepare_machine(&image, MachinePreparation::new(&memory, at(code.start)))
        .map_err(|e| e.to_string())?;
    assert_eq!(admitted.entry, Some(at(code.start)));
    Ok(())
}
