use super::eval_elf;
use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use std::{
    fs::{self, File},
    path::{Path, PathBuf},
};

pub(super) struct TempDir(pub(super) PathBuf);

impl TempDir {
    pub(super) fn new() -> Self {
        let parent = std::env::temp_dir();
        for n in 0.. {
            let path = parent.join(format!("custom-ir-contracts-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temporary directory: {e}"),
            }
        }
        unreachable!()
    }

    pub(super) fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn path_text(path: &Path) -> &str {
    path.to_str().expect("UTF-8 path")
}

pub(super) fn symbol_index(path: &Path, image: char, names: &[&str]) -> Header {
    let index = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &image.to_string().repeat(40),
                "x86",
                "sysv",
                Default::default(),
            ),
            contracts: vec!["test index contract".into()],
        },
        functions: names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000 * (i as u64 + 1));
                fixture.edit_identity().name = (*name).into();
                fixture.edit_identity().blocks = 1;
                fixture
            })
            .collect(),
        ..Default::default()
    };
    index
        .write(File::create(path).expect("fixture file"))
        .expect("write fixture index");
    index.header
}

pub(super) fn cli_output(args: &[&str]) -> String {
    let cli = eval_elf::invoke(args);
    assert!(
        cli.status.success(),
        "{args:?}: {}",
        String::from_utf8_lossy(&cli.stderr)
    );
    String::from_utf8(cli.stdout).expect("CLI UTF-8")
}

pub(super) fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}
