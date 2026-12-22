use super::*;
use ir_index::{Header, ImagePlacement, Index, SemanticContract};
use serde_json::json;
use std::fs;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("ir-workspace-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("{error}"),
            }
        }
    }
}
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn cartridge() -> AdmittedImage {
    ir_image::admit_cartridge(vec![0; 512], None, Default::default(), Default::default()).expect("cartridge")
}

#[test]
fn query_generation_pins_inputs_without_opening_the_proof_store() -> Result<(), String> {
    let dir = Scratch::new();
    let image = cartridge();
    let path = dir.0.join("source.index");
    let manifest = dir.0.join("manifest.json");
    let placement = ImagePlacement::Cartridge { load_base: gba_image::ROM };
    let contract = SemanticContract::new(image.digest(), "gba", "aapcs", placement);
    Index { header: Header { semantic_contract: contract, ..Default::default() }, ..Default::default() }
        .write(fs::File::create(&path).expect("index path"))?;
    fs::write(&manifest, json!({"version":1,"sha1":image.digest(),"isa":"gba","abi":"aapcs",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"missing"}}).to_string()).expect("project");
    let input = Some(Package::Project(&dir.0));
    let proof = OpenOptions { capabilities: Capabilities::default().with(Capability::Proof), input, ..Default::default() };
    let error = WorkspaceGeneration::open(Some(&image), None, proof, |_, _| ()).expect_err("proof requires its package");
    assert!(error.to_string().contains("missing"), "{error}");
    let query = OpenOptions { capabilities: Capabilities::default().with(Capability::QueryOnly), input,
        index: Some(WorkspaceSession::open(&path)?), ..Default::default() };
    let id = WorkspaceGeneration::open(Some(image), None, query, |generation, sessions| {
        let id = generation.id();
        fs::remove_file(&manifest).expect("remove project");
        fs::remove_file(&path).expect("remove archive");
        let project = generation.project().expect("pinned project");
        assert!(project.manifest.receipt_package.is_some());
        assert!(project.receipt_package.is_none() && sessions.receipts.is_none());
        let mut index = sessions.index.expect("pinned index");
        assert_eq!(index.header().semantic_contract.sha1, generation.image().expect("pinned image").digest());
        let mut stats = Vec::new();
        index.query("--stats", None, &mut stats).expect("query after unlink");
        assert!(String::from_utf8_lossy(&stats).contains(&project.manifest.sha1));
        assert_eq!(generation.id(), id);
        id
    }).map_err(|e| e.to_string())?;
    let next = WorkspaceGeneration::open(Some(cartridge()), None, OpenOptions::default(), |generation, _| generation.id())
        .map_err(|e| e.to_string())?;
    assert!(next > id);
    Ok(())
}

#[test]
fn writable_overlay_is_not_a_project_or_premise_editor() {
    let dir = Scratch::new();
    let path = dir.0.join("overlay.json");
    let caps = Capabilities::default().with(Capability::Presentation);
    assert!(!caps.permits(Mutation::Overlay));
    let caps = caps.with(Capability::WritableOverlay).with(Capability::Proof);
    assert!(caps.permits(Mutation::Overlay));
    assert!(!caps.permits(Mutation::SemanticProject));
    assert!(!caps.permits(Mutation::FormalPremise));
    let open = || OpenOptions { capabilities: caps, overlay: Some(&path), ..Default::default() };
    WorkspaceGeneration::open(Some(cartridge()), None, open(), |generation, sessions| {
        assert_eq!(sessions.overlay_output.as_deref(), Some(path.as_path()));
        let sidecar = sessions.overlay.expect("new overlay");
        assert_eq!(sidecar.image_sha1, generation.image().expect("image").digest());
        assert_eq!(sidecar.image_base, Some(0));
    }).expect("writable presentation");
    Overlay::new(&"a".repeat(40)).expect("other image").write_atomic(&path).expect("overlay");
    let image = cartridge();
    let display = presentation_overlay(Some(Identity::image(&image)), Some(&path), None, true).expect("explicit display");
    assert_eq!(display.expect("import").image_sha1, "a".repeat(40));
    let rejected = WorkspaceGeneration::open(Some(image), None, open(), |_, _| ()).expect_err("cannot publish foreign overlay");
    assert!(rejected.to_string().contains("image_sha1 mismatch"));
}

#[test]
fn raw_source_and_query_capabilities_cannot_override_the_image() {
    let options = OpenOptions { capabilities: Capabilities::default().with(Capability::Proof), ..Default::default() };
    let error = WorkspaceGeneration::open(Some(cartridge()), Some(vec![1; 512]), options, |_, _| ()).expect_err("wrong raw bytes");
    assert!(error.to_string().contains("SHA-1"));
    let options = OpenOptions { capabilities: Capabilities::default().with(Capability::QueryOnly).with(Capability::Proof), ..Default::default() };
    let error = WorkspaceGeneration::open(Some(cartridge()), None, options, |_, _| ()).expect_err("contradictory access");
    assert!(error.to_string().contains("query-only"));
}

#[test]
fn overlay_hypothesis_statuses_never_become_authority() {
    use ir_index::overlay::HypothesisStatus::*;
    for status in [ProvedReceipt, DeclaredContract, Hypothesis, Refuted] {
        assert!(reject_overlay_hypothesis_authority(status).is_err(), "{status:?}");
    }
    let err = reject_overlay_hypothesis_authority(ProvedReceipt).expect_err("proved-receipt rejected");
    assert!(err.contains("proved-receipt") && err.contains("never checked proof authority"), "{err}");
    let err = reject_overlay_hypothesis_authority(DeclaredContract).expect_err("declared-contract rejected");
    assert!(err.contains("declared-contract") && err.contains("never admitted declaration authority"), "{err}");
}
