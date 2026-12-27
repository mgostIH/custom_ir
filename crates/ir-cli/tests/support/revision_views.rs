use std::fs;
use std::process::Command;

use super::fixtures::TempDir;
use ir_image::{PatchEdit, PatchSet};
use ir_sdk::{Elf64, LiftDiscipline, Program, X86Reg, inspect::SliceDirection};
use object::{Object, ObjectSymbol};
fn build_elf(path: &std::path::Path) -> (Vec<u8>, u64, u64) {
    let src = path.with_extension("c");
    fs::write(
        &src,
        "__attribute__((noinline)) int answer(void) { return 41; }\n\
         int main(void) { return answer() - 41; }\n",
    )
    .expect("write src");
    let st = Command::new("/usr/bin/cc")
        .args(["-no-pie", "-O0", "-g0"])
        .arg(&src)
        .arg("-o")
        .arg(path)
        .status()
        .expect("cc");
    assert!(st.success(), "cc failed");
    let bytes = fs::read(path).expect("read elf");
    let parsed = object::File::parse(&*bytes).expect("parse elf");
    let sym = parsed
        .symbols()
        .find(|s| s.name() == Ok("answer"))
        .expect("answer symbol");
    let va = sym.address();
    let sz = sym.size().max(16) as usize;
    let exe = ir_image::elf::Executable::load(&bytes, None).expect("load elf");
    let off = exe
        .mappings()
        .iter()
        .find_map(|m| {
            let s = m.guest.pc;
            let e = s + m.len;
            (va >= s && va + sz as u64 <= e).then(|| (m.file_offset + (va - s)) as usize)
        })
        .expect("answer file offset");
    let rel = bytes[off..off + sz]
        .windows(5)
        .position(|w| w == [0xb8, 0x29, 0x00, 0x00, 0x00])
        .expect("mov $0x29, %eax");
    (bytes, va + rel as u64, va)
}

#[test]
fn revision_observations_and_identity_use_the_changed_code() {
    let dir = TempDir::new();
    let elf = dir.join("patch.elf");
    let (bytes, at, entry) = build_elf(&elf);
    let base = Program::<Elf64>::open_elf(&elf).expect("revision views fixture");
    let change = PatchEdit::new(at, vec![0xb8, 41, 0, 0, 0], vec![0xb8, 42, 0, 0, 0], None)
        .expect("revision views fixture");
    let patch = PatchSet::from_edits(vec![change.clone()]).expect("revision views fixture");
    let overlap = PatchEdit::new(at + 1, vec![41], vec![43], None).expect("revision views fixture");
    assert!(PatchSet::from_edits(vec![change.clone(), overlap]).is_err());
    let mismatch =
        PatchEdit::new(at + 1, vec![40], vec![43], None).expect("revision views fixture");
    assert!(
        base.apply_patch(PatchSet::from_edits(vec![mismatch]).expect("revision views fixture"))
            .is_err()
    );
    let revision = base
        .apply_patch(patch.clone())
        .expect("revision views fixture");
    let old = base.function(entry).expect("revision views fixture");
    let updated = revision.function(entry).expect("revision views fixture");
    let result = updated.eval().run().expect("revision views fixture");
    assert_eq!(
        result
            .register(X86Reg::RAX)
            .expect("revision views fixture")
            .low_u64(),
        42
    );
    let lifted = updated
        .lift(LiftDiscipline::Numeric)
        .expect("revision views fixture");
    assert!(
        lifted
            .pseudo_listing(Default::default())
            .expect("revision views fixture")
            .text
            .contains("0x2a")
    );
    assert!(
        lifted
            .cfg_summary()
            .expect("revision views fixture")
            .block_count
            > 0
    );
    // Machine returns are indirect transfers, not supplied-IR Return terminators.
    let slice = lifted
        .slice(SliceDirection::Backward, "site:bb0:term")
        .expect("patched exit");
    assert!(
        slice.sites.iter().any(|site| site == "bb0:term"),
        "{slice:?}"
    );
    assert!(matches!(
        old.compare(updated)
            .observe_callee_saved_gprs()
            .run()
            .expect("revision views fixture")
            .verdict(),
        ir_sdk::compare::CompareVerdict::Divergent(_)
    ));
    let tail = base
        .read_bytes_at(at + 5, ir_sdk::ByteLen(1))
        .expect("revision views fixture");
    let original = u8::from_str_radix(&tail.hex, 16).expect("revision views fixture");
    let other = PatchEdit::new(at + 5, vec![original], vec![original ^ 1], None)
        .expect("revision views fixture");
    let composed = PatchSet::from_edits(vec![change, other]).expect("revision views fixture");
    let diff = ir_workbench::workspace::patches::diff_patch_sets(&patch, &composed);
    assert_eq!(diff.len(), 1);
    assert_ne!(
        base.apply_patch(composed)
            .expect("revision views fixture")
            .revision_id(),
        revision.revision_id()
    );
    assert_eq!(fs::read(&elf).expect("revision views fixture"), bytes);
}
