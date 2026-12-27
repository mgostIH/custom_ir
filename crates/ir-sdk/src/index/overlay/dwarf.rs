//! Overlay proposals over neutral `ir_image::dwarf::decode`. Applies
//! placement-base policy and merges debug notes without overwriting manual hints.
#[cfg(test)]
use std::collections::BTreeMap;

use ir_analysis::Pc;
#[cfg(test)]
use ir_index::overlay::{FunctionNote, Overlay};
use ir_index::overlay::{OverlayProvenance, Stamped, StructDef, StructField, pc_key};

pub(super) const MAX_ELF_BYTES: usize = 256 << 20;
type Result<T, E = String> = std::result::Result<T, E>;

pub(super) fn propose(
    bytes: &[u8],
    explicit_base: Option<u64>,
) -> Result<(u64, Vec<ir_workbench::workspace::tx::EditOp>)> {
    use ir_workbench::workspace::tx::EditOp;
    if bytes.len() > MAX_ELF_BYTES {
        return Err("DWARF input exceeds 256 MiB".into());
    }
    let notes = ir_image::dwarf::decode(bytes)?;
    if explicit_base.is_some() && !notes.pie {
        return Err("--base requires a position-independent ELF".into());
    }
    let base = explicit_base.unwrap_or(if notes.pie && notes.is_x86_64 {
        ir_image::elf::DEFAULT_PIE_BASE
    } else {
        0
    });
    if !base.is_multiple_of(4096)
        || notes.is_x86_64 && !arch_common::registers::x86::canonical(base)
    {
        return Err(format!(
            "DWARF load base {base:#x} is not a canonical page address; use a 4096-byte aligned --base"
        ));
    }
    let mut ops = vec![EditOp::SetImageBase { base }];
    for (name, def) in notes.structs {
        let def = StructDef {
            size: def
                .size
                .map(|v| Stamped::new(v, OverlayProvenance::DebugInfo)),
            fields: def
                .fields
                .into_iter()
                .map(|f| StructField {
                    offset: f.offset,
                    width: f.width,
                    name: f.name,
                    type_hint: f.type_hint,
                    enum_ref: None,
                    comment: None,
                    provenance: OverlayProvenance::DebugInfo,
                })
                .collect(),
        };
        ops.push(EditOp::SetStruct { name, def });
    }
    for (raw_pc, imported) in notes.functions {
        let pc = raw_pc
            .checked_add(base)
            .ok_or("DWARF low PC relocation overflow")?;
        ops.push(EditOp::SetFunction {
            key: pc_key(Pc(0, pc)).to_string(),
            name: imported
                .name
                .map(|v| Stamped::new(v, OverlayProvenance::DebugInfo)),
            comment: None,
            return_hint: None,
            param_names: imported
                .param_names
                .into_iter()
                .map(|(k, v)| (k, Stamped::new(v, OverlayProvenance::DebugInfo)))
                .collect(),
            param_types: imported
                .param_types
                .into_iter()
                .map(|(k, v)| (k, Stamped::new(v, OverlayProvenance::DebugInfo)))
                .collect(),
            locals: Vec::new(),
        });
    }
    Ok((base, ops))
}

#[cfg(test)]
fn import(bytes: &[u8], overlay: &mut Overlay, explicit_base: Option<u64>) -> Result<()> {
    use ir_workbench::workspace::tx::{self, ConflictPolicy, EditOp};
    use std::{
        fs,
        sync::atomic::{AtomicU64, Ordering},
    };
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let (base, ops) = propose(bytes, explicit_base)?;
    overlay.check_base(Some(base))?;
    for op in &ops {
        if let EditOp::SetStruct { name, def } = op
            && let Some(prior) = overlay.structs.get(name)
            && (prior.size.as_ref().map(|s| s.value) != def.size.as_ref().map(|s| s.value)
                || prior.fields.len() != def.fields.len()
                || prior.fields.iter().zip(&def.fields).any(|(a, b)| {
                    (a.offset, a.width, &a.name, &a.type_hint)
                        != (b.offset, b.width, &b.name, &b.type_hint)
                }))
        {
            return Err(format!("conflicting DWARF layouts for {name:?}"));
        }
    }
    let dir = std::env::temp_dir().join(format!(
        "ir-sdk-dwarf-{}-{}",
        std::process::id(),
        SERIAL.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let path = dir.join("overlay.json");
    let result = (|| {
        overlay.clone().write_atomic(&path)?;
        let (_, next, _) = tx::commit_returning_state(
            &path,
            &overlay.image_sha1,
            None,
            None,
            ConflictPolicy::Merge,
            &ops,
        )?;
        *overlay = next.ok_or("missing merged overlay")?;
        Ok(())
    })();
    let _ = fs::remove_dir_all(dir);
    result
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
        1, 0x11, 1, 0, 0, 2, 0x2e, 1, 3, 0x0e, 0x11, 1, 0, 0, 3, 5, 0, 3, 0x0e, 0x02, 0x18, 0, 0,
        4, 0x13, 1, 3, 0x0e, 0x0b, 0x0b, 0, 0, 5, 0x0d, 0, 3, 0x0e, 0x38, 0x0b, 0x49, 0x13, 0, 0,
        6, 0x24, 0, 3, 0x0e, 0x0b, 0x0b, 0, 0, 7, 5, 0, 3, 0x0e, 0x49, 0x13, 0x02, 0x18, 0, 0, 8,
        0x0f, 0, 0x49, 0x13, 0, 0, 9, 0x24, 0, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0, 0,
    ];
    const STRINGS: &[u8] = b"sample\0arg\0Example\0word\0uint32_t\0";

    fn unit(version: u16) -> Vec<u8> {
        let mut info = vec![0; 4];
        info.extend_from_slice(&version.to_le_bytes());
        if version == 5 {
            info.extend_from_slice(&[1, 8, 0, 0, 0, 0]);
        } else {
            info.extend_from_slice(&[0, 0, 0, 0, 8]);
        }
        info.extend_from_slice(&[1, 2, 0, 0, 0, 0]);
        info.extend_from_slice(&0x401020u64.to_le_bytes());
        info.extend_from_slice(&[
            3, 7, 0, 0, 0, 1, 0x55, 0, 4, 11, 0, 0, 0, 8, 5, 19, 0, 0, 0, 4,
        ]);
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
            let bytes = elf(&[
                (".debug_info", &unit(version)),
                (".debug_abbrev", ABBREV),
                (".debug_str", STRINGS),
            ]);
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            import(&bytes, &mut overlay, None).expect("DWARF import");
            overlay.canonicalize().expect("validate imported data");
            let function = overlay.function(Pc(0, 0x401020)).expect("low PC function");
            assert_eq!(function.name_str(), Some("sample"));
            assert_eq!(function.param_names["rdi"].value, "arg");
            let def = &overlay.structs["Example"];
            assert_eq!(
                def.size.as_ref().map(|s| s.provenance),
                Some(OverlayProvenance::DebugInfo)
            );
            assert_eq!(def.fields[0].provenance, OverlayProvenance::DebugInfo);
            assert_eq!(
                (
                    def.size.as_ref().map(|s| s.value),
                    def.fields[0].offset,
                    def.fields[0].width
                ),
                (Some(8), 4, 32)
            );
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
            } else {
                None
            };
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
            if let Some(at) = fp_ref {
                patch(&mut info, at, fp as u64, 4);
            }
            patch(&mut info, ptr_ref, pointer as u64, 4);
            patch(&mut info, struct_ref, structure as u64, 4);
            elf(&[
                (".debug_info", &info),
                (".debug_abbrev", ABBREV),
                (".debug_str", STRINGS),
            ])
        };
        let entry = Pc(0, 0x401020);
        for (fp, location, binds_pointer) in [
            (true, &[0x55][..], true),
            (true, &[][..], false),
            (false, &[][..], true),
        ] {
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            import(&image(fp, location), &mut overlay, None).expect("DWARF import");
            let note = overlay.function(entry).expect("function");
            assert_eq!(
                note.param_names.get("xmm0").map(|s| s.value.as_str()),
                fp.then_some("arg")
            );
            assert_eq!(
                note.param_types.get("rdi").map(|s| s.value.as_str()),
                binds_pointer.then_some("Example")
            );
            assert!(!note.param_types.contains_key("rsi"));
        }
        let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
        overlay.functions.insert(
            pc_key(entry).to_string(),
            FunctionNote {
                name: Some(Stamped::new(
                    "reviewed_function".into(),
                    OverlayProvenance::Analyst,
                )),
                comment: Some(Stamped::new(
                    "analysis note".into(),
                    OverlayProvenance::Analyst,
                )),
                param_names: BTreeMap::from([(
                    "rdi".into(),
                    Stamped::new("custom_arg".into(), OverlayProvenance::Analyst),
                )]),
                param_types: BTreeMap::from([(
                    "rdi".into(),
                    Stamped::new("Manual".into(), OverlayProvenance::Analyst),
                )]),
                ..Default::default()
            },
        );
        import(&image(true, &[0x55]), &mut overlay, None).expect("merge debug info");
        let note = overlay.function(entry).expect("function");
        assert_eq!(note.name_str(), Some("reviewed_function"));
        assert_eq!(note.comment_str(), Some("analysis note"));
        assert_eq!(
            note.name.as_ref().map(|s| s.provenance),
            Some(OverlayProvenance::Analyst)
        );
        assert_eq!(note.param_names["rdi"].value, "custom_arg");
        assert_eq!(
            note.param_names["rdi"].provenance,
            OverlayProvenance::Analyst
        );
        assert_eq!(note.param_types["rdi"].value, "Manual");
        assert_eq!(note.param_names["xmm0"].value, "arg");
        assert_eq!(
            note.param_names["xmm0"].provenance,
            OverlayProvenance::DebugInfo
        );
    }

    #[test]
    fn malformed_dwarf_does_not_publish_partial_data() {
        let info = unit(5);
        for (info, abbrev, strings) in [
            (&info[..info.len() - 1], ABBREV, STRINGS),
            (&info, &ABBREV[..ABBREV.len() - 1], STRINGS),
            (&info, ABBREV, &STRINGS[..8]),
        ] {
            let bytes = elf(&[
                (".debug_info", info),
                (".debug_abbrev", abbrev),
                (".debug_str", strings),
            ]);
            let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
            let previous = overlay.clone();
            assert!(import(&bytes, &mut overlay, None).is_err());
            assert_eq!(overlay, previous);
        }
    }

    #[test]
    fn placement_and_conflicting_layouts_fail_closed() {
        let info = unit(5);
        let mut image = elf(&[
            (".debug_info", &info),
            (".debug_abbrev", ABBREV),
            (".debug_str", STRINGS),
        ]);
        patch(&mut image, 16, 3, 2);
        let mut overlay = Overlay::new(&"a".repeat(40)).expect("digest");
        import(&image, &mut overlay, Some(0x1000)).expect("placed ELF");
        assert!(overlay.function(Pc(0, 0x402020)).is_some());
        assert!(import(&image, &mut overlay, Some(0x2000)).is_err());
        overlay
            .structs
            .get_mut("Example")
            .expect("imported struct")
            .fields[0]
            .comment = Some("reviewed".into());
        import(&image, &mut overlay, Some(0x1000)).expect("same geometry");
        assert_eq!(
            overlay.structs["Example"].fields[0].comment.as_deref(),
            Some("reviewed")
        );
        overlay
            .structs
            .get_mut("Example")
            .expect("imported struct")
            .size = Some(Stamped::new(16, OverlayProvenance::Analyst));
        let previous = overlay.clone();
        assert!(
            import(&image, &mut overlay, Some(0x1000))
                .expect_err("conflicting layouts")
                .contains("conflicting")
        );
        assert_eq!(overlay, previous);
    }
}
