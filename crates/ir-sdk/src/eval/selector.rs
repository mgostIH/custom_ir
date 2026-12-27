//! Pure selection: a qualified coordinate never falls back to substring matching.
use super::Guest;
use crate::inspect as executable;
use ir_core::provenance::Address;
use ir_image::ImageBytes;
use ir_index::WorkspaceSession;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Copy, Clone)]
pub enum Selector<'a> {
    Address(u64),
    Name(&'a str),
}
impl Guest<'_, '_> {
    /// Unqualified, even GBA stop addresses inherit the entry's instruction set.
    /// A tagged address or explicit context keeps its own interpretation.
    pub fn stop_address(
        &self,
        entry: ir_core::provenance::Address,
        pc: ir_index::overlay::PcSelector,
    ) -> Result<ir_core::provenance::Address, String> {
        let raw = if matches!(self.image.bytes(), ir_image::ImageBytes::Gba { .. })
            && pc.context.is_none()
            && entry.context == arch_common::registers::gba::THUMB
        {
            pc.pc | 1
        } else {
            pc.pc
        };
        self.code_pc(raw, pc.context)
    }

    pub fn select_with_names(
        &self,
        value: Selector<'_>,
        index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>,
        overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<ir_index::GuestCodePc, String> {
        if let Some(i) = index.as_deref() {
            crate::index::check_index_binding(self.image, i.header())
                .map_err(|error| error.to_string())?;
        }
        let at = self.lookup(value, index, project, overlay)?;
        ir_index::GuestCodePc::resolve(
            self.abi,
            ir_index::overlay::PcSelector {
                pc: at.pc,
                context: Some(at.context.0),
            },
        )
    }

    fn lookup(
        &self,
        value: Selector<'_>,
        index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>,
        overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<Address, String> {
        let text = match value {
            Selector::Address(raw) => return self.select_pc((raw, None), index),
            Selector::Name(text) => text,
        };
        executable::validate_selector(text).map_err(|e| e.to_string())?;
        let symbols = presentation_symbols(index.as_deref(), project, overlay)?;
        let image_matches = |query, coord| self.symbol_matches(query, coord, &symbols);
        if let Some((_, suffix)) = text.rsplit_once('@')
            && !ir_index::overlay::PcSelector::explicit_coordinate(suffix)
        {
            let mut exact = image_matches(text, None);
            exact.retain(|_, names| names.contains(text));
            match exact.len() {
                1 => return Ok(*exact.keys().next().expect("one candidate")),
                0 => (),
                _ => {
                    return Err(format!(
                        "ambiguous function {text:?}: {:?}; use PC/context",
                        exact.keys().take(12).collect::<Vec<_>>()
                    ));
                }
            }
        }
        let mut wanted = text;
        let mut coordinate = None;
        let mut bare_coordinate = None;
        if let Some(pc) = ir_index::overlay::PcSelector::function(text)? {
            let Some((prefix, suffix)) = text.rsplit_once('@') else {
                return self.select_pc((pc.pc, pc.context), index);
            };
            let normalized = ir_index::GuestSite::resolve(self.abi, pc)?.selector();
            if ir_index::overlay::PcSelector::explicit_coordinate(suffix) {
                wanted = prefix;
                coordinate = Some(normalized);
            } else {
                bare_coordinate = Some((prefix, normalized));
            }
        }
        if coordinate.is_some()
            || bare_coordinate.is_some()
            || index.is_some()
            || project.is_some()
            || overlay.is_some()
        {
            let matches = if let Some((prefix, coord)) = bare_coordinate {
                image_matches(prefix, Some(coord))
            } else {
                image_matches(wanted, coordinate)
            };
            match matches.len() {
                1 => return Ok(*matches.keys().next().expect("one candidate")),
                0 => (),
                _ => {
                    return Err(format!(
                        "ambiguous function {text:?}: {:?}; use PC/context",
                        matches.keys().take(12).collect::<Vec<_>>()
                    ));
                }
            }
            if text.contains('@')
                && let Some(index) = index
            {
                return index.select_entry(text, overlay).map(Into::into);
            }
            if coordinate.is_some() || bare_coordinate.is_some() {
                return Err(format!("no matching function at {text:?}"));
            }
        }
        self.symbol(text)
            .or_else(|error| match ir_index::overlay::PcSelector::parse(text) {
                Some(pc) => self.code_pc(pc.pc, pc.context),
                None => Err(error),
            })
    }

    fn symbol_matches<'b>(
        &'b self,
        query: &str,
        coord: Option<ir_index::overlay::PcSelector>,
        symbols: &[(&'b str, Address)],
    ) -> BTreeMap<Address, BTreeSet<&'b str>> {
        let symbols = symbols.iter().copied();
        match self.image.bytes() {
            ImageBytes::Pe(image) => executable::symbol_matches(
                query,
                coord,
                symbols.chain(executable::pe_symbols(image)),
            ),
            ImageBytes::Elf(image) => executable::symbol_matches(
                query,
                coord,
                symbols.chain(executable::elf_symbols(image)),
            ),
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                let patched_syms = (self.cartridge.is_none()
                    && self.image.is_patched()
                    && self.image.identity().matched_symbols())
                .then(|| {
                    self.image
                        .symbols()
                        .functions()
                        .iter()
                        .map(|(&addr, (name, _))| (name.as_str(), addr))
                });
                executable::symbol_matches(
                    query,
                    coord,
                    symbols
                        .chain(self.cartridge.iter().flat_map(|c| c.executable_symbols()))
                        .chain(patched_syms.into_iter().flatten()),
                )
            }
        }
    }

    fn select_pc(
        &self,
        (pc, context): (u64, Option<u32>),
        index: Option<&mut WorkspaceSession>,
    ) -> Result<Address, String> {
        if context.is_none() && matches!(self.image.bytes(), ImageBytes::Gba { .. }) {
            ir_index::GuestSite::resolve(self.abi, ir_index::overlay::PcSelector { pc, context })?;
            if let Some(cartridge) = &self.cartridge {
                let selected = cartridge.select(&[], &[pc], None)?;
                return selected
                    .roots
                    .first()
                    .copied()
                    .ok_or_else(|| "no executable cartridge entry".into());
            }
            if self.image.is_patched() && self.image.identity().matched_symbols() {
                let ctx = if pc & 1 != 0 {
                    arch_common::registers::gba::THUMB
                } else {
                    let mut found = BTreeSet::new();
                    for r in self.image.executable().ranges() {
                        if (r.start..r.end).contains(&pc) {
                            found.insert(r.context);
                        }
                    }
                    if found.len() != 1 {
                        return Err(format!(
                            "patched GBA entry {pc:#x} requires explicit ARM/Thumb context ({} matching ranges)",
                            found.len()
                        ));
                    }
                    ir_core::ast::ContextId(*found.iter().next().expect("one range"))
                };
                let norm = if ctx == arch_common::registers::gba::THUMB {
                    pc & !1
                } else {
                    pc
                };
                return self
                    .image
                    .target()
                    .pc(ctx, norm)
                    .map(|p| p.address())
                    .map_err(|e| e.to_string());
            }
            if pc & 1 == 0
                && let Some(index) = index
            {
                match index.select_entry(&format!("{pc:#x}"), None) {
                    Ok(entry) => return Ok(entry.into()),
                    Err(error) if !error.starts_with("no indexed function or target matching") => {
                        return Err(error);
                    }
                    Err(_) => (),
                }
            }
        }
        self.code_pc(pc, context)
    }
}
fn presentation_symbols<'a>(
    index: Option<&'a WorkspaceSession>,
    project: Option<&'a ir_analysis::project::Project>,
    overlay: Option<&'a ir_index::overlay::Overlay>,
) -> Result<Vec<(&'a str, Address)>, String> {
    Ok(index
        .map(WorkspaceSession::presentation_symbols)
        .transpose()?
        .into_iter()
        .flatten()
        .map(|(name, pc)| (name, pc.into()))
        .chain(
            project
                .into_iter()
                .flat_map(|p| p.entries.iter().map(|(&at, name)| (name.as_str(), at))),
        )
        .chain(overlay.into_iter().flat_map(|o| {
            o.functions.iter().filter_map(|(key, note)| {
                Some((note.name_str()?, ir_index::overlay::parse_pc(key)?.into()))
            })
        }))
        .collect())
}
