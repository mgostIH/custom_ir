use ir_image::ImageBytes;
use super::loader::verified_instruction;
use super::*;

pub(super) struct Resolver<'g, 'a, 'e> {
    pub(super) guest: &'g Guest<'a, 'e>,
    pub(super) captured_code: &'g [MemoryRegion],
    pub(super) mapping_error: Option<String>,
    pub(super) functions: BTreeMap<Address, Option<ResolvedFunction>>,
    pub(super) analysis: BTreeMap<Address, Option<ResolvedFunction>>,
}

impl<'g, 'a, 'e> Resolver<'g, 'a, 'e> {
    pub(super) fn new(guest: &'g Guest<'a, 'e>, captured_code: &'g [MemoryRegion]) -> Self {
        Self { guest, captured_code, mapping_error: None, functions: BTreeMap::new(), analysis: BTreeMap::new() }
    }

    pub(super) fn lift_count(&self) -> usize {
        self.functions.len() + self.analysis.len()
    }

    pub(super) fn analysis_body(&mut self, entry: Address) -> Option<ResolvedFunction> {
        use ir_analysis::discover::{DiagnosticKind, Limits, Tails, discover_scoped};
        use std::sync::Arc;
        if let Some(body) = self.analysis.get(&entry) {
            return body.clone();
        }
        if self.lift_count() >= MAX_FUNCTIONS {
            return None;
        }
        let readonly = concrete_readonly(self.guest.image);
        let limits = Limits { max_functions: 1, ..Limits::default() };
        let mut native_calls = BTreeMap::new();
        let body = discover_scoped(
            &[entry],
            self.guest.abi,
            &readonly,
            limits,
            |root, at| {
                // This reservation is for one body, not speculative callee probes.
                if root != entry {
                    return Ok(None);
                }
                let unit = match self.guest.image.bytes() {
                    ImageBytes::Elf(image) => image.decode(at, None, self.guest.lifter),
                    ImageBytes::Pe(image) => image.decode(at, None, self.guest.lifter),
                    ImageBytes::Gba { .. } | ImageBytes::N64(_) => self.guest.decode_machine(root, at),
                }?;
                if unit.as_ref().is_some_and(|unit| !verified_instruction(self.guest.image, at, unit)) {
                    return Ok(None);
                }
                if let Some(unit) = &unit
                    && let Some((block, _)) = unit.exits.call_site()
                    && let Some(bundle) = unit.provenance.get(&IrSite::Term(block))
                    && let Some(point) = bundle.last()
                    && let Some(end) = at.pc.checked_add(unit.len as u64)
                    && point.address.context == at.context
                    && (at.pc..end).contains(&point.address.pc)
                {
                    native_calls.insert(point.address, Arc::clone(bundle));
                }
                Ok(unit)
            },
            None,
            Tails::REFUSED,
        )
        .ok()
        .and_then(|found| {
            if found.graph.diagnostics.iter().any(|d| {
                d.function == entry
                    && !matches!(
                        d.kind,
                        DiagnosticKind::MachineReturn
                            | DiagnosticKind::FunctionLimit
                            | DiagnosticKind::MxcsrControlGuard
                    )
            }) {
                return None;
            }
            let body = found.bodies.get(&entry)?;
            let function = body.verified().shared_function();
            let provenance = body.shared_provenance();
            if function.blocks.iter().enumerate().any(|(id, block)| {
                matches!(block.term, Term::Call { .. })
                    && (ir_analysis::extract::destination(&block.term).is_none()
                        || !provenance.get(&IrSite::Term(BlockId(id as u32))).is_some_and(|bundle| {
                            bundle.last().is_some_and(|point| native_calls.get(&point.address) == Some(bundle))
                        }))
            }) {
                return None;
            }
            Some(ResolvedFunction { function, provenance })
        });
        self.analysis.insert(entry, body.clone());
        body
    }
}

impl CalleeResolver for Resolver<'_, '_, '_> {
    fn resolve(&mut self, entry: Address) -> Result<Option<ResolvedFunction>, String> {
        if let Some(body) = self.functions.get(&entry) {
            return Ok(body.clone());
        }
        if self.lift_count() >= MAX_FUNCTIONS {
            return Ok(None);
        }
        // Do not fold memory: the sandbox must check every access against its own mappings.
        let resolved = eval_lift::body(entry, self.guest.abi.pointer_width, self.guest.x86(), |at| {
            let unit = guard_loader_bytes(
                self.guest.image,
                at,
                || self.guest.decode(entry, at),
                |bundle, len| Ok(Some(unverified_instruction(bundle, len))),
            )?;
            if !self.captured_code.is_empty()
                && let (ImageBytes::N64(image), Some(unit)) = (self.guest.image.bytes(), &unit)
            {
                let bytes = image.payload_slice(at.pc..at.pc + unit.len as u64).expect("decoded boot instruction");
                // Sandbox resolver failures normally become runtime verdicts.
                // An invalid input mapping is instead a command error.
                check_captured_code(self.captured_code, at.pc, bytes, "N64 ")
                    .inspect_err(|error| self.mapping_error = Some(error.clone()))?;
            }
            Ok(unit)
        })?;
        self.functions.insert(entry, resolved.clone());
        Ok(resolved)
    }
}
