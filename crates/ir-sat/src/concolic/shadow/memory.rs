//! Symbolic ROM, RAM, ordered host reads, and address concretization.
use std::collections::btree_map::Entry;

use ir_core::ast::{Access, Binding, Bits, Endian, Operand, Width};
use ir_core::provenance::Address;
use ir_eval::Machine;
use sat_smt::{Term as SmtTerm, Terms};

use super::{Shadow, bound, concrete, symbol};
use crate::concolic::solve::Source;
use crate::concolic::{OrderedRead, last_byte, normalize_addr};
use crate::word;

impl Shadow<'_> {
    pub(super) fn try_rom_read(
        &mut self,
        machine: &Machine<'_>,
        access: Access,
        binding: Binding,
        addr_term: SmtTerm,
        concrete_addr: u64,
    ) -> Result<bool, String> {
        const MAX_ROM_UNION: usize = 16;
        if self.rom_regions.is_empty() {
            return Ok(false);
        }
        let size = u32::from(access.width.bits() / 8);
        if !(1..=8).contains(&size) {
            return Ok(false);
        }
        let Some((seed_idx, seed_table)) = self
            .rom_regions
            .iter()
            .enumerate()
            .find(|(_, t)| t.contains(concrete_addr, size))
        else {
            return Ok(false);
        };
        if !self.config.ram.is_empty() || !self.ordered_read_masks.is_empty() {
            // Lowering a symbolic-address load solely through ROM tables drops RAM/MMIO
            // address alternatives, so downgrade `not_reached` to `unknown`.
            self.rom_address_class_restricted =
                self.rom_address_class_restricted.saturating_add(1);
        }
        let endian = match access.endian {
            Endian::Little => sat_smt::Endian::Little,
            Endian::Big => sat_smt::Endian::Big,
        };
        let admissible: Vec<(usize, &sat_smt::RomTable)> = self
            .rom_regions
            .iter()
            .enumerate()
            .filter(|(_, t)| t.len() as u64 >= u64::from(size))
            .collect();
        let use_union = admissible.len() <= MAX_ROM_UNION;
        let selected: Vec<(usize, &sat_smt::RomTable)> = if use_union {
            admissible
        } else {
            self.rom_table_restricted = self.rom_table_restricted.saturating_add(1);
            vec![(seed_idx, seed_table)]
        };
        let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
        let mut rom_ids = Vec::with_capacity(selected.len());
        for (idx, table) in selected {
            rom_ids.push(analysis.intern_rom(idx, table));
        }
        let sign_extend = self.config.sign_extend_addresses;
        let (in_bounds, aligned, value) = analysis
            .with_terms_mut(|t| {
                let aw = t.width(addr_term);
                if aw > 64 {
                    return None;
                }
                let addr_term = if sign_extend {
                    if aw < 32 {
                        t.zext(addr_term, 64 - aw)
                    } else {
                        let low = if aw > 32 {
                            t.extract(addr_term, 31, 0)
                        } else {
                            addr_term
                        };
                        t.sext(low, 32)
                    }
                } else {
                    addr_term
                };
                let aligned =
                    (access.align > 1).then(|| t.aligned(addr_term, u64::from(access.align)));
                if rom_ids.len() == 1 {
                    let rom_id = rom_ids[0];
                    let in_bounds = t.rom_in_bounds(rom_id, addr_term, size);
                    let value = t.rom_read(rom_id, addr_term, size, endian);
                    return Some((in_bounds, aligned, value));
                }
                // Build an exact disjunction across all disjoint admissible ROM regions.
                let mut bounds_terms = Vec::with_capacity(rom_ids.len());
                let mut value_opt = None;
                for &rom_id in rom_ids.iter().rev() {
                    let ok = t.rom_in_bounds(rom_id, addr_term, size);
                    let read = t.rom_read(rom_id, addr_term, size, endian);
                    value_opt = Some(match value_opt {
                        None => read,
                        Some(else_val) => t.ite(ok, read, else_val),
                    });
                    bounds_terms.push(ok);
                }
                let any_in_bounds = t.or(&bounds_terms);
                Some((any_in_bounds, aligned, value_opt.expect("nonempty rom_ids")))
            })
            .ok_or("ROM read address width exceeds 64 bits")?;
        analysis.push_path(in_bounds);
        if let Some(aligned) = aligned {
            analysis.push_path(aligned);
        }
        self.check_term_limit()?;
        let folded = self
            .analysis
            .as_ref()
            .expect("analysis present")
            .with_terms(|t| t.bv_value(value).cloned());
        if let Some(val) = folded {
            let expected = bound(machine, binding)?;
            if &word::bits_of(&val)? != expected {
                return Err("symbolic ROM constant differs from concrete result".into());
            }
            self.current_values_mut().remove(&binding.id);
        } else {
            self.current_values_mut().insert(binding.id, value);
        }
        Ok(true)
    }

    pub(super) fn address(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<u64, String> {
        self.concretize(machine, operand)?;
        Ok(normalize_addr(
            self.config.sign_extend_addresses,
            concrete(machine, operand)?,
        ))
    }

    pub(super) fn concretize(&mut self, machine: &Machine<'_>, operand: &Operand) -> Result<(), String> {
        if let Some(term) = symbol(self.current_values(), operand) {
            let concrete = concrete(machine, operand)?;
            let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
            let eq = analysis.with_terms_mut(|t| {
                let val = word::constant(t, concrete);
                t.eq(term, val)
            });
            analysis.push_path(eq);
            self.concretizations = self.concretizations.saturating_add(1);
            self.check_term_limit()?;
        }
        Ok(())
    }

    pub(in crate::concolic) fn concretize_address(
        &mut self,
        context: &Operand,
        target: &Operand,
        address: Address,
    ) -> Result<(), String> {
        let ctx_term = symbol(self.current_values(), context);
        let tgt_term = symbol(self.current_values(), target);
        if ctx_term.is_none() && tgt_term.is_none() {
            return Ok(());
        }
        let analysis = self.analysis.as_mut().ok_or("missing symbolic graph")?;
        let mut eqs = Vec::new();
        analysis.with_terms_mut(|t| {
            if let Some(ctx) = ctx_term {
                let w = t.width(ctx);
                let val = t.bv_u64(u64::from(address.context.0), w);
                eqs.push(t.eq(ctx, val));
            }
            if let Some(pc) = tgt_term {
                let w = t.width(pc);
                let val = t.bv_u64(address.pc, w);
                eqs.push(t.eq(pc, val));
            }
        });
        for eq in eqs {
            analysis.push_path(eq);
            self.concretizations = self.concretizations.saturating_add(1);
        }
        self.check_term_limit()?;
        Ok(())
    }

    pub(super) fn read_ordered(
        &mut self,
        address: u64,
        access: Access,
        mask: &Bits,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let next = self.ordered_reads.entry((address, access)).or_default();
        let read = OrderedRead {
            address,
            access,
            occurrence: *next,
        };
        *next += 1;
        let bits = bound(machine, binding)?;
        let supplied = match self.inputs.ordered_reads.entry(read) {
            Entry::Occupied(entry) => {
                if entry.get() != bits {
                    return Err(format!(
                        "host did not supply selected ordered read {read:?}"
                    ));
                }
                true
            }
            Entry::Vacant(entry) => {
                entry.insert(bits.clone());
                false
            }
        };
        let term = self.fresh(Source::OrderedRead { read, supplied }, bits, Some(mask))?;
        self.current_values_mut().insert(binding.id, term);
        Ok(())
    }

    pub(super) fn load(
        &mut self,
        address: u64,
        access: Access,
        binding: Binding,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        if self.expected.is_empty() {
            return Ok(());
        }
        let end = last_byte(address, access.width)?;
        let mut addresses = byte_addresses(address, end, access.endian).enumerate();
        let Some(first) = addresses.find(|(_, addr)| self.expected.contains_key(addr)) else {
            return Ok(());
        };
        let concrete = bound(machine, binding)?.clone();
        let mut byte_terms = Vec::with_capacity(usize::from(access.width.bits() / 8));
        for i in 0..first.0 {
            let obs = byte(&concrete, i);
            let term = self
                .ensure_analysis()
                .with_terms_mut(|t| t.bv_u64(u64::from(obs), 8));
            byte_terms.push(term);
        }
        for (i, addr) in std::iter::once(first).chain(addresses) {
            let observed = byte(&concrete, i);
            let term = if let Some(&expected) = self.expected.get(&addr) {
                if expected != observed {
                    return Err(format!("host RAM differs from shadow at {addr:#x}"));
                }
                if let Some(&existing) = self.bytes.get(&addr) {
                    existing
                } else {
                    let input = Bits::from_u64(Width::B8, u64::from(expected));
                    let sym = self.fresh(Source::Byte(addr), &input, None)?;
                    self.bytes.insert(addr, sym);
                    sym
                }
            } else {
                self.ensure_analysis()
                    .with_terms_mut(|t| t.bv_u64(u64::from(observed), 8))
            };
            byte_terms.push(term);
        }
        let word_term = self
            .ensure_analysis()
            .with_terms_mut(|t| concat_lsb_first(t, &byte_terms));
        self.check_term_limit()?;
        self.current_values_mut().insert(binding.id, word_term);
        Ok(())
    }

    pub(super) fn store(
        &mut self,
        address: u64,
        access: Access,
        operand: &Operand,
        machine: &Machine<'_>,
    ) -> Result<(), String> {
        let end = last_byte(address, access.width)?;
        if let Some(term) = symbol(self.current_values(), operand) {
            let concrete = concrete(machine, operand)?.clone();
            let count = (end - address) as usize + 1;
            let extracted = self
                .analysis
                .as_mut()
                .ok_or("missing symbolic graph")?
                .with_terms_mut(|t| {
                    (0..count)
                        .map(|i| {
                            let b = t.extract(term, (i * 8 + 7) as u32, (i * 8) as u32);
                            let is_const = t.bv_value(b).is_some();
                            (b, is_const)
                        })
                        .collect::<Vec<_>>()
                });
            for (i, (addr, (b, is_const))) in byte_addresses(address, end, access.endian)
                .zip(extracted)
                .enumerate()
            {
                if is_const {
                    if self.expected.remove(&addr).is_some() {
                        self.bytes.remove(&addr);
                    }
                } else {
                    self.bytes.insert(addr, b);
                    self.expected.insert(addr, byte(&concrete, i));
                }
            }
            self.check_term_limit()?;
        } else if !self.expected.is_empty() {
            for addr in address..=end {
                if self.expected.remove(&addr).is_some() {
                    self.bytes.remove(&addr);
                }
            }
        }
        Ok(())
    }
}

fn concat_lsb_first(t: &mut Terms, bytes: &[SmtTerm]) -> SmtTerm {
    let mut iter = bytes.iter().rev().copied();
    let mut acc = iter.next().expect("nonempty byte access");
    for byte in iter {
        acc = t.concat(acc, byte);
    }
    acc
}

fn byte(bits: &Bits, index: usize) -> u8 {
    match bits.as_biguint() {
        None => (bits.low_u64() >> (index * 8)) as u8,
        Some(value) => (0..8).fold(0, |acc, b| {
            acc | (u8::from(value.bit((index * 8 + b) as u64)) << b)
        }),
    }
}

fn byte_addresses(address: u64, end: u64, endian: Endian) -> impl Iterator<Item = u64> {
    let count = end - address;
    (0..=count).map(move |i| match endian {
        Endian::Little => address + i,
        Endian::Big => end - i,
    })
}
