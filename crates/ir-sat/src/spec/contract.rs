use std::collections::{BTreeMap, BTreeSet};

use ir_core::{ast::{Op, RegId}, verify::verify};

use super::*;

impl Bus {
    /// Address of the first physical byte in this explicitly supplied memory model.
    /// `align` constrains the original CPU address; a checked aligned-analysis
    /// lift cannot establish its precondition by rounding the address down first.
    pub fn physical(self, address: u64, access: Access) -> Result<u64, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(format!("unsupported memory access {access:?}"));
        }
        if !address.is_multiple_of(u64::from(access.align)) {
            return Err(format!("alignment precondition failed at {address:#x}: {access:?}"));
        }
        match self {
            Self::Flat => Ok(address),
            Self::Gba => {
                let size = access.width.bits() / 8;
                if access.endian != Endian::Little || !matches!(size, 1 | 2 | 4)
                    || !(access.align == 1 || access.align == size) {
                    return Err(format!("unsupported GBA bus access: {access:?}"));
                }
                Ok(address & !u64::from(size - 1))
            }
        }
    }
}

impl Contract {
    /// Look up a nonempty raw byte range, requiring it to fit entirely in one
    /// declared region. The index is also its index in `Case::memory`.
    pub fn locate(&self, address: u64, len: usize) -> Option<(usize, usize)> {
        if len == 0 { return None }
        self.regions.iter().enumerate().find_map(|(i, r)| {
            let off = usize::try_from(address.checked_sub(r.base)?).ok()?;
            (off <= r.bytes.len().checked_sub(len)?).then_some((i, off))
        })
    }

    fn memory_word(&self, slot: MemoryWord) -> Result<Width, String> {
        let n = usize::from(slot.width.bits() / 8);
        if slot.width.bits().is_multiple_of(8)
            && let Some((i, _)) = self.locate(slot.address, n)
            && self.regions[i].kind != RegionKind::MmioWrite {
            return Ok(slot.width);
        }
        Err(format!("interface memory word {slot:?} is not a readable mapped byte range"))
    }

    fn input_width(&self, source: &Source) -> Result<Width, String> {
        match source {
            Source::Constant(bits) => Ok(bits.width()),
            Source::Register(r) => self.registers.get(r).map(WordInit::width)
                .ok_or_else(|| format!("undeclared entry register {}", r.0)),
            Source::Memory(slot) => self.memory_word(*slot),
        }
    }

    fn side(&self, f: &Function, params: &[Source]) -> Result<BTreeMap<RegId, Width>, String> {
        verify(f)?;
        if params.len() != f.params.len() { return Err(format!("{}: incorrect interface parameter count", f.name)) }
        for (binding, param) in f.params.iter().zip(params) {
            if self.input_width(param)? != binding.width {
                return Err(format!("{}: parameter {} has incompatible interface width", f.name, binding.id.0));
            }
        }
        let mut widths: BTreeMap<_,_> = self.registers.iter().map(|(&r, init)| (r, init.width())).collect();
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, w) | Op::WriteReg(r, w) = inst.op
                && widths.insert(r, w).is_some_and(|prev| prev != w) {
                return Err(format!("{}: inconsistent width of register {}", f.name, r.0));
            }
        }
        Ok(widths)
    }

    fn output_width(&self, place: Output, f: &Function, registers: &BTreeMap<RegId, Width>, exit: BinaryExit) -> Result<Width, String> {
        match place {
            Output::Return(n) => {
                if exit != BinaryExit::Return { return Err("indirect machine return has no explicit SSA results".into()) }
                f.returns.get(n).copied().ok_or_else(|| format!("{}: no return value {n}", f.name))
            }
            Output::Register(id) => registers.get(&id).copied()
                .ok_or_else(|| format!("{}: no declared or accessed register {}", f.name, id.0)),
            Output::Memory(slot) => self.memory_word(slot),
        }
    }

    /// Check both typed interfaces and the shared input domain before invoking
    /// a backend. All accepted domains are nonempty; an impossible range cannot
    /// turn an arbitrary candidate spec into a vacuous proof.
    pub fn validate(&self, binary: &Function, spec: &Function) -> Result<(), String> {
        self.validate_domain()?;
        let lhs = self.side(binary, &self.binary_args)?;
        let rhs = self.side(spec, &self.spec_args)?;
        for &(a, b) in &self.outputs {
            let left = self.output_width(a, binary, &lhs, self.binary_exit)?;
            let right = self.output_width(b, spec, &rhs, BinaryExit::Return)?;
            if left != right { return Err(format!("output mapping {a:?} ({left}) vs {b:?} ({right}) has incompatible widths")); }
        }
        if self.outputs.is_empty() && self.preserved.is_empty()
            && !self.regions.iter().any(|r| matches!(r.kind, RegionKind::ObservedRam | RegionKind::MmioWrite)) {
            return Err("empty observation contract: map an output, preserve a register, or monitor stores".into());
        }
        Ok(())
    }

    /// Check the binary's typed interface and the input domain, as a binary-only query
    /// ([`super::reachable_call`], [`super::reachable_access`]) needs.
    pub fn validate_binary(&self, binary: &Function) -> Result<(), String> {
        self.validate_domain()?;
        let lhs = self.side(binary, &self.binary_args)?;
        for &(place, _) in &self.outputs {
            self.output_width(place, binary, &lhs, self.binary_exit)?;
        }
        Ok(())
    }

    fn validate_domain(&self) -> Result<(), String> {
        for (&r, init) in &self.registers {
            if let WordInit::Range { width, lo, hi } = *init
                && (width.bits() > 64 || lo > hi || hi > (u64::MAX >> (64 - width.bits()))) {
                return Err(format!("invalid unsigned entry domain for register {}", r.0));
            }
        }
        let mut spans = Vec::with_capacity(self.regions.len());
        for r in &self.regions {
            let end = r.bytes.len().checked_sub(1).and_then(|n| u64::try_from(n).ok())
                .and_then(|last| r.base.checked_add(last)).ok_or("empty or wrapping interface region")?;
            if r.bytes.iter().any(|b| b.value & b.free != 0) {
                return Err(format!("fixed and symbolic bits overlap in region {:#x}", r.base));
            }
            if r.kind == RegionKind::MmioWrite && r.bytes.iter().any(|b| *b != Byte::fixed(0)) {
                return Err("write-only MMIO has no initial data; use fixed zero extent bytes".into());
            }
            spans.push((r.base, end));
        }
        spans.sort_unstable();
        if spans.windows(2).any(|p| p[0].1 >= p[1].0) { return Err("overlapping interface regions".into()) }
        let mut saved = BTreeSet::new();
        for &r in &self.preserved {
            if !self.registers.contains_key(&r) || !saved.insert(r) {
                return Err(format!("undeclared or duplicate preserved register {}", r.0));
            }
        }
        Ok(())
    }

    /// Check a supplied/replayed model against the declared input constraints.
    pub fn validate_case(&self, case: &Case) -> Result<(), String> {
        if self.registers.len() != case.registers.len() || self.regions.len() != case.memory.len() {
            return Err("counterexample has the wrong number of registers or memory regions".into());
        }
        for (&reg, init) in &self.registers {
            let value = case.registers.get(&reg).ok_or_else(|| format!("missing register {}", reg.0))?;
            let allowed = match init {
                WordInit::Fixed(bits) => value == bits,
                WordInit::Range { width, lo, hi } => value.width() == *width && width.bits() <= 64 && (*lo..=*hi).contains(&value.low_u64()),
            };
            if !allowed { return Err(format!("register {} outside its input domain", reg.0)) }
        }
        for (region, input) in self.regions.iter().zip(&case.memory) {
            if input.len() != region.bytes.len() || input.iter().zip(&region.bytes).any(|(&n, byte)| n & !byte.free != byte.value) {
                return Err(format!("invalid initial bytes for region {:#x}", region.base));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn observation_mapping_rejects_straddles_and_impossible_domains() -> Result<(), String> {
        let f = parse("fn @byte() -> bv8 {\nentry:\n ret 0:bv8\n}")?;
        let byte = MemoryWord { address: u64::MAX, width: Width::B8, endian: Endian::Little };
        let mut c = Contract {
            regions: vec![Region { base: u64::MAX, bytes: vec![Byte::ANY], kind: RegionKind::Ram }],
            outputs: vec![(Output::Memory(byte), Output::Return(0))],
            ..Default::default()
        };
        c.validate(&f, &f)?;
        assert_eq!(c.locate(u64::MAX, 1), Some((0, 0)));
        assert_eq!(c.locate(u64::MAX - 1, 1), None);
        assert_eq!(c.locate(u64::MAX, 2), None);
        c.registers.insert(RegId(0), WordInit::Range { width: Width::B8, lo: 0, hi: 256 });
        assert!(c.validate(&f, &f).is_err());
        c.registers.insert(RegId(0), WordInit::Range { width: Width::B8, lo: 2, hi: 1 });
        assert!(c.validate(&f, &f).is_err());
        Ok(())
    }

    #[test]
    fn alignment_preconditions_apply_before_physical_bus_translation() {
        let half = Access { width: Width::B16, endian: Endian::Little, align: 1 };
        assert_eq!(Bus::Flat.physical(0x2001, half), Ok(0x2001));
        assert_eq!(Bus::Gba.physical(0x2001, half), Ok(0x2000));
        assert!(Bus::Gba.physical(0x2001, Access { align: 2, ..half }).is_err());
    }
}
