use super::*;

/// Maximum number of fields kept on any edge or in a published summary.
pub const MAX_OUT_WRITES: usize = 8;

/// The exact bytes at an entry-register displacement at every modeled return.
/// `origins` describes what was written, not the current contents of a source
/// cell. The access gives the payload's byte order and its store alignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutWrite {
    pub register: RegId,
    pub offset: i64,
    pub access: Access,
    pub value: Option<AbsVal>,
    pub origins: Vec<MemoryRegion>,
}

/// Different coordinates are not inherently separate objects. The only
/// local kill proof is nonoverlap in the same native modular coordinate.
pub(crate) fn distinct_byte_spans(pointer: Width, a: i64, aw: Width, b: i64, bw: Width) -> bool {
    let distance = |from: i64, to: i64| (to.wrapping_sub(from) as u64) & mask(pointer);
    distance(a, b) >= u64::from(aw.bits().div_ceil(8))
        && distance(b, a) >= u64::from(bw.bits().div_ceil(8))
}

fn distinct(a: MemoryRegion, b: MemoryRegion) -> bool {
    a.base == b.base && a.address_width == b.address_width
        && a.arithmetic == AddressArithmetic::Native && b.arithmetic == a.arithmetic
        && a.stride.is_none() && b.stride.is_none()
        && distinct_byte_spans(a.address_width, a.offset, a.width, b.offset, b.width)
}

#[derive(Clone, Copy, PartialEq)]
struct Field {
    region: MemoryRegion,
    access: Access,
    value: Option<AbsVal>,
    origins: Option<Origins>,
}

#[derive(Default)]
pub(super) struct Fields(Vec<Field>);

impl Fields {
    pub(super) fn len(&self) -> usize { self.0.len() }
    pub(super) fn is_empty(&self) -> bool { self.0.is_empty() }

    pub(super) fn copy_from(&mut self, other: &Self) { self.0.clone_from(&other.0); }

    pub(super) fn clear(&mut self) { self.0.clear(); }

    pub(super) fn join(&mut self, next: &Self, widen: bool) -> bool {
        let count = self.len();
        let mut changed = false;
        self.0.retain_mut(|a| {
            let Some(b) = next.0.iter().find(|b| a.region == b.region && a.access.endian == b.access.endian) else {
                return false;
            };
            let alignment = a.access.align.max(b.access.align);
            let value = a.value.zip(b.value).and_then(|(a, b)| {
                (!widen || a == b).then(|| a.join(b)).filter(|&value| value != AbsVal::top(value.width()))
            });
            let origins = a.origins.zip(b.origins).and_then(|(a, b)| {
                if widen && a != b { None } else { a.join(b, false).ok() }
            });
            changed |= (a.access.align, a.value, a.origins) != (alignment, value, origins);
            a.access.align = alignment;
            a.value = value;
            a.origins = origins;
            value.is_some() || origins.is_some()
        });
        changed || self.len() != count
    }

    fn insert(&mut self, field: Field) {
        if self.len() < MAX_OUT_WRITES && (field.value.is_some() || field.origins.is_some())
            && !self.0.iter().any(|held| held.region == field.region)
        {
            self.0.push(field);
        }
    }

    pub(super) fn extend(&mut self, from: Self) {
        for field in from.0 { self.insert(field); }
    }

    /// A later call can preserve a field only if every one of its possible
    /// writes has a disjoint exact place, even when it also exports new facts.
    pub(super) fn killed_by(&mut self, callee: Option<&Effects>, regs: &FxHashMap<RegId, Origins>, stack: RegId) {
        let Some(callee) = callee else { self.clear(); return };
        for &write in &callee.memory_writes {
            if self.is_empty() { break; }
            let reg = match write.base {
                RegionBase::Stack => Some(stack),
                RegionBase::Parameter(_) => { self.clear(); break; }
                RegionBase::Register(_) | RegionBase::Global(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => write.base.register(),
            };
            if let Some(reg) = reg {
                let Some(held) = regs.get(&reg) else { self.clear(); break };
                self.0.retain(|field| held.iter().all(|loc| write.at(loc).is_some_and(|at| distinct(field.region, at))));
            } else {
                self.0.retain(|field| distinct(field.region, write));
            }
        }
    }

    /// Re-export a callee's postcondition when its output parameter is an
    /// exact forwarding of one of this function's own entry registers.
    pub(super) fn forward(&mut self, loc: Location, out: &OutWrite, origins: Option<Origins>, pointer: Width) {
        if loc.width == pointer && loc.step == 0 && loc.arithmetic == AddressArithmetic::Native
            && matches!(loc.base, RegionBase::Register(_))
        {
            let region = loc.shift(out.offset).access(out.access.width);
            let origins = origins.filter(|set| set.width() == out.access.width && set.iter().all(|loc| {
                !matches!(loc.base, RegionBase::Stack | RegionBase::Parameter(_)) && !loc.residue()
            }));
            self.insert(Field { region, access: out.access, value: out.value, origins });
        }
    }

    /// Invalidate also for writes with no new fact (unknown payload, partial
    /// overlap, byte-order change, strided address, or unknown address).
    pub(super) fn store(&mut self, dst: Option<Origins>, access: Access, value: Option<AbsVal>, origins: Option<Origins>, pointer: Width, summarize: bool) {
        self.0.retain(|field| dst.is_some_and(|places| places.iter().all(|loc| distinct(field.region, loc.access(access.width)))));
        if !summarize || access.width.bits() > 64 || !access.width.bits().is_multiple_of(8) { return; }
        let Some(loc) = dst.and_then(Origins::single).filter(|loc| loc.width == pointer && loc.step == 0
            && loc.arithmetic == AddressArithmetic::Native && matches!(loc.base, RegionBase::Register(_))) else { return };
        let value = value.filter(|v| v.width() == access.width && *v != AbsVal::top(access.width));
        let origins = origins.filter(|set| set.width() == access.width && set.iter().all(|loc| {
            !matches!(loc.base, RegionBase::Stack | RegionBase::Parameter(_)) && !loc.residue()
        }));
        self.insert(Field { region: loc.access(access.width), access, value, origins });
    }

    pub(super) fn read(&self, address: Option<Origins>, access: Access, abi: &Abi<'_>) -> (Option<AbsVal>, Option<Origins>) {
        let Some(at) = address.and_then(Origins::single).filter(|loc| loc.base == RegionBase::Stack && loc.step == 0) else {
            return (None, None);
        };
        let region = at.access(access.width);
        let natural = access.width.bits() / 8;
        let Some(field) = self.0.iter().find(|field| field.region == region && field.access.endian == access.endian
            && aligned(abi, region.offset, natural.max(access.align).max(field.access.align))) else { return (None, None) };
        (field.value, field.origins)
    }

    pub(super) fn exported(&self) -> Vec<OutWrite> {
        let mut fields: Vec<_> = self.0.iter().filter_map(|field| {
            let RegionBase::Register(register) = field.region.base else { return None };
            Some(OutWrite { register, offset: field.region.offset, access: field.access, value: field.value,
                origins: field.origins.map_or_else(Vec::new, |set| set.iter().map(|loc| loc.access(Width::B8)).collect()) })
        }).collect();
        fields.sort_unstable_by_key(|field| (field.register, field.offset, field.access.width));
        fields
    }
}

fn aligned(abi: &Abi<'_>, offset: i64, bytes: u16) -> bool {
    bytes.is_power_of_two() && abi.stack_alignment >= bytes && offset.rem_euclid(i64::from(bytes)) == 0
}

/// Lend the slot only if all possible writes stay in the allocated caller or
/// callee frame and none may overlap it except via the exact destination. In
/// particular a global, loaded base or unplaced second parameter is not a
/// disjoint object merely because it has a different name.
pub(super) fn lend(frame: &crate::frame::Frame, block: BlockId, abi: &Abi<'_>, state: &State, callee: &Effects) -> Fields {
    let mut fields = Fields::default();
    let Some(&floor) = frame.out_loans.get(&block) else { return fields };
    let exact = |reg| state.regs.get(&reg).copied()?.single().filter(|loc| {
        loc.step == 0 && loc.base == RegionBase::Stack && loc.width == abi.pointer_width
            && loc.arithmetic == AddressArithmetic::Native
    });
    for out in &callee.out_writes {
        let Some(base) = exact(out.register) else { continue };
        let region = base.shift(out.offset).access(out.access.width);
        let bytes = out.access.width.bits() / 8;
        if !aligned(abi, region.offset, bytes.max(out.access.align))
            || !frame.private_out_slot(block, region.offset, region.width, abi.pointer_width)
        {
            continue;
        }
        let fits = |r: MemoryRegion| r.offset >= floor && r.offset <= -i64::from(r.width.bits().div_ceil(8));
        let safe = callee.memory_writes.iter().all(|&write| {
            let (reg, stack) = match write.base {
                RegionBase::Register(reg) => (reg, false),
                RegionBase::Stack => (abi.stack_pointer, true),
                RegionBase::Global(_) | RegionBase::Parameter(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => return false,
            };
            let Some(at) = exact(reg) else { return false };
            let Some(placed) = write.at(at) else { return false };
            let callee_local = stack && write.offset <= -i64::from(write.width.bits().div_ceil(8));
            if !callee_local && !fits(placed) { return false; }
            if !stack && reg == out.register && placed == region { return true; }
            distinct(region, placed)
        });
        if safe {
            fields.insert(Field { region, access: out.access, value: out.value, origins: state.returned(&out.origins) });
        }
    }
    fields
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_gba::AAPCS;
    use ir_core::text::parse;

    fn out_on_paths(other: &str) -> Result<Vec<OutWrite>, String> {
        let entry = Address { context: ContextId(0), pc: 0 };
        let f = parse(&format!("fn @fill(%choose: bv1) -> () {{
            entry:
                %out: bv32 = read_reg[0, bv32]
                br_if %choose, left, right
            left:
                write_mem[bv32, le, align=4] %out, 11:bv32
                jump exit
            right:
                {other}
                jump exit
            exit:
                ret
        }}"))?;
        let functions = BTreeMap::from([(entry, f)]);
        let mut effects = summarize(&functions, &crate::analyze(&functions, &AAPCS)?, &AAPCS)?;
        Ok(effects.remove(&entry).expect("analyzed function").out_writes)
    }

    #[test]
    fn out_fields_join_payloads_but_require_every_path_and_byte_order() -> Result<(), String> {
        let same = out_on_paths("write_mem[bv32, le, align=4] %out, 13:bv32")?;
        assert_eq!(same.len(), 1);
        assert_eq!(same[0].value.and_then(AbsVal::unsigned), Some((11, 13)));
        assert!(out_on_paths("")?.is_empty());
        assert!(out_on_paths("write_mem[bv32, be, align=4] %out, 13:bv32")?.is_empty());
        assert!(out_on_paths("
            write_mem[bv32, le, align=4] %out, 13:bv32
            %inside: bv32 = add %out, 3:bv32
            write_mem[bv8, le, align=1] %inside, 5:bv8
        ")?.is_empty());
        Ok(())
    }

    #[test]
    fn overlapping_spans_use_modular_byte_coordinates() {
        assert!(!distinct_byte_spans(Width::B32, -2, Width::B32, 1, Width::B8));
        assert!(distinct_byte_spans(Width::B32, -2, Width::B32, 2, Width::B8));
        assert!(!distinct_byte_spans(Width::B32, i64::from(u32::MAX), Width::B16, 0, Width::B8));
    }
}
