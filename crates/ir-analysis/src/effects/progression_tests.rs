//! The address forms against a concrete model in a small universe: every
//! operation on a [`Location`] and every rebase of a region must keep each
//! concrete value its operands can hold. Widths of at most eight bits make
//! the check exhaustive over base values, indexes and wrap at each boundary.
use super::origin::{Element, Location, mask, signed};
use super::{MemoryRegion, RegionBase, Stride};
use crate::stride::AddressArithmetic;
use ir_core::ast::{RegId, Width};

const ROOT: u16 = 8;

fn width(bits: u16) -> Width {
    Width::new(bits).expect("nonzero width")
}

fn low(bits: u16, value: u64) -> u64 {
    value & mask(width(bits))
}

fn sext(from: u16, to: u16, value: u64) -> u64 {
    low(to, signed(width(from), value) as u64)
}

/// A set of values below 256.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
struct Set([u64; 4]);

impl Set {
    fn insert(&mut self, value: u64) {
        self.0[(value >> 6) as usize] |= 1 << (value & 63);
    }

    fn contains(&self, value: u64) -> bool {
        self.0[(value >> 6) as usize] >> (value & 63) & 1 != 0
    }

    fn is_subset(&self, of: &Self) -> bool {
        self.0.iter().zip(of.0).all(|(small, large)| small & !large == 0)
    }

    fn union(&self, other: &Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] | other.0[i]))
    }

    fn iter(self) -> impl Iterator<Item = u64> {
        (0..256).filter(move |&value| self.contains(value))
    }

    fn map(self, f: impl Fn(u64) -> u64) -> Self {
        let mut out = Self::default();
        self.iter().for_each(|value| out.insert(f(value)));
        out
    }
}

/// Entry register values the checks run at, with each sign and wrap boundary.
const REGISTERS: [u64; 11] = [0, 1, 2, 0x3f, 0x40, 0x7f, 0x80, 0x81, 0xc5, 0xfe, 0xff];

/// A deterministic generator: the tests are a fixed sample, not a search.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self, bound: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % bound
    }

    fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.next(items.len() as u64) as usize]
    }
}

/// The value of a base in the model: a constant, or the entry register.
fn anchor(base: RegionBase, register: u64) -> u64 {
    match base {
        RegionBase::Global(address) => address,
        RegionBase::Register(_) => register,
        RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => unreachable!("not generated"),
    }
}

/// Every address `base + offset + step * index` names in its arithmetic, for
/// the indexes in `bounds` or for all of them.
fn addresses(
    (base, offset, arithmetic, address_width): (u64, i64, AddressArithmetic, Width), step: i64, bounds: Option<(u64, u64)>,
) -> Set {
    let inner = match arithmetic {
        AddressArithmetic::Native => address_width,
        AddressArithmetic::SignExtended { word, .. } => word,
    };
    let indexes = match bounds {
        Some((lo, hi)) => lo..=hi,
        // Every residue of the index modulo the inner width.
        None => 0..=mask(inner),
    };
    let mut out = Set::default();
    for index in indexes {
        let sum = base.wrapping_add(offset as u64).wrapping_add((step as u64).wrapping_mul(index)) & mask(inner);
        out.insert(match arithmetic {
            AddressArithmetic::Native => sum,
            AddressArithmetic::SignExtended { word, outer_offset } => {
                sext(word.bits(), address_width.bits(), sum).wrapping_add(outer_offset as u64) & mask(address_width)
            }
        });
    }
    out
}

fn members(loc: Location, register: u64) -> Set {
    let form = (anchor(loc.base, register), loc.offset, loc.arithmetic, loc.width);
    if loc.step == 0 { addresses(form, 0, Some((0, 0))) } else { addresses(form, loc.step as i64, None) }
}

fn region_addresses(region: MemoryRegion, register: u64) -> Set {
    let form = (anchor(region.base, register), region.offset, region.arithmetic, region.address_width);
    match region.stride {
        None => addresses(form, 0, Some((0, 0))),
        Some(stride) => addresses(form, stride.step, stride.index_bounds),
    }
}

const REGISTER: RegionBase = RegionBase::Register(RegId(0));

fn atom(rng: &mut Lcg) -> Location {
    let root = width(ROOT);
    match rng.next(3) {
        0 => Location::new(REGISTER, root),
        1 => Location::new(RegionBase::Global(rng.next(256)), root),
        _ => Location::multiples(root, rng.pick(&[2, 3, 4, 6, 8, 12, 16, 0x80, 0xfc])).expect("a step above one"),
    }
}

/// One random derivation from an atom, with every step checked: whatever the
/// operands hold, the operation's concrete result is a member of its form.
fn derive(rng: &mut Lcg, checked: &mut usize) -> Option<Location> {
    let mut loc = atom(rng);
    for _ in 0..rng.next(8) {
        let before = loc;
        // A narrowed value is usually extended again, as a pointer move in a word is.
        let narrowed = loc.width != width(ROOT) && rng.next(3) != 0;
        let next = match if narrowed { 2 } else { rng.next(7) } {
            0 => {
                let amount = rng.next(256) as i64 - 128;
                let moved = loc.shift(amount);
                for register in REGISTERS {
                    let expected = members(before, register).map(|value| low(before.width.bits(), value.wrapping_add(amount as u64)));
                    assert!(expected.is_subset(&members(moved, register)), "{before:?} + {amount} -> {moved:?} at {register}");
                }
                Some(moved)
            }
            1 => {
                let to = rng.pick(&[3, 4, 6, 8]);
                let cut = loc.truncate(width(to));
                if let Some(cut) = cut {
                    for register in REGISTERS {
                        let expected = members(before, register).map(|value| low(to, value));
                        assert!(expected.is_subset(&members(cut, register)), "trunc{to} {before:?} -> {cut:?} at {register}");
                    }
                }
                cut
            }
            2 => {
                let to = if narrowed { ROOT } else { rng.pick(&[4, 6, 8]) };
                let extended = loc.sign_extend(width(to));
                if let Some(extended) = extended {
                    for register in REGISTERS {
                        let expected = members(before, register).map(|value| sext(before.width.bits(), to, value));
                        assert!(expected.is_subset(&members(extended, register)), "sext{to} {before:?} -> {extended:?} at {register}");
                    }
                }
                extended
            }
            3 => {
                let other = atom(rng).shift(rng.next(16) as i64).truncate(loc.width)?;
                let joined = loc.join(other, true);
                if let Some(joined) = joined {
                    // The join keeps the first operand's anchor.
                    assert_eq!((joined.base, joined.offset, joined.arithmetic, joined.width), (before.base, before.offset, before.arithmetic, before.width));
                    for register in REGISTERS {
                        let both = members(before, register).union(&members(other, register));
                        assert!(both.is_subset(&members(joined, register)), "{before:?} | {other:?} -> {joined:?} at {register}");
                    }
                }
                joined
            }
            4 => {
                let other = atom(rng).truncate(loc.width)?;
                let sum = loc.sum(other);
                if let Some(sum) = sum {
                    for register in REGISTERS {
                        let (right, all) = (members(other, register), members(sum, register));
                        for left in members(before, register).iter() {
                            let sums = right.map(|right| low(before.width.bits(), left.wrapping_add(right)));
                            assert!(sums.is_subset(&all), "{before:?} + {other:?} -> {sum:?} at {register}");
                        }
                    }
                }
                sum
            }
            5 => {
                let factor = rng.pick(&[0, 1, 2, 3, 4, 5, 8, 0xfe]);
                let scaled = loc.scale(factor);
                if let Some(scaled) = scaled {
                    for register in REGISTERS {
                        let expected = members(before, register).map(|value| low(before.width.bits(), value.wrapping_mul(factor)));
                        assert!(expected.is_subset(&members(scaled, register)), "{before:?} * {factor} -> {scaled:?} at {register}");
                    }
                }
                scaled
            }
            _ => {
                // The region an access through the value touches is the value's own set.
                let region = loc.access(Width::B8);
                for register in REGISTERS {
                    assert_eq!(region_addresses(region, register), members(before, register), "{before:?} as {region:?}");
                }
                Some(loc)
            }
        };
        *checked += 1;
        loc = next?;
    }
    Some(loc)
}

#[test]
fn every_operation_on_an_address_form_keeps_each_concrete_value() {
    let mut rng = Lcg(0x5eed_0001);
    let (mut checked, mut progressions, mut extended) = (0, 0, 0);
    for _ in 0..4000 {
        if let Some(loc) = derive(&mut rng, &mut checked) {
            progressions += usize::from(loc.step != 0);
            extended += usize::from(loc.step != 0 && loc.arithmetic != AddressArithmetic::Native);
        }
    }
    // The sample reaches the forms the proof obligations are about.
    assert!(checked > 2000 && progressions > 300 && extended > 30, "{checked} steps, {progressions} progressions, {extended} sign-extended");
}

/// A callee's region relative to its argument register, as the model reads it.
fn callee_region(rng: &mut Lcg) -> MemoryRegion {
    let arithmetic = match rng.next(3) {
        0 => AddressArithmetic::SignExtended { word: width(rng.pick(&[3, 4])), outer_offset: rng.next(5) as i64 - 2 },
        _ => AddressArithmetic::Native,
    };
    let stride = (rng.next(3) != 0).then(|| Stride {
        step: rng.pick(&[1, 2, 3, 4, 6, 8, -1, -4]),
        index_bounds: (rng.next(2) == 0).then(|| { let lo = rng.next(4); (lo, lo + rng.next(4)) }),
    });
    MemoryRegion { base: REGISTER, offset: rng.next(16) as i64 - 8, arithmetic, address_width: width(ROOT), width: Width::B8, stride }
}

#[test]
fn a_region_rebased_onto_an_argument_holds_every_address_the_callee_touches() {
    let mut rng = Lcg(0x5eed_0002);
    let mut unused = 0;
    let (mut exact, mut composed, mut bounded, mut refused) = (0, 0, 0, 0);
    for _ in 0..4000 {
        let Some(argument) = derive(&mut rng, &mut unused) else { continue };
        if argument.width != width(ROOT) {
            continue;
        }
        let region = callee_region(&mut rng);
        // A caller may also know bounds for a strided argument's index.
        let element = (argument.step != 0 && rng.next(2) == 0).then(|| {
            let lo = rng.next(3);
            Element { stride: Stride { index_bounds: Some((lo, lo + rng.next(5))), ..argument.element().stride }, ..argument.element() }
        });
        let placed = match element {
            Some(element) => region.at_element(element),
            None => region.at(argument),
        };
        let Some(placed) = placed else {
            refused += 1;
            continue;
        };
        exact += usize::from(placed.stride.is_none());
        composed += usize::from(region.stride.is_some() && argument.step != 0);
        bounded += usize::from(placed.stride.is_some_and(|stride| stride.index_bounds.is_some()));
        for register in REGISTERS {
            let passed = match element {
                Some(element) => addresses((anchor(element.base, register), element.offset, element.arithmetic, element.width),
                    element.stride.step, element.stride.index_bounds),
                None => members(argument, register),
            };
            let covered = region_addresses(placed, register);
            for value in passed.iter() {
                // The callee's own region, read at the value it was passed.
                let touched = region_addresses(MemoryRegion { base: RegionBase::Global(value), ..region }, 0);
                assert!(touched.is_subset(&covered), "{region:?} at {argument:?} ({element:?}) -> {placed:?}, register {register:#x}");
            }
        }
    }
    assert!(exact > 200 && composed > 200 && bounded > 50 && refused > 50, "{exact} exact, {composed} composed, {bounded} bounded, {refused} refused");
}

#[test]
fn joins_keep_the_first_anchor_and_stop_at_a_common_step() {
    let root = width(ROOT);
    let register = |offset: i64| Location::new(REGISTER, root).shift(offset);
    // Three stages of one copy: the entry pointer, sixteen-byte and four-byte advances.
    let sixteen = register(0).join(register(16), true).expect("same base");
    assert_eq!((sixteen.offset, sixteen.step), (0, 16));
    let four = sixteen.join(register(20), true).expect("same base");
    assert_eq!((four.offset, four.step), (0, 4));
    assert_eq!(four.join(register(64), true), Some(four), "a member changes nothing");
    // A pointer walking down stays anchored where it started.
    let down = register(0x40).join(register(0x30), true).expect("same base");
    assert_eq!((down.offset, down.step), (0x40, 16));
    assert_eq!(down.join(register(0x20), true), Some(down));
    // A ring: a scaled start from a constant, an advance, and the constant again.
    let start = Location::multiples(root, 16).expect("multiples").shift(0x10);
    let ring = start.join(start.shift(16), true).and_then(|ring| ring.join(Location::new(RegionBase::Global(0x10), root), true)).expect("one table");
    assert_eq!((ring.base, ring.step), (RegionBase::Global(0x10), 16));
    assert!(!ring.residue() && Location::multiples(root, 16).expect("multiples").shift(4).residue());
    // Nothing joins two bases, two arithmetics or two widths.
    assert_eq!(register(0).join(Location::new(RegionBase::Global(0x10), root), true), None);
    assert_eq!(register(0).join(register(4).truncate(width(4)).and_then(|word| word.sign_extend(root)).expect("extended"), true), None);
    assert_eq!(register(0).join(Location::new(REGISTER, width(4)), true), None);
    // A product is a multiple of its constant factor and nothing else is known of it.
    assert_eq!(Location::multiples(root, 1), None);
    assert_eq!(Location::multiples(root, 0x100), Some(Location::new(RegionBase::Global(0), root)));
    assert_eq!(Location::multiples(root, 0xfc).map(|loc| loc.step), Some(4));
}
