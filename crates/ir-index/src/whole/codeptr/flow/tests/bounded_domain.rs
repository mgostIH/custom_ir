//! Laws for actual reducers, not a second implementation of their joins.
//! For non-lattices (individual writes, provenance lists) exercise the production
//! fold and its public loss marker instead of inventing a binary join.
use super::*;
use crate::{Access, GlobalFootprint, GlobalSpan, Index, RegisterFact, ReturnRange, whole::{memory, record::ArgumentUse}};
use arch_common::abi::AAPCS;
use ir_analysis::{Pc, value::AbsVal};
struct Seed(u64);
impl Seed {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

trait BoundedDomain: Sized + Eq + std::fmt::Debug {
    fn sample(seed: u64) -> Self;
    fn join(&self, other: &Self) -> Self;
    fn is_incomplete_or_open(&self) -> bool;
}

fn laws<D: BoundedDomain>() {
    let mut rng = Seed(0xa41f_3bc2_8d72_1195);
    for case in 0..256 {
        let mut seeds = [0; 6];
        for seed in &mut seeds { *seed = rng.next(); }
        if case < 8 { seeds[0] = [0, 1, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 63, 64, u64::MAX][case]; }
        let mut items = seeds.map(D::sample);
        let [a,b,c,..] = &items;
        let ab = a.join(b);
        assert_eq!(&a.join(a), a, "idempotence {seeds:x?}");
        assert_eq!(ab, b.join(a), "commutativity {seeds:x?}");
        assert_eq!(ab.join(c), a.join(&b.join(c)), "associativity {seeds:x?}");
        assert!(!a.is_incomplete_or_open() || ab.is_incomplete_or_open(), "absorption {seeds:x?}");
        let fold = |xs: &[D]| xs[2..].iter().fold(xs[0].join(&xs[1]), |acc, x| acc.join(x));
        let expected = fold(&items);
        for i in (1..items.len()).rev() { items.swap(i, rng.next() as usize % (i + 1)); }
        assert_eq!(fold(&items), expected, "permuted fold {seeds:x?}");
    }
}

macro_rules! assert_domain_laws {
    ($($name:ident: $domain:ty),+ $(,)?) => { $(
        #[test]
        fn $name() { laws::<$domain>(); }
    )+ };
}

assert_domain_laws! {
    scalar: AbsVal,
    numeric_projections: Lane,
    conditions: CodePtrConditions,
    global_footprint: GlobalFootprint,
}

impl BoundedDomain for AbsVal {
    fn sample(seed: u64) -> Self {
        let top = Self::top(Width::B32);
        let (lo, hi) = (seed & 0xffff_ffff, seed >> 32);
        match hi % 8 {
            7 => top,
            1 => top.restrict_unsigned(lo.min(hi), lo.max(hi)).expect("interval"),
            2 => top.restrict_known_bits(!lo & hi, lo & hi).expect("compatible masks"),
            _ => Self::constant(Width::B32, lo),
        }
    }
    fn join(&self, other: &Self) -> Self { (*self).join(*other) }
    fn is_incomplete_or_open(&self) -> bool { *self == Self::top(self.width()) }
}

// Site counts are additive, not idempotent. Compare the projected lane only.
#[derive(Debug, Eq, PartialEq)]
struct Lane(Option<RegisterFact>);
impl BoundedDomain for Lane {
    fn sample(seed: u64) -> Self {
        let v = AbsVal::sample(seed);
        Self(RegisterFact::new(0, v).filter(|_| !v.is_incomplete_or_open()))
    }
    fn join(&self, other: &Self) -> Self {
        let mut uses = ArgumentUse::default();
        for &Self(fact) in [self, other] { uses.observe(fact.and_then(RegisterFact::domain), None); }
        let arg = uses.finish(0, false);
        let mut row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_joined().caller_arguments = vec![arg];
            fixture
        };
        crate::numeric::join(std::slice::from_mut(&mut row), &AAPCS, &BTreeMap::new(), None, false,
            (&ReadOnlyImage::new(&[]).expect("empty image"), None), BTreeSet::new());
        let projected = row.joined().caller_ranges.as_ref().map(|r| {
            assert_eq!(r.sites, 2);
            let [lane] = r.registers.as_slice() else { panic!("expected one numeric lane") };
            *lane
        });
        let expected = self.0.zip(other.0).and_then(|(a,b)| {
            let joined = a.domain().expect("left").join(b.domain().expect("right"));
            RegisterFact::new(0, joined).filter(|_| !joined.is_incomplete_or_open())
        });
        assert_eq!(projected, expected);
        row.edit_transfers().returns.extend(expected);
        assert_eq!(ReturnRange::project(row.machine(), row.local(), row.transfers(), &AAPCS).map(|r| r.registers[0]), projected);
        row.edit_machine().effects.unknown_call = true;
        assert!(ReturnRange::project(row.machine(), row.local(), row.transfers(), &AAPCS).is_none());
        Self(projected)
    }
    fn is_incomplete_or_open(&self) -> bool { self.0.is_none() }
}

impl BoundedDomain for CodePtrConditions {
    fn sample(bits: u64) -> Self {
        Self { open_call_preservation: bits & 1 != 0, stack_frame: bits & 2 != 0, declared_body: bits & 4 != 0,
            fresh_unaliased: bits & 8 != 0, proved_receipt: bits & 16 != 0, linked_library: bits & 32 != 0,
            initial_data_section: bits & 64 != 0, observed_vptr_stability: bits & 128 != 0 }
    }
    fn join(&self, other: &Self) -> Self {
        let mut out = *self;
        join_conditions(&mut out, *other);
        out
    }
    fn is_incomplete_or_open(&self) -> bool { self.open_call_preservation }
}

fn footprint(accesses: Vec<Access>) -> GlobalFootprint {
    let mut row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_local().accesses = accesses;
        fixture
    };
    memory::summarize(&mut [&mut row], &[], &[vec![0]], &[vec![]], &[false]);
    std::mem::take(&mut row.edit_joined().direct_globals)
}

impl BoundedDomain for GlobalFootprint {
    fn sample(seed: u64) -> Self {
        if seed % 13 == 1 { return Self::unknown(); }
        let n = match seed & 15 { 0 => Self::LIMIT, 1 => Self::LIMIT - 1, _ => 1 };
        let spans = (0..n).map(|i| GlobalSpan::StridedRange { base: (seed & 255) + i as u64,
            stride: 1 + (seed >> 8 & 15), count_bound: 3, width: 2 }).collect();
        if seed & 16 == 0 { Self { reads: spans, writes: vec![] } } else { Self { writes: spans, reads: vec![] } }
    }
    fn join(&self, other: &Self) -> Self {
        // Pre-solved callees: the root's transitive summary is the production SCC union.
        let mut root = PublishedSummary::fixture();
        let mut left = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_joined().transitive_globals = self.clone();
            fixture
        };
        let mut right = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_joined().transitive_globals = other.clone();
            fixture
        };
        memory::summarize(&mut [&mut root, &mut left, &mut right], &[], &[vec![0]], &[vec![1,2]], &[false]);
        std::mem::take(&mut root.edit_joined().transitive_globals)
    }
    fn is_incomplete_or_open(&self) -> bool {
        [&self.reads, &self.writes].iter().any(|xs| xs.contains(&GlobalSpan::UnknownGlobal))
    }
}

#[test]
fn overflow_in_one_direction_preserves_the_other() {
    for write in [false, true] {
        let mut acc = GlobalFootprint::default();
        for i in 0..=GlobalFootprint::LIMIT {
            let item = footprint(vec![Access { base: 4 * i as u64, write, width: 8, address_bits: 32,
                ..Default::default() }]);
            acc = acc.join(&item);
            assert_eq!(acc.is_incomplete_or_open(), i == GlobalFootprint::LIMIT);
            assert_eq!(acc.may_read(4096..4097), !write && acc.is_incomplete_or_open());
            assert_eq!(acc.may_write(4096..4097), write && acc.is_incomplete_or_open());
        }
        assert_eq!(acc.join(&GlobalFootprint::sample(0)), GlobalFootprint::sample(0).join(&acc));
    }
}

#[test]
fn modular_write_footprint_matches_concrete_readers_or_abstains() -> Result<(), String> {
    let owner = Pc(0, 1);
    let mut rng = Seed(0x4133_2942);
    for case in 0..258 {
        // Stride 257 in an 8-bit address space forces one run per element.
        let (base, stride, count) = match case {
            256 | 257 => (0, 257, GlobalFootprint::LIMIT + case - 256),
            _ => (rng.next() & 255, (rng.next() % 63) as i64 - 32, 2 + rng.next() as usize % 15),
        };
        let access = |base| Access { base, width: 8, address_bits: 8, ..Default::default() };
        let sext = case < 256 && case & 2 != 0;
        let arithmetic = if sext { crate::AddressArithmetic::SignExtended {
            word: ir_core::ast::Width::new(6).expect("six-bit word"), outer_offset: 120,
        } } else { crate::AddressArithmetic::Native };
        let write = Access { stride, arithmetic, bounds: (stride != 0).then_some((0, count as u64 - 1)),
            write: true, ..access(base) };
        let address = |i| {
            let raw = base as i64 + stride * i as i64;
            if sext { ((raw + 32).rem_euclid(64) - 32 + 120) as u64 } else { raw.rem_euclid(256) as u64 }
        };
        let mut index = Index { functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = owner;
            fixture.edit_local().accesses = vec![write];
            fixture
        }], ..Default::default() };
        let probe = if case & 1 == 0 { address(count - 1) } else { rng.next() & 255 };
        index.functions.push({
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0,2);
            fixture.edit_local().accesses = vec![access(probe)];
            fixture
        });
        let report = crate::audit::blast_radius(&index, owner, None, None, 512)?;
        let fp = footprint(std::mem::take(&mut index.functions[0].edit_local().accesses));
        assert_eq!(report.unsupported, usize::from(count > GlobalFootprint::LIMIT));
        assert_eq!(fp.is_incomplete_or_open(), report.unsupported != 0);
        if report.unsupported != 0 { continue; }
        let hits = |addr| (0..count).any(|i| address(i) == addr);
        let reader = report.overlaps.iter().flat_map(|o| &o.downstream_readers).any(|r| r.function == Pc(0,2));
        assert_eq!(reader, hits(probe), "{base} {stride} {count} {probe}");
        for addr in 0..256 { assert_eq!(fp.may_write(addr..addr+1), hits(addr), "{base} {stride} {count} {addr}"); }
    }
    Ok(())
}

#[test]
fn caller_constant_and_writer_caps_are_independent_of_target_count() -> Result<(), String> {
    let mut uses = ArgumentUse::default();
    for i in (0..=crate::MAX_ARGUMENT_CONSTANTS).rev() {
        uses.observe(Some(AbsVal::constant(Width::B32, i as u64)), None);
        let arg = uses.finish(0, false);
        assert_eq!(arg.constants_truncated, i == 0);
        assert!(arg.value.and_then(RegisterFact::domain).is_some_and(|v| v.contains(crate::MAX_ARGUMENT_CONSTANTS as u64)));
    }
    let image = ReadOnlyImage::new(&[])?;
    for n in MAX_WRITERS_PER_SITE..=MAX_WRITERS_PER_SITE + 2 {
        let stores = "write_mem[bv64, le, align=1] 0x4000:bv64, 512:bv64\n".repeat(n);
        let site = callback_site(vec![local(at(512), "ret", &image)?, local(at(1024), &(stores + "ret"), &image)?], &image)?;
        if n == MAX_WRITERS_PER_SITE {
            assert_eq!(site.targets, [at(512).into()]);
            assert_eq!(site.evidence.writers.len(), n);
            assert_eq!(site.evidence.writer_accounting.expect("writers").coverage, crate::WriterCoverage::OpaqueOrExternal);
        } else {
            assert_eq!(site.completeness, Completeness::Open);
            assert!(site.evidence.writer_accounting.is_none() && site.targets.is_empty());
            assert_eq!(site.evidence.placement_witnesses_omitted as usize, n - MAX_WRITERS_PER_SITE);
            assert!(!site.evidence.scan_incomplete && !site.evidence.target_set_incomplete);
        }
    }
    Ok(())
}

#[test]
fn field_payload_cap_counts_distinct_dependencies() -> Result<(), String> {
    let n = crate::MAX_FIELD_DEPS;
    let mut text = String::from("fn @copies() -> () { entry:\n%v: bv8 = read_mem[bv8, le, align=1] 128:bv32\n");
    for i in 0..=n { text.push_str(&format!("write_mem[bv8, le, align=1] {}:bv32, %v\n", 256+i)); }
    let mut f = parse(&(text + "ret }"))?;
    for count in [n+1, n] {
        f.blocks[0].insts.truncate(count+1);
        let ranges = ir_analysis::value::analyze(&f)?;
        let accesses = (0..=count).map(|i| Access { base: if i == 0 { 128 } else { 255 + i as u64 },
            width: 8, address_bits: 32, write: i != 0, site: Some((0, i as u32)), ..Default::default() }).collect();
        let mut row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_local().accesses = accesses;
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = (count + 1) as u32;
            fixture
        };
        crate::field_deps::collect(row.edit_local(), &f, &ranges);
        row.component().validate_dependencies()?;
        assert_eq!(row.local().field_deps_truncated, count > n);
        assert_eq!(row.local().field_deps.len(), n);
        assert!(row.local().field_deps.iter().enumerate().all(|(i,d)| d.effect == crate::Mutation::DirectCopy
            && d.read == Some(crate::FieldRef::Global(0)) && d.write == crate::FieldRef::Global(i as u32+1)));
    }
    Ok(())
}
