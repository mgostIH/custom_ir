import Init.Data.BitVec.Bitblast
import Lean

set_option warningAsError true

namespace IRAbstract

open BitVec

/-- `zero` and `one` are asserted bits, not lower/upper numeric bounds. -/
structure Masks (w : Nat) where
  zero : BitVec w
  one : BitVec w

def Masks.Holds (m : Masks w) (x : BitVec w) : Prop :=
  ∀ i, i < w → (m.zero.getLsbD i = true → x.getLsbD i = false) ∧
                (m.one.getLsbD i = true → x.getLsbD i = true)

theorem masks_holds_iff (m : Masks w) (x : BitVec w) :
    m.Holds x ↔ x &&& m.zero = 0 ∧ x &&& m.one = m.one := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · have h := (h i hi).1
      simp only [BitVec.getLsbD_and]
      cases hz : m.zero.getLsbD i <;> simp [hz, h]
    · have h := (h i hi).2
      simp only [BitVec.getLsbD_and]
      cases ho : m.one.getLsbD i <;> simp [ho, h]
  · rintro ⟨hz, ho⟩ i _
    have hz := congrArg (fun y : BitVec w => y.getLsbD i) hz
    have ho := congrArg (fun y : BitVec w => y.getLsbD i) ho
    constructor <;> intro h
    · simpa [h] using hz
    · simpa [h] using ho

def Masks.band (a b : Masks w) : Masks w := ⟨a.zero ||| b.zero, a.one &&& b.one⟩
def Masks.bor (a b : Masks w) : Masks w := ⟨a.zero &&& b.zero, a.one ||| b.one⟩
def Masks.bxor (a b : Masks w) : Masks w :=
  ⟨(a.one &&& b.one) ||| (a.zero &&& b.zero), (a.one &&& b.zero) ||| (a.zero &&& b.one)⟩
def Masks.bnot (a : Masks w) : Masks w := ⟨a.one, a.zero⟩

theorem and_sound {a b : Masks w} {x y : BitVec w} (hx : a.Holds x) (hy : b.Holds y) :
    (a.band b).Holds (x &&& y) := by
  intro i hi
  have ⟨hx0, hx1⟩ := hx i hi
  have ⟨hy0, hy1⟩ := hy i hi
  simp only [Masks.band, BitVec.getLsbD_and, BitVec.getLsbD_or,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (h | h) <;> simp [hx0, hy0, h]
  · rintro ⟨h, k⟩
    exact ⟨hx1 h, hy1 k⟩

theorem or_sound {a b : Masks w} {x y : BitVec w} (hx : a.Holds x) (hy : b.Holds y) :
    (a.bor b).Holds (x ||| y) := by
  intro i hi
  have ⟨hx0, hx1⟩ := hx i hi
  have ⟨hy0, hy1⟩ := hy i hi
  simp only [Masks.bor, BitVec.getLsbD_and, BitVec.getLsbD_or,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨h, k⟩
    simp [hx0 h, hy0 k]
  · rintro (h | h)
    · exact Or.inl (hx1 h)
    · exact Or.inr (hy1 h)

theorem xor_sound {a b : Masks w} {x y : BitVec w} (hx : a.Holds x) (hy : b.Holds y) :
    (a.bxor b).Holds (x ^^^ y) := by
  intro i hi
  have ⟨hx0, hx1⟩ := hx i hi
  have ⟨hy0, hy1⟩ := hy i hi
  simp only [Masks.bxor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
    Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · simp [hx1 h, hy1 k]
    · simp [hx0 h, hy0 k]
  · rintro (⟨h, k⟩ | ⟨h, k⟩)
    · simp [hx1 h, hy0 k]
    · simp [hx0 h, hy1 k]

theorem not_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) :
    a.bnot.Holds (~~~x) := by
  intro i hi
  have ⟨hx0, hx1⟩ := hx i hi
  simp only [Masks.bnot, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  exact ⟨fun h => by rw [hx1 h]; rfl, fun h => by rw [hx0 h]; rfl⟩

-- The fills below use the same low masks as Rust, expressed at the target width.
def lowMask (w k : Nat) : BitVec w := (BitVec.allOnes k).setWidth w

def Masks.shl (a : Masks w) (k : Nat) : Masks w :=
  ⟨(a.zero <<< k) ||| lowMask w k, a.one <<< k⟩
def Masks.lshr (a : Masks w) (k : Nat) : Masks w :=
  ⟨(a.zero >>> k) ||| (BitVec.allOnes w ^^^ lowMask w (w - k)), a.one >>> k⟩
def Masks.ashr (a : Masks w) (k : Nat) : Masks w :=
  ⟨a.zero.sshiftRight k, a.one.sshiftRight k⟩
def Masks.zext (a : Masks w) (v : Nat) : Masks v :=
  ⟨a.zero.setWidth v ||| (BitVec.allOnes v ^^^ lowMask v w), a.one.setWidth v⟩
def Masks.sext (a : Masks w) (v : Nat) : Masks v :=
  ⟨a.zero.signExtend v, a.one.signExtend v⟩
def Masks.extract (a : Masks w) (lo v : Nat) : Masks v :=
  ⟨(a.zero >>> lo).setWidth v, (a.one >>> lo).setWidth v⟩

theorem shl_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (k : Nat) :
    (a.shl k).Holds (x <<< k) := by
  intro i hi
  by_cases hk : i < k
  · simp [Masks.shl, lowMask, hi, hk]
  · have ⟨h0, h1⟩ := hx (i - k) (by omega)
    simpa only [Masks.shl, lowMask, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, hk, decide_true, decide_false,
      Bool.true_and, Bool.not_false, Bool.or_false] using And.intro h0 h1

theorem lshr_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (k : Nat) :
    (a.lshr k).Holds (x >>> k) := by
  intro i hi
  by_cases hk : k + i < w
  · have ⟨h0, h1⟩ := hx (k + i) hk
    simpa [Masks.lshr, lowMask, hi, show i < w - k by omega] using And.intro h0 h1
  · have hout : ∀ t : BitVec w, t.getLsbD (k + i) = false := fun t =>
      BitVec.getLsbD_of_ge t _ (by omega)
    simp [Masks.lshr, lowMask, hi, show ¬ i < w - k by omega, hout]

theorem ashr_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (k : Nat) :
    (a.ashr k).Holds (x.sshiftRight k) := by
  intro i hi
  by_cases hk : k + i < w
  · simpa [Masks.ashr, BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega, hk] using
      hx (k + i) hk
  · simpa [Masks.ashr, BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega,
      hk, BitVec.msb_eq_getLsbD_last] using hx (w - 1) (by omega)

/-- Every out-of-range logical shift is equivalent to shifting by `w`.
For sign-filling right shift the last distinct amount is already `w - 1`. -/
theorem shift_clamp_sound (x : BitVec w) (k : Nat) :
    x <<< min k w = x <<< k ∧ x >>> min k w = x >>> k ∧
      x.sshiftRight (min k (w - 1)) = x.sshiftRight k := by
  have hl : x <<< min k w = x <<< k := by
    by_cases h : k ≤ w
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), BitVec.shiftLeft_eq_zero (Nat.le_refl w),
        BitVec.shiftLeft_eq_zero (by omega : w ≤ k)]
  have hr : x >>> min k w = x >>> k := by
    by_cases h : k ≤ w
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), BitVec.ushiftRight_eq_zero (Nat.le_refl w),
        BitVec.ushiftRight_eq_zero (by omega : w ≤ k)]
  refine ⟨hl, hr, ?_⟩
  by_cases h : k ≤ w - 1
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hz : i = 0
    · have hlast : w - 1 < w := by omega
      have hk : ¬ k < w := by omega
      simp [BitVec.getLsbD_sshiftRight, hz, hlast, hk, BitVec.msb_eq_getLsbD_last]
    · simp [BitVec.getLsbD_sshiftRight, show ¬ w - 1 + i < w by omega,
        show ¬ k + i < w by omega]

-- These are the per-bit permutations of Rust's extract-and-concat rotate.
def Masks.rol (a : Masks w) (k : Nat) : Masks w := ⟨a.zero.rotateLeft k, a.one.rotateLeft k⟩
def Masks.ror (a : Masks w) (k : Nat) : Masks w := ⟨a.zero.rotateRight k, a.one.rotateRight k⟩

theorem rol_sound {a : Masks w} {x : BitVec w} (hw : 0 < w) (hx : a.Holds x) (k : Nat) :
    (a.rol k).Holds (x.rotateLeft k) := by
  intro i hi
  simp only [Masks.rol, ← BitVec.rotateLeft_mod_eq_rotateLeft (r := k)]
  have hk := Nat.mod_lt k hw
  by_cases h : i < k % w
  · simpa only [BitVec.getLsbD_rotateLeft_of_le hk, h, ite_true] using
      hx (w - k % w + i) (by omega)
  · simpa only [BitVec.getLsbD_rotateLeft_of_le hk, h, ite_false, hi, decide_true, Bool.true_and] using
      hx (i - k % w) (by omega)

theorem ror_sound {a : Masks w} {x : BitVec w} (hw : 0 < w) (hx : a.Holds x) (k : Nat) :
    (a.ror k).Holds (x.rotateRight k) := by
  intro i hi
  simp only [Masks.ror, ← BitVec.rotateRight_mod_eq_rotateRight (r := k)]
  have hk := Nat.mod_lt k hw
  by_cases h : i < w - k % w
  · simpa only [BitVec.getLsbD_rotateRight_of_lt hk, h, ite_true] using
      hx (k % w + i) (by omega)
  · simpa only [BitVec.getLsbD_rotateRight_of_lt hk, h, ite_false, hi, decide_true, Bool.true_and] using
      hx (i - (w - k % w)) (by omega)

theorem zext_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (v : Nat) :
    (a.zext v).Holds (x.zeroExtend v) := by
  intro i hi
  by_cases hw : i < w
  · simpa [Masks.zext, BitVec.zeroExtend, lowMask, hi, hw] using hx i hw
  · have hout : ∀ t : BitVec w, t.getLsbD i = false := fun t =>
      BitVec.getLsbD_of_ge t _ (by omega)
    simp [Masks.zext, BitVec.zeroExtend, lowMask, hi, hout]

theorem sext_sound {a : Masks w} {x : BitVec w} (hw : 0 < w) (hx : a.Holds x) (v : Nat) :
    (a.sext v).Holds (x.signExtend v) := by
  intro i hi
  by_cases hw' : i < w
  · simpa only [Masks.sext, BitVec.getLsbD_signExtend, hi, hw', decide_true, Bool.true_and,
      ite_true] using hx i hw'
  · simpa only [Masks.sext, BitVec.getLsbD_signExtend, hi, hw', decide_true, Bool.true_and,
      ite_false, BitVec.msb_eq_getLsbD_last] using hx (w - 1) (by omega)

theorem extract_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (lo v : Nat) :
    (a.extract lo v).Holds (x.extractLsb' lo v) := by
  intro i hi
  by_cases hw : lo + i < w
  · simpa [Masks.extract, hi] using hx (lo + i) hw
  · have hout : ∀ t : BitVec w, t.getLsbD (lo + i) = false := fun t =>
      BitVec.getLsbD_of_ge t _ (by omega)
    simp [Masks.extract, hi, hout]

theorem trunc_sound {a : Masks w} {x : BitVec w} (hx : a.Holds x) (v : Nat) :
    (a.extract 0 v).Holds (x.truncate v) := by
  have h := extract_sound hx 0 v
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb] at h
  simpa [BitVec.truncate] using h

/-- Bitwise order, stronger than numeric order and inherited by every prefix. -/
def BitLe (a b : BitVec w) : Prop :=
  ∀ i, i < w → a.getLsbD i = true → b.getLsbD i = true

private theorem carry_mono {a b x y : BitVec w} {c d : Bool}
    (ha : BitLe a x) (hb : BitLe b y) (hc : c = true → d = true) (i : Nat) (hi : i ≤ w) :
    BitVec.carry i a b c = true → BitVec.carry i x y d = true := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [BitVec.carry_succ, BitVec.carry_succ]
    have h1 := ha i (by omega)
    have h2 := hb i (by omega)
    have h3 := ih (by omega)
    simp only [Bool.atLeastTwo, Bool.or_eq_true, Bool.and_eq_true]
    rintro ((⟨a, b⟩ | ⟨a, c⟩) | ⟨b, c⟩)
    · exact Or.inl (Or.inl ⟨h1 a, h2 b⟩)
    · exact Or.inl (Or.inr ⟨h1 a, h3 c⟩)
    · exact Or.inr ⟨h2 b, h3 c⟩

private theorem eq_of_bool_between {l x h : Bool}
    (hl : l = true → x = true) (hh : x = true → h = true) (he : l = h) : x = l := by
  subst h
  cases l <;> cases x <;> first | rfl | exact hl rfl | exact (hh rfl).symm

private theorem masks_extremes {a : Masks w} {x : BitVec w} (hx : a.Holds x) :
    BitLe a.one x ∧ BitLe x (~~~a.zero) := by
  constructor
  · intro i hi
    exact (hx i hi).2
  · intro i hi ht
    have hz := (hx i hi).1
    cases h : a.zero.getLsbD i <;> simp_all

private def addIn (a b : BitVec w) (c : Bool) : BitVec w := a + b + (BitVec.ofBool c).setWidth w

/-- The mask formula in `arithmetic::sum`. Only the low `w` bits of Rust's
64-bit wrapping sums and complements are used by the transfer. -/
def Masks.adc (a b : Masks w) (cmin cmax : Bool) : Masks w :=
  let amin := a.one
  let bmin := b.one
  let amax := ~~~a.zero
  let bmax := ~~~b.zero
  let min := addIn amin bmin cmin
  let max := addIn amax bmax cmax
  let carry_min := min ^^^ amin ^^^ bmin
  let carry_max := max ^^^ amax ^^^ bmax
  let known := ~~~(carry_min ^^^ carry_max) &&& (a.zero ||| a.one) &&& (b.zero ||| b.one)
  ⟨~~~min &&& known, min &&& known⟩

private theorem carry_mask_bit (a b : BitVec w) (c : Bool) {i : Nat} (hi : i < w) :
    (addIn a b c ^^^ a ^^^ b).getLsbD i = BitVec.carry i a b c := by
  simp only [BitVec.getLsbD_xor, addIn, BitVec.getLsbD_add_add_bool hi]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases BitVec.carry i a b c <;> rfl

private theorem known_eq {a : Masks w} {x : BitVec w} (h : a.Holds x) {i : Nat} (hi : i < w)
    (hk : a.zero.getLsbD i = true ∨ a.one.getLsbD i = true) :
    x.getLsbD i = a.one.getLsbD i := by
  have ⟨h0, h1⟩ := h i hi
  rcases hk with h | h
  · cases h' : a.one.getLsbD i <;> simp_all
  · simp [h, h1 h]

theorem adc_sound {a b : Masks w} {x y : BitVec w} {cmin c cmax : Bool}
    (hx : a.Holds x) (hy : b.Holds y) (hmin : cmin = true → c = true)
    (hmax : c = true → cmax = true) : (a.adc b cmin cmax).Holds (addIn x y c) := by
  intro i hi
  have hcarry :
      ((addIn a.one b.one cmin ^^^ a.one ^^^ b.one) ^^^
        (addIn (~~~a.zero) (~~~b.zero) cmax ^^^ ~~~a.zero ^^^ ~~~b.zero)).getLsbD i =
        (BitVec.carry i a.one b.one cmin ^^ BitVec.carry i (~~~a.zero) (~~~b.zero) cmax) := by
    rw [BitVec.getLsbD_xor, carry_mask_bit _ _ _ hi, carry_mask_bit _ _ _ hi]
  simp only [Masks.adc, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
    hi, decide_true, Bool.true_and, hcarry, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', bne_eq_false_iff_eq]
  have heq (hc : BitVec.carry i a.one b.one cmin = BitVec.carry i (~~~a.zero) (~~~b.zero) cmax)
      (ha : a.zero.getLsbD i = true ∨ a.one.getLsbD i = true)
      (hb : b.zero.getLsbD i = true ∨ b.one.getLsbD i = true) :
      (addIn x y c).getLsbD i = (addIn a.one b.one cmin).getLsbD i := by
    have hxl := masks_extremes hx
    have hyl := masks_extremes hy
    have hcarry := eq_of_bool_between (carry_mono hxl.1 hyl.1 hmin i (by omega))
      (carry_mono hxl.2 hyl.2 hmax i (by omega)) hc
    simp only [addIn, BitVec.getLsbD_add_add_bool hi, known_eq hx hi ha, known_eq hy hi hb, hcarry]
  constructor <;> rintro ⟨h, ⟨⟨hc, ha⟩, hb⟩⟩ <;> exact (heq hc ha hb).trans h

theorem add_sound {a b : Masks w} {x y : BitVec w} (hx : a.Holds x) (hy : b.Holds y) :
    (a.adc b false false).Holds (x + y) := by
  simpa [addIn] using adc_sound hx hy (c := false) id id

/-! The interval operations are over mathematical integers: unsigned bounds
and unsigned `toNat` are embedded without loss. This also lets us reason about
Rust's checked `±1` before showing that a witness precludes overflow. -/

structure Interval where
  lo : Int
  hi : Int

def Interval.Holds (a : Interval) (x : Int) : Prop := a.lo ≤ x ∧ x ≤ a.hi
def Interval.join (a b : Interval) : Interval := ⟨min a.lo b.lo, max a.hi b.hi⟩
def Interval.meet (a b : Interval) : Interval := ⟨max a.lo b.lo, min a.hi b.hi⟩

theorem interval_join_sound {a b : Interval} {x : Int} :
    a.Holds x ∨ b.Holds x → (a.join b).Holds x := by
  simp only [Interval.Holds, Interval.join]
  rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
  · exact ⟨Int.le_trans (Int.min_le_left ..) ha, Int.le_trans hb (Int.le_max_left ..)⟩
  · exact ⟨Int.le_trans (Int.min_le_right ..) ha, Int.le_trans hb (Int.le_max_right ..)⟩

theorem interval_meet_iff {a b : Interval} {x : Int} :
    (a.meet b).Holds x ↔ a.Holds x ∧ b.Holds x := by
  simp only [Interval.Holds, Interval.meet, Int.max_le, Int.le_min]
  constructor
  · rintro ⟨⟨al, bl⟩, ⟨ah, bh⟩⟩
    exact ⟨⟨al, ah⟩, ⟨bl, bh⟩⟩
  · rintro ⟨⟨al, ah⟩, ⟨bl, bh⟩⟩
    exact ⟨⟨al, bl⟩, ⟨ah, bh⟩⟩

def Masks.join (a b : Masks w) : Masks w := ⟨a.zero &&& b.zero, a.one &&& b.one⟩
def Masks.meet (a b : Masks w) : Masks w := ⟨a.zero ||| b.zero, a.one ||| b.one⟩

theorem masks_join_sound {a b : Masks w} {x : BitVec w} :
    a.Holds x ∨ b.Holds x → (a.join b).Holds x := by
  rintro (h | h) i hi <;> simp only [Masks.join, BitVec.getLsbD_and, Bool.and_eq_true]
  · exact ⟨fun z => (h i hi).1 z.1, fun o => (h i hi).2 o.1⟩
  · exact ⟨fun z => (h i hi).1 z.2, fun o => (h i hi).2 o.2⟩

theorem masks_meet_iff {a b : Masks w} {x : BitVec w} :
    (a.meet b).Holds x ↔ a.Holds x ∧ b.Holds x := by
  simp only [Masks.Holds, Masks.meet, BitVec.getLsbD_or, Bool.or_eq_true]
  constructor
  · intro h
    exact ⟨fun i hi => ⟨fun z => (h i hi).1 (.inl z), fun o => (h i hi).2 (.inl o)⟩,
      fun i hi => ⟨fun z => (h i hi).1 (.inr z), fun o => (h i hi).2 (.inr o)⟩⟩
  · rintro ⟨ha, hb⟩ i hi
    exact ⟨fun h => h.elim (ha i hi).1 (hb i hi).1, fun h => h.elim (ha i hi).2 (hb i hi).2⟩

/-- The product's semantics before exact normalization; inconsistent values
denote the empty set, i.e. `None` after normalization. -/
structure Value (w : Nat) where
  u : Interval
  s : Interval
  masks : Masks w

def Value.Holds (a : Value w) (x : BitVec w) : Prop :=
  a.u.Holds x.toNat ∧ a.s.Holds x.toInt ∧ a.masks.Holds x

def Value.join (a b : Value w) : Value w := ⟨a.u.join b.u, a.s.join b.s, a.masks.join b.masks⟩
def Value.meet (a b : Value w) : Value w := ⟨a.u.meet b.u, a.s.meet b.s, a.masks.meet b.masks⟩
def Value.restrictU (a : Value w) (bounds : Interval) : Value w := { a with u := a.u.meet bounds }
def Value.restrictS (a : Value w) (bounds : Interval) : Value w := { a with s := a.s.meet bounds }

theorem join_sound {a b : Value w} {x : BitVec w} :
    a.Holds x ∨ b.Holds x → (a.join b).Holds x := by
  rintro (⟨hu, hs, hm⟩ | ⟨hu, hs, hm⟩)
  · exact ⟨interval_join_sound (.inl hu), interval_join_sound (.inl hs), masks_join_sound (.inl hm)⟩
  · exact ⟨interval_join_sound (.inr hu), interval_join_sound (.inr hs), masks_join_sound (.inr hm)⟩

theorem meet_iff {a b : Value w} {x : BitVec w} :
    (a.meet b).Holds x ↔ a.Holds x ∧ b.Holds x := by
  simp only [Value.Holds, Value.meet, interval_meet_iff, masks_meet_iff]
  constructor
  · rintro ⟨⟨au, bu⟩, ⟨as, bs⟩, ⟨am, bm⟩⟩
    exact ⟨⟨au, as, am⟩, ⟨bu, bs, bm⟩⟩
  · rintro ⟨⟨au, as, am⟩, ⟨bu, bs, bm⟩⟩
    exact ⟨⟨au, bu⟩, ⟨as, bs⟩, ⟨am, bm⟩⟩

theorem restrict_u_iff {a : Value w} {bounds : Interval} {x : BitVec w} :
    (a.restrictU bounds).Holds x ↔ a.Holds x ∧ bounds.Holds x.toNat := by
  simp only [Value.Holds, Value.restrictU, interval_meet_iff]
  constructor
  · rintro ⟨⟨hu, h⟩, hs, hm⟩
    exact ⟨⟨hu, hs, hm⟩, h⟩
  · rintro ⟨⟨hu, hs, hm⟩, h⟩
    exact ⟨⟨hu, h⟩, hs, hm⟩

theorem restrict_s_iff {a : Value w} {bounds : Interval} {x : BitVec w} :
    (a.restrictS bounds).Holds x ↔ a.Holds x ∧ bounds.Holds x.toInt := by
  simp only [Value.Holds, Value.restrictS, interval_meet_iff]
  constructor
  · rintro ⟨hu, ⟨hs, h⟩, hm⟩
    exact ⟨⟨hu, hs, hm⟩, h⟩
  · rintro ⟨⟨hu, hs, hm⟩, h⟩
    exact ⟨hu, ⟨hs, h⟩, hm⟩

def ordered (strict : Bool) (x y : Int) : Bool :=
  if strict then decide (x < y) else decide (x ≤ y)

def offset (strict : Bool) : Int := if strict then 1 else 0

private theorem ordered_iff {strict : Bool} {x y : Int} :
    ordered strict x y = true ↔ x + offset strict ≤ y := by
  cases strict <;> simp [ordered, offset] <;> omega

private theorem ordered_complement {strict : Bool} {x y : Int} :
    ordered strict x y = false ↔ ordered (!strict) y x = true := by
  cases strict <;> simp [ordered] <;> omega

/-- `transfer::order`: a known result from separated endpoints, or top. -/
def orderedFlag (strict : Bool) (a b : Interval) : Option Bool :=
  if ordered strict a.hi b.lo then some true
  else if ordered strict a.lo b.hi then none else some false

theorem ordered_flag_sound {strict : Bool} {a b : Interval} {x y : Int}
    (hx : a.Holds x) (hy : b.Holds y) :
    ∀ result, orderedFlag strict a b = some result → ordered strict x y = result := by
  intro result
  unfold orderedFlag
  split
  · intro h
    injection h with h
    subst result
    rename_i h
    have h := ordered_iff.mp h
    exact ordered_iff.mpr (by have := hx.2; have := hy.1; omega)
  · split
    · simp
    · intro h
      injection h with h
      subst result
      rename_i h
      have hr : ordered strict a.lo b.hi = false := by
        cases he : ordered strict a.lo b.hi
        · rfl
        · exact False.elim (h he)
      have hr := ordered_iff.mp (ordered_complement.mp hr)
      exact ordered_complement.mpr (ordered_iff.mpr (by have := hx.1; have := hy.2; omega))

def projected (strict : Bool) (a b : Interval) : Interval × Interval :=
  (⟨a.lo, min a.hi (b.hi - offset strict)⟩, ⟨max b.lo (a.lo + offset strict), b.hi⟩)

theorem ordered_project_sound {strict : Bool} {a b machine : Interval} {x y : Int}
    (hx : a.Holds x) (hy : b.Holds y) (h : ordered strict x y = true)
    (hal : machine.Holds a.lo) (hbh : machine.Holds b.hi) :
    (projected strict a b).1.Holds x ∧ (projected strict a b).2.Holds y ∧
      machine.Holds (b.hi - offset strict) ∧ machine.Holds (a.lo + offset strict) := by
  have h := ordered_iff.mp h
  have ho : 0 ≤ offset strict := by cases strict <;> decide
  simp only [Interval.Holds] at hx hy hal hbh
  simp only [projected, Interval.Holds, Int.le_min, Int.max_le]
  omega

def coord (signed : Bool) (x : BitVec w) : Int := if signed then x.toInt else x.toNat
def Value.bounds (a : Value w) (signed : Bool) : Interval := if signed then a.s else a.u
def Value.restrict (a : Value w) (signed : Bool) (bounds : Interval) : Value w :=
  if signed then a.restrictS bounds else a.restrictU bounds

def comparison (signed strict : Bool) (x y : BitVec w) : Bool :=
  if signed then if strict then x.slt y else x.sle y else if strict then x.ult y else x.ule y

private theorem comparison_eq (signed strict : Bool) (x y : BitVec w) :
    comparison signed strict x y = ordered strict (coord signed x) (coord signed y) := by
  cases signed <;> cases strict <;>
    simp [comparison, ordered, coord, BitVec.slt_eq_decide, BitVec.sle_eq_decide,
      BitVec.ult_eq_decide, BitVec.ule_eq_decide]

private theorem holds_bounds {a : Value w} {x : BitVec w} (h : a.Holds x) (signed : Bool) :
    (a.bounds signed).Holds (coord signed x) := by
  cases signed
  · exact h.1
  · exact h.2.1

private theorem restrict_iff {a : Value w} {bounds : Interval} {x : BitVec w} (signed : Bool) :
    (a.restrict signed bounds).Holds x ↔ a.Holds x ∧ bounds.Holds (coord signed x) := by
  cases signed
  · exact restrict_u_iff
  · exact restrict_s_iff

theorem comparison_flag_sound {a b : Value w} {x y : BitVec w} (hx : a.Holds x) (hy : b.Holds y)
    (signed strict : Bool) {result : Bool}
    (h : orderedFlag strict (a.bounds signed) (b.bounds signed) = some result) :
    comparison signed strict x y = result := by
  rw [comparison_eq]
  exact ordered_flag_sound (holds_bounds hx signed) (holds_bounds hy signed) result h

def orderedBranch (machine : Interval) (signed strict : Bool) (a b : Value w) :
    Option (Value w × Value w) :=
  let l := a.bounds signed
  let r := b.bounds signed
  let lo := l.lo + offset strict
  let hi := r.hi - offset strict
  if machine.lo ≤ lo ∧ lo ≤ machine.hi ∧ machine.lo ≤ hi ∧ hi ≤ machine.hi then
    let (a', b') := projected strict l r
    some (a.restrict signed a', b.restrict signed b')
  else none

def branch (machine : Interval) (signed strict truth : Bool) (a b : Value w) :
    Option (Value w × Value w) :=
  if truth then orderedBranch machine signed strict a b
  else (orderedBranch machine signed (!strict) b a).map Prod.swap

private theorem ordered_branch_sound
    {a b : Value w} {x y : BitVec w} {machine : Interval} {signed strict : Bool}
    (hx : a.Holds x) (hy : b.Holds y) (h : ordered strict (coord signed x) (coord signed y) = true)
    (ha : machine.Holds (a.bounds signed).lo) (hb : machine.Holds (b.bounds signed).hi) :
    ∃ a' b', orderedBranch machine signed strict a b = some (a', b') ∧ a'.Holds x ∧ b'.Holds y := by
  have ⟨hl, hr, hhi, hlo⟩ := ordered_project_sound (holds_bounds hx signed) (holds_bounds hy signed)
    h ha hb
  have hchecked := And.intro hlo.1 (And.intro hlo.2 hhi)
  refine ⟨_, _, ?_, (restrict_iff signed).mpr ⟨hx, hl⟩, (restrict_iff signed).mpr ⟨hy, hr⟩⟩
  unfold orderedBranch
  exact ite_eq_left hchecked

/-- Both projections preserve the actual operand pair on either arm of all
four comparisons. Endpoint representability also rules out returning bottom
via a checked subtraction/addition when the arm has a concrete witness. -/
theorem branch_sound {a b : Value w} {x y : BitVec w} {machine : Interval}
    (hx : a.Holds x) (hy : b.Holds y) (signed strict truth : Bool)
    (h : comparison signed strict x y = truth)
    (ha : machine.Holds (a.bounds signed).lo ∧ machine.Holds (a.bounds signed).hi)
    (hb : machine.Holds (b.bounds signed).lo ∧ machine.Holds (b.bounds signed).hi) :
    ∃ a' b', branch machine signed strict truth a b = some (a', b') ∧ a'.Holds x ∧ b'.Holds y := by
  rw [comparison_eq] at h
  cases truth
  · have ⟨b', a', he, hl, hr⟩ := ordered_branch_sound hy hx (ordered_complement.mp h) hb.1 ha.2
    exact ⟨a', b', by simp [branch, he], hr, hl⟩
  · exact ordered_branch_sound hx hy h ha.1 hb.2

/-- An exact semantic model of `reduce`'s per-sign-half construction, once
the least/greatest matching endpoint search has supplied `first` and `last`.
`cut` is the index just above the highest bit on which they differ (zero
for equal endpoints); `lowMask w cut` is Rust's `varying` mask. -/
def reduceHalf (a : Value w) (first last : BitVec w) (cut : Nat) : Value w :=
  let fixed := ~~~(lowMask w cut)
  ⟨⟨first.toNat, last.toNat⟩, ⟨first.toInt, last.toInt⟩,
    a.masks.meet ⟨fixed &&& ~~~first, fixed &&& first⟩⟩

private theorem interval_prefix {first last x : BitVec w} {cut i : Nat}
    (hl : first.toNat ≤ x.toNat) (hr : x.toNat ≤ last.toNat)
    (hx : (first ^^^ last).toNat < 2 ^ cut) (hi : cut ≤ i) :
    first.getLsbD i = x.getLsbD i := by
  have hd : (first ^^^ last) >>> i = 0#w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  rw [BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff] at hd
  have hd := congrArg BitVec.toNat hd
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hd
  have hdiv : first.toNat / 2 ^ i = x.toNat / 2 ^ i := by
    exact Nat.le_antisymm (Nat.div_le_div_right hl)
      (Nat.le_trans (Nat.div_le_div_right hr) (Nat.le_of_eq hd.symm))
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hdiv]

theorem reduce_half_sound {a : Value w} {first last x : BitVec w} {cut : Nat}
    (hx : a.Holds x) (hl : first.toNat ≤ x.toNat) (hr : x.toNat ≤ last.toNat)
    (hsl : first.msb = x.msb) (hsr : last.msb = x.msb)
    (hcut : (first ^^^ last).toNat < 2 ^ cut) : (reduceHalf a first last cut).Holds x := by
  have hu : (⟨(first.toNat : Int), last.toNat⟩ : Interval).Holds x.toNat := by
    exact ⟨Int.ofNat_le.mpr hl, Int.ofNat_le.mpr hr⟩
  refine ⟨hu, ?_, masks_meet_iff.mpr ⟨hx.2.2, ?_⟩⟩
  · change first.toInt ≤ x.toInt ∧ x.toInt ≤ last.toInt
    simp only [BitVec.toInt_eq_msb_cond, hsl, hsr]
    cases x.msb <;> simp <;> omega
  · intro i hi
    by_cases h : i < cut
    · simp [lowMask, h, hi]
    · have hb := interval_prefix hl hr hcut (by omega : cut ≤ i)
      simp only [lowMask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, h, decide_false, Bool.not_false]
      rw [← hb]
      cases first.getLsbD i <;> decide

theorem reduce_half_descends {a : Value w} {first last x : BitVec w} {cut : Nat}
    (hfirst : a.Holds first) (hlast : a.Holds last) (h : (reduceHalf a first last cut).Holds x) :
    a.Holds x := by
  have ⟨hu, hs, hm⟩ := h
  exact ⟨⟨Int.le_trans hfirst.1.1 hu.1, Int.le_trans hu.2 hlast.1.2⟩,
    ⟨Int.le_trans hfirst.2.1.1 hs.1, Int.le_trans hs.2 hlast.2.1.2⟩,
    (masks_meet_iff.mp hm).1⟩

/-- The low `k` bits are zero; beyond the source width the bits are already zero. -/
def LowZero (x : BitVec w) (k : Nat) : Prop :=
  x.setWidth k = 0

theorem low_zero_iff_dvd {x : BitVec w} {k : Nat} : LowZero x k ↔ 2 ^ k ∣ x.toNat := by
  constructor
  · intro h
    have hmod := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_zero_of_dvd h

/-- The offset is its width-`w` residue, so this also covers encoded negative
displacements. A modular wrap cannot introduce a nonzero low bit. -/
theorem stack_add_low_zero {sp delta : BitVec w} {j k : Nat}
    (hsp : LowZero sp k) (hdelta : 2 ^ j ∣ delta.toNat) (hjk : j ≤ k) :
    LowZero (sp + delta) j := by
  apply low_zero_iff_dvd.mpr
  rw [BitVec.toNat_add]
  have hsum : 2 ^ j ∣ sp.toNat + delta.toNat :=
    Nat.dvd_add (Nat.dvd_trans (Nat.pow_dvd_pow 2 hjk) (low_zero_iff_dvd.mp hsp)) hdelta
  by_cases hjw : j ≤ w
  · apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hjw)]
    exact Nat.mod_eq_zero_of_dvd hsum
  · rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hsum)]
    exact Nat.dvd_zero _

/-- ARM7TDMI rotates the loaded bus word by `8 * (EA & 3)`; this models just
the rotate, not the memory access or its alignment/fault semantics. -/
def arm7WordRotate (word address : BitVec 32) : BitVec 32 :=
  word.rotateRight (((address &&& 3) <<< (3 : Nat)).toNat)

theorem arm7_aligned_word_rotate_identity {address : BitVec 32} {j : Nat} (word : BitVec 32)
    (haddr : LowZero address j) (hj : 2 ≤ j) :
    arm7WordRotate word address = word := by
  have hmask : address &&& 3 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change address.toNat &&& (2 ^ 2 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hj) (low_zero_iff_dvd.mp haddr))
  rw [arm7WordRotate, hmask]
  change word.rotateRight 0 = word
  rw [BitVec.rotateRight_def, Nat.zero_mod, Nat.sub_zero, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_eq_zero (Nat.le_refl 32), BitVec.or_zero]

theorem arm7_stack_word_rotate_identity {sp delta : BitVec 32} {j k : Nat} (word : BitVec 32)
    (hsp : LowZero sp k) (hdelta : 2 ^ j ∣ delta.toNat) (hjk : j ≤ k) (hj : 2 ≤ j) :
    arm7WordRotate word (sp + delta) = word :=
  arm7_aligned_word_rotate_identity word (stack_add_low_zero hsp hdelta hjk) hj

/-! At the environment level, absent facts are top and absent exits are
bottom. Concretizations are predicates over whole states, so correlations
need not be represented abstractly. -/

structure CFG (Block State : Type) where
  initial : Block → State → Prop
  edge : Block → State → Block → State → Prop
  run : Block → State → State → Prop

inductive CFG.ReachableExit (cfg : CFG Block State) : Block → State → Prop
  | initial : cfg.initial b x → cfg.run b x y → cfg.ReachableExit b y
  | step : cfg.ReachableExit a x → cfg.edge a x b y → cfg.run b y z → cfg.ReachableExit b z

def Covers (cfg : CFG Block State) (exits : Block → State → Prop) : Prop :=
  ∀ b x, cfg.ReachableExit b x → exits b x

def rebuild (cfg : CFG Block State) (old : Block → State → Prop) (b : Block) (y : State) : Prop :=
  cfg.initial b y ∨ ∃ a x, old a x ∧ cfg.edge a x b y

def descendingMeet (old next : Block → State → Prop) (b : Block) (x : State) : Prop :=
  old b x ∧ next b x

/-- Seed inclusion and edge closure suffice to establish the initial cover
from the ascending phase. Closure does not assert that every accepted
state is reachable, nor that it will survive a subsequent narrowing. -/
theorem ascending_covers {cfg : CFG Block State} {exits : Block → State → Prop}
    (hclosed : ∀ b x y, rebuild cfg exits b x → cfg.run b x y → exits b y) : Covers cfg exits := by
  intro b y h
  induction h with
  | initial hi hr => exact hclosed _ _ _ (.inl hi) hr
  | step _ he hr ih => exact hclosed _ _ _ (.inr ⟨_, _, ih, he⟩) hr

/-- Every predecessor is collected from the same `old` snapshot. Neither
the entry hull nor block transfer needs to be monotone. The hypothesis is
coverage of *reachable* exits, not closure of a set of spurious states. -/
theorem narrow_preserves {cfg : CFG Block State} {old entries next : Block → State → Prop}
    (hold : Covers cfg old)
    (hmerge : ∀ b x, rebuild cfg old b x → entries b x)
    (heval : ∀ b x y, entries b x → cfg.run b x y → next b y) :
    Covers cfg (descendingMeet old next) ∧
      (∀ b x, descendingMeet old next b x → old b x) := by
  constructor
  · intro b x hr
    refine ⟨hold b x hr, ?_⟩
    cases hr with
    | initial hi hr => exact heval _ _ _ (hmerge _ _ (.inl hi)) hr
    | step hp he hr => exact heval _ _ _ (hmerge _ _ (.inr ⟨_, _, hold _ _ hp, he⟩)) hr
  · exact fun _ _ h => h.1

/-- The projected scalar interval is a consequence of a scoped return claim,
not of its precondition alone. The caller needs facts about the actual entry
divisor; this does not constrain a post-call divisor register. -/
theorem guarded_return_bound {w : Nat} {result divisor : BitVec w} {min max : Nat}
    (post : min ≤ divisor.toNat → result.toNat < divisor.toNat)
    (guard : min ≤ divisor.toNat) (upper : divisor.toNat ≤ max) :
    result.toNat ≤ max - 1 := by
  have lt := post guard
  omega

end IRAbstract
