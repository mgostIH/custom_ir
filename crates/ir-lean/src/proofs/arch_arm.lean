namespace IRRewrite.Proofs

theorem arm_aligned_load_rotate : IRRewrite.arm_aligned_load_rotate := by
  intro value count _ h
  unfold FactZero KnownZero at h
  have hzero : count = 0 := (BitVec.and_allOnes (x := count)).symm.trans h
  subst count
  exact rotr_zero 32 value (by decide) (by decide)

theorem arm_word_rotate_multiple : IRRewrite.arm_word_rotate_multiple := by
  intro value count
  change value.rotateRight ((count <<< (5 : Nat)).toNat) = value
  have h : ((count <<< (5 : Nat)).toNat) % 32 = 0 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (count.toNat * 32 % 4294967296) % 32 = 0
    omega
  rw [BitVec.rotateRight_def, h, Nat.sub_zero, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_eq_zero (Nat.le_refl 32), BitVec.or_zero]

theorem thumb_add_carry : IRRewrite.thumb_add_carry := by
  intro a b
  apply congrArg BitVec.ofBool
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.msb_eq_toNat, decide_eq_true_eq, BitVec.ult_iff_toNat_lt, BitVec.toNat_not,
    BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (show 32 ≤ 33 by decide)]
  have ha := a.isLt
  have hb := b.isLt
  omega

private theorem no_borrow_toNat (a b : Nat) :
    1 - (decide (a < b)).toNat = (decide (b ≤ a)).toNat := by
  by_cases h : a < b
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

theorem thumb_sub_no_borrow : IRRewrite.thumb_sub_no_borrow := by
  intro a b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_ofBool, BitVec.msb_eq_toNat,
    BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (show 32 ≤ 33 by decide)]
  have ha := a.isLt
  have hb := b.isLt
  have hc : 4294967296 ≤ (8589934592 - b.toNat + a.toNat) % 8589934592 ↔ a.toNat < b.toNat := by omega
  change 1 - (decide (4294967296 ≤ (8589934592 - b.toNat + a.toNat) % 8589934592)).toNat =
    (decide (b.toNat ≤ a.toNat)).toNat
  simp only [hc]
  exact no_borrow_toNat _ _

theorem thumb_invert_borrow : IRRewrite.thumb_invert_borrow := by
  intro a b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_ofBool]
  exact no_borrow_toNat a.toNat b.toNat

private theorem low_mask {w n : Nat} (x : BitVec w) :
    x &&& BitVec.ofNat w (2 ^ n - 1) = (x.truncate n).zeroExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  rw [Bool.and_comm]

theorem thumb_half_byte_mask : IRRewrite.thumb_half_byte_mask := by
  intro x
  rw [BitVec.and_assoc, ← BitVec.ofNat_and]
  rfl

theorem thumb_half_cast_byte_mask : IRRewrite.thumb_half_cast_byte_mask := by
  intro x
  rw [← low_mask x (n := 16)]
  exact thumb_half_byte_mask x

theorem thumb_byte_cast_half_mask : IRRewrite.thumb_byte_cast_half_mask := by
  intro x
  change (x.zeroExtend 32) &&& BitVec.ofNat 32 (2 ^ 16 - 1) = _
  rw [low_mask]
  change ((x.setWidth 32).setWidth 16).setWidth 32 = x.setWidth 32
  rw [BitVec.setWidth_setWidth (w := 16) (v := 32) (by decide),
    BitVec.setWidth_setWidth (w := 32) (v := 16) (by decide)]

end IRRewrite.Proofs
