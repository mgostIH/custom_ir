namespace IRRewrite.Proofs

private theorem signed_shift_pair {w n : Nat} (x : BitVec w) (hn : 0 < n) (hnw : n ≤ w) :
    (x <<< (w - n)).sshiftRight (w - n) = (x.truncate n).signExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi,
    show ¬ w ≤ i by omega, decide_false, decide_true, Bool.not_false, Bool.true_and]
  by_cases h : i < n
  · simp [h, show w - n + i < w by omega, show ¬ w - n + i < w - n by omega,
      show w - n + i - (w - n) = i by omega, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_eq_getElem hi]
  · rw [ite_eq_right (show ¬ w - n + i < w by omega), ite_eq_right h,
      BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp [show w - 1 < w by omega, show ¬ w - 1 < w - n by omega,
      show w - 1 - (w - n) = n - 1 by omega, show n - 1 < n by omega,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_eq_getElem (show n - 1 < w by omega)]

theorem idiom_signed_byte_16 : IRRewrite.idiom_signed_byte_16 :=
  fun x => signed_shift_pair x (n := 8) (by decide) (by decide)
theorem idiom_signed_byte_32 : IRRewrite.idiom_signed_byte_32 :=
  fun x => signed_shift_pair x (n := 8) (by decide) (by decide)
theorem idiom_signed_half_32 : IRRewrite.idiom_signed_half_32 :=
  fun x => signed_shift_pair x (n := 16) (by decide) (by decide)
theorem idiom_signed_byte_64 : IRRewrite.idiom_signed_byte_64 :=
  fun x => signed_shift_pair x (n := 8) (by decide) (by decide)
theorem idiom_signed_half_64 : IRRewrite.idiom_signed_half_64 :=
  fun x => signed_shift_pair x (n := 16) (by decide) (by decide)

private theorem small_scale_fits {w k c : Nat} (h : k < w) (hc : c < 2 ^ (k + 1)) :
    c < 2 ^ w :=
  Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) h)

private theorem two_pow_literal (w k : Nat) : BitVec.twoPow w k = BitVec.ofNat w (2 ^ k) :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem shift_add_mul {w : Nat} (x : BitVec w) (k : Nat) :
    (x <<< k) + x = x * BitVec.ofNat w (2 ^ k + 1) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, two_pow_literal, BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]

private theorem nat_shift_amount {w k : Nat} (h : k < w) (x : BitVec w) :
    x <<< BitVec.ofNat w k = x <<< k := by
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self)]

private theorem mul_coeff_add {w : Nat} (x : BitVec w) (c : Nat) :
    x * BitVec.ofNat w c + x = x * BitVec.ofNat w (c + 1) := by
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]

theorem idiom_shift_add_3 : IRRewrite.idiom_shift_add_3 := by
  intro w x _ _ hw
  refine ⟨small_scale_fits hw (by decide), ?_⟩
  rw [nat_shift_amount hw]
  exact shift_add_mul x 1

theorem idiom_shift_add_5 : IRRewrite.idiom_shift_add_5 := by
  intro w x _ _ _ hw
  refine ⟨small_scale_fits hw (by decide), ?_⟩
  rw [nat_shift_amount hw]
  exact shift_add_mul x 2

theorem idiom_shift_add_9 : IRRewrite.idiom_shift_add_9 := by
  intro w x _ _ _ hw
  refine ⟨small_scale_fits hw (by decide), ?_⟩
  rw [nat_shift_amount hw]
  exact shift_add_mul x 3

theorem idiom_shift_add_11 : IRRewrite.idiom_shift_add_11 := by
  intro w x _ _ _ hw
  refine ⟨small_scale_fits hw (by decide), ?_⟩
  rw [nat_shift_amount (show 1 < w by omega), BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
  rw [two_pow_literal, ← BitVec.ofNat_mul]
  exact mul_coeff_add x 10

theorem idiom_shift_sub_11 : IRRewrite.idiom_shift_sub_11 := by
  intro w x _ _ _ _ hw
  refine ⟨small_scale_fits hw (by decide), ?_⟩
  rw [nat_shift_amount (show 2 < w by omega), BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
  rw [two_pow_literal, ← BitVec.ofNat_mul]
  calc
    _ = (x * BitVec.ofNat w 11 + x) - x := by rw [mul_coeff_add]
    _ = _ := BitVec.add_sub_cancel _ _

theorem idiom_shift_chain : IRRewrite.idiom_shift_chain := by
  intro w k j x _ _ _ hk _ hj hkj
  have hsum : k + j < 2 ^ w := Nat.lt_trans hkj Nat.lt_two_pow_self
  simpa only [BitVec.shiftLeft_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hsum] using (BitVec.shiftLeft_add x k j).symm

theorem idiom_shift_mul : IRRewrite.idiom_shift_mul := by
  intro w c k x _ _ _ _ _ hk
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt hk, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]

private theorem ashr_sign_mask {w : Nat} (x : BitVec w) :
    x.sshiftRight (w - 1) = if x.msb then BitVec.allOnes w else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  by_cases h : i = 0
  · subst i
    rw [Nat.add_zero, ite_eq_left (show w - 1 < w by omega), ← BitVec.msb_eq_getLsbD_last]
    cases x.msb <;> simp [hi, show ¬ w ≤ 0 by omega]
  · rw [ite_eq_right (show ¬ w - 1 + i < w by omega)]
    cases x.msb <;> simp [hi, show ¬ w ≤ i by omega]

private theorem lshr_top_after_ashr {w : Nat} (x : BitVec w) :
    x.sshiftRight (w - 1) >>> (w - 1) = x >>> (w - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  by_cases h : i = 0
  · subst i
    simp [← BitVec.msb_eq_getLsbD_last]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

private theorem tdiv_bias (a d : Int) (hd : 0 < d) :
    (a + (if a < 0 then d - 1 else 0)) / d = a.tdiv d := by
  by_cases ha : a < 0
  · have ht : a.tdiv d = -((-a).tdiv d) := by simp
    rw [ite_eq_left ha, ht, Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ -a by omega)]
    have hb := (Int.ediv_eq_iff_of_pos hd).mp (rfl : (-a) / d = (-a) / d)
    apply (Int.ediv_eq_iff_of_pos hd).mpr
    rw [Int.neg_mul]
    omega
  · rw [ite_eq_right ha, Int.add_zero, Int.tdiv_eq_ediv_of_nonneg (by omega)]

private theorem sdiv_shift_bias {w k : Nat} (x bias : BitVec w) (hw : 0 < w)
    (hd : (BitVec.ofNat w (2 ^ k)).toInt = (2 : Int) ^ k)
    (hb : bias.toInt = if x.msb then (2 : Int) ^ k - 1 else 0) :
    (x + bias).sshiftRight k = x.smtSDiv (BitVec.ofNat w (2 ^ k)) := by
  let d := BitVec.ofNat w (2 ^ k)
  change d.toInt = (2 : Int) ^ k at hd
  change _ = x.smtSDiv d
  have hp : 0 < (2 : Int) ^ k := Int.pow_pos (by decide)
  have hz : d ≠ 0#w := by
    intro h
    rw [h, BitVec.toInt_zero] at hd
    omega
  have hn : d ≠ -1#w := by
    intro h
    rw [h, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left hw] at hd
    omega
  have hs : d.msb = false := by simp [BitVec.msb_eq_toInt, hd, show ¬ (2 : Int) ^ k < 0 by omega]
  have hdiv : x.smtSDiv d = x.sdiv d := by
    cases hx : x.msb <;> simp [BitVec.smtSDiv_eq, BitVec.sdiv_eq, BitVec.smtUDiv_eq, hx, hs, hz]
  apply BitVec.eq_of_toInt_eq
  rw [hdiv, BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hn), hd,
    BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_add]
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  have hdhi := BitVec.toInt_lt (x := d)
  rw [hd] at hdhi
  rw [hb, BitVec.msb_eq_toInt]
  simp only [decide_eq_true_eq, Int.natCast_pow]
  -- The bias is nonnegative and only added to negative inputs, so the sum
  -- is representable without signed wraparound.
  have hbound : -(2 : Int) ^ (w - 1) ≤ x.toInt + (if x.toInt < 0 then (2 : Int) ^ k - 1 else 0) ∧
      x.toInt + (if x.toInt < 0 then (2 : Int) ^ k - 1 else 0) < (2 : Int) ^ (w - 1) := by
    split <;> omega
  rw [← Nat.two_pow_pred_add_two_pow_pred hw,
    Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]
  exact tdiv_bias x.toInt ((2 : Int) ^ k) hp

private theorem sdiv_mask_bias {w k : Nat} (x : BitVec w) (hw : 0 < w)
    (hd : (BitVec.ofNat w (2 ^ k)).toInt = (2 : Int) ^ k)
    (hmask : (BitVec.allOnes w >>> (w - k)).toInt = (2 : Int) ^ k - 1) :
    (x + (x.sshiftRight (w - 1) >>> (w - k))).sshiftRight k =
      x.smtSDiv (BitVec.ofNat w (2 ^ k)) := by
  apply sdiv_shift_bias x _ hw hd
  rw [ashr_sign_mask]
  cases x.msb <;> simp [hmask]

theorem idiom_sdiv2_32 : IRRewrite.idiom_sdiv2_32 :=
  fun x => sdiv_mask_bias (k := 1) x (by decide) (by decide) (by decide)
theorem idiom_sdiv4_32 : IRRewrite.idiom_sdiv4_32 :=
  fun x => sdiv_mask_bias (k := 2) x (by decide) (by decide) (by decide)
theorem idiom_sdiv8_32 : IRRewrite.idiom_sdiv8_32 :=
  fun x => sdiv_mask_bias (k := 3) x (by decide) (by decide) (by decide)
theorem idiom_sdiv2_64 : IRRewrite.idiom_sdiv2_64 :=
  fun x => sdiv_mask_bias (k := 1) x (by decide) (by decide) (by decide)
theorem idiom_sdiv4_64 : IRRewrite.idiom_sdiv4_64 :=
  fun x => sdiv_mask_bias (k := 2) x (by decide) (by decide) (by decide)
theorem idiom_sdiv8_64 : IRRewrite.idiom_sdiv8_64 :=
  fun x => sdiv_mask_bias (k := 3) x (by decide) (by decide) (by decide)

theorem idiom_sdiv2_sign_32 : IRRewrite.idiom_sdiv2_sign_32 := by
  intro x
  change (x + (x >>> (31 : Nat))).sshiftRight 1 = _
  rw [← lshr_top_after_ashr x (w := 32)]
  exact idiom_sdiv2_32 x

theorem idiom_sdiv2_sign_64 : IRRewrite.idiom_sdiv2_sign_64 := by
  intro x
  change (x + (x >>> (63 : Nat))).sshiftRight 1 = _
  rw [← lshr_top_after_ashr x (w := 64)]
  exact idiom_sdiv2_64 x

theorem idiom_add_constants : IRRewrite.idiom_add_constants := by
  intro w c d x _ _ _ _ _ _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem idiom_and_constants : IRRewrite.idiom_and_constants := by
  intro w c d x _ _ _ _ _ _
  rw [BitVec.ofNat_and, BitVec.and_assoc]

theorem idiom_or_constants : IRRewrite.idiom_or_constants := by
  intro w c d x _ _ _ _ _ _
  rw [BitVec.ofNat_or, BitVec.or_assoc]

end IRRewrite.Proofs
