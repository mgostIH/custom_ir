namespace IRRewrite.Proofs

private theorem mips_low_sign_extend (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and, ite_true]

theorem mips_word_add : IRRewrite.mips_word_add := by
  intro a b
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
    mips_low_sign_extend, mips_low_sign_extend]

theorem mips_word_sub : IRRewrite.mips_word_sub := by
  intro a b
  rw [BitVec.truncate_eq_setWidth, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide),
    BitVec.setWidth_neg_of_le (by decide), mips_low_sign_extend, mips_low_sign_extend,
    ← BitVec.sub_eq_add_neg]

theorem mips_word_add_immediate : IRRewrite.mips_word_add_immediate := by
  intro c a hc _
  refine ⟨by omega, ?_⟩
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
    BitVec.setWidth_ofNat_of_le (by decide), mips_low_sign_extend]

theorem mips_wide_flag_eq_zero : IRRewrite.mips_wide_flag_eq_zero := by
  intro x; rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> decide
theorem mips_wide_flag_ne_zero : IRRewrite.mips_wide_flag_ne_zero := by
  intro x; rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> decide
theorem mips_wide_flag_eq_one : IRRewrite.mips_wide_flag_eq_one := by
  intro x; rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> decide
theorem mips_wide_flag_ne_one : IRRewrite.mips_wide_flag_ne_one := by
  intro x; rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> decide
theorem mips_sltiu_wide_flag_one : IRRewrite.mips_sltiu_wide_flag_one := by
  intro x; rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> decide

end IRRewrite.Proofs
