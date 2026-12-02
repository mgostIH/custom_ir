namespace IRRewrite.Proofs

theorem eq_self : IRRewrite.eq_self := by intro w a _ _; simp
theorem ne_self : IRRewrite.ne_self := by intro w a _ _; simp
theorem ult_self : IRRewrite.ult_self := by intro w a _ _; simp [BitVec.ult]
theorem ule_self : IRRewrite.ule_self := by intro w a _ _; simp [BitVec.ule]
theorem slt_self : IRRewrite.slt_self := by intro w a _ _; simp [BitVec.slt]
theorem sle_self : IRRewrite.sle_self := by intro w a _ _; simp [BitVec.sle]

theorem eq_zero_xor : IRRewrite.eq_zero_xor := by
  intro w a b _ _; simp only [BitVec.xor_eq_zero_iff]
theorem ne_zero_xor : IRRewrite.ne_zero_xor := by
  intro w a b _ _; simp only [ne_eq, BitVec.xor_eq_zero_iff]
theorem eq_zero_sub : IRRewrite.eq_zero_sub := by intro w a b _ _; simp [BitVec.sub_eq_iff_eq_add]
theorem ne_zero_sub : IRRewrite.ne_zero_sub := by
  intro w a b _ _; simp [ne_eq, BitVec.sub_eq_iff_eq_add]
theorem slt_zero_sign : IRRewrite.slt_zero_sign := by intro w a _ _; rw [BitVec.slt_zero_eq_msb]

-- Only the result flag is one bit. Do not decide the full-width operands.
theorem invert_eq_flag : IRRewrite.invert_eq_flag := by
  intro w a b _ _
  by_cases h : a = b <;> simp [h]

theorem invert_ne_flag : IRRewrite.invert_ne_flag := by
  intro w a b _ _
  by_cases h : a = b <;> simp [h]

theorem sign_of_one_bit : IRRewrite.sign_of_one_bit := by
  intro a; rcases BitVec.eq_zero_or_eq_one a with h | h <;> subst a <;> rfl
theorem not_one_bit_xor : IRRewrite.not_one_bit_xor := fun _ => BitVec.xor_allOnes
theorem and_true : IRRewrite.and_true := fun _ => BitVec.and_allOnes
theorem or_true : IRRewrite.or_true := fun _ => BitVec.or_allOnes
theorem select_condition : IRRewrite.select_condition := by
  intro a; rcases BitVec.eq_zero_or_eq_one a with h | h <;> subst a <;> rfl

theorem select_same : IRRewrite.select_same := by intro w a b _ _; simp
theorem select_false : IRRewrite.select_false := by intro w a b _ _; rfl
theorem select_true : IRRewrite.select_true := by intro w a b _ _; rfl

end IRRewrite.Proofs
