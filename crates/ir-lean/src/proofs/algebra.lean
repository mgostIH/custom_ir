namespace IRRewrite.Proofs

theorem xor_commute : IRRewrite.xor_commute := fun _ a b _ _ => BitVec.xor_comm a b
theorem xor_self : IRRewrite.xor_self := fun _ _ _ _ => BitVec.xor_self
theorem xor_zero : IRRewrite.xor_zero := fun _ _ _ _ => BitVec.xor_zero
theorem xor_ones : IRRewrite.xor_ones := fun _ _ _ _ => BitVec.xor_allOnes

theorem xor_cancel : IRRewrite.xor_cancel := by
  intro w a b _ _
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem xor_pair_cancel : IRRewrite.xor_pair_cancel := by
  intro w a b c _ _
  rw [← BitVec.xor_assoc _ b c, BitVec.xor_assoc a b b, BitVec.xor_self, BitVec.xor_zero]

theorem not_not : IRRewrite.not_not := by intro w a _ _; simp
theorem neg_neg : IRRewrite.neg_neg := fun _ _ _ _ => BitVec.neg_neg
theorem add_commute : IRRewrite.add_commute := fun _ a b _ _ => BitVec.add_comm a b
theorem add_zero : IRRewrite.add_zero := fun _ a _ _ => BitVec.add_zero a
theorem sub_zero : IRRewrite.sub_zero := fun _ a _ _ => BitVec.sub_zero a
theorem sub_self : IRRewrite.sub_self := fun _ a _ _ => BitVec.sub_self a
theorem sub_add_cancel : IRRewrite.sub_add_cancel := fun _ a b _ _ => BitVec.add_sub_cancel a b
theorem add_sub_cancel : IRRewrite.add_sub_cancel := fun _ a b _ _ => BitVec.sub_add_cancel a b

theorem sub_then_add : IRRewrite.sub_then_add := by
  intro w a b _ _
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm b, BitVec.sub_add_cancel]

theorem add_neg_cancel : IRRewrite.add_neg_cancel := by
  intro w a _ _
  rw [BitVec.add_neg_eq_sub, BitVec.sub_self]

theorem affine_cancel_common : IRRewrite.affine_cancel_common := by
  intro w a b c _ _
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem mul_zero_right : IRRewrite.mul_zero_right := fun _ _ _ _ => BitVec.mul_zero
theorem mul_zero_left : IRRewrite.mul_zero_left := fun _ _ _ _ => BitVec.zero_mul
theorem mul_one_right : IRRewrite.mul_one_right := fun _ a _ _ => BitVec.mul_one a
theorem mul_one_left : IRRewrite.mul_one_left := fun _ a _ _ => BitVec.one_mul a

theorem and_commute : IRRewrite.and_commute := fun _ a b _ _ => BitVec.and_comm a b
theorem and_zero : IRRewrite.and_zero := fun _ _ _ _ => BitVec.and_zero
theorem and_ones : IRRewrite.and_ones := fun _ _ _ _ => BitVec.and_allOnes
theorem and_self : IRRewrite.and_self := fun _ _ _ _ => BitVec.and_self
theorem and_not : IRRewrite.and_not := fun _ a _ _ => BitVec.and_not_self a
theorem or_commute : IRRewrite.or_commute := fun _ a b _ _ => BitVec.or_comm a b
theorem or_zero : IRRewrite.or_zero := fun _ _ _ _ => BitVec.or_zero
theorem or_self : IRRewrite.or_self := fun _ _ _ _ => BitVec.or_self
theorem or_ones : IRRewrite.or_ones := fun _ _ _ _ => BitVec.or_allOnes
theorem or_not : IRRewrite.or_not := fun _ a _ _ => BitVec.or_not_self a
theorem one_bit_ones : IRRewrite.one_bit_ones := rfl

end IRRewrite.Proofs
