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

-- Split both operands into their low bits and their quotients by two.
private theorem xor_add_and_mul_nat (a b : Nat) :
    (a ^^^ b) + (a &&& b) * 2 = a + b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    obtain (rfl | hb) := Nat.eq_zero_or_pos b
    · simp
    · have low : (a ^^^ b) % 2 + (a &&& b) % 2 * 2 = a % 2 + b % 2 := by
        rw [show (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) from Nat.xor_mod_two_pow (n := 1),
          show (a &&& b) % 2 = (a % 2) &&& (b % 2) from Nat.and_mod_two_pow (n := 1)]
        obtain (ha | ha) := Nat.mod_two_eq_zero_or_one a <;>
          obtain (hb | hb) := Nat.mod_two_eq_zero_or_one b <;> rw [ha, hb] <;> decide
      have xorParts := Nat.mod_add_div (a ^^^ b) 2
      have andParts := Nat.mod_add_div (a &&& b) 2
      rw [Nat.xor_div_two] at xorParts
      rw [Nat.and_div_two] at andParts
      have aParts := Nat.mod_add_div a 2
      have bParts := Nat.mod_add_div b 2
      have high := ih hb (a := a / 2)
      omega

private theorem xor_add_and_mul (a b : BitVec w) :
    (a ^^^ b) + (a &&& b) * BitVec.ofNat w 2 = a + b := by
  simpa only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_xor, BitVec.ofNat_and,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] using
    congrArg (BitVec.ofNat w) (xor_add_and_mul_nat a.toNat b.toNat)

theorem add_xor_and_mul : IRRewrite.add_xor_and_mul :=
  fun _ a b _ _ _ _ => xor_add_and_mul a b

theorem add_xor_and_mul_commuted : IRRewrite.add_xor_and_mul_commuted := by
  intro w a b _ _ _ _
  rw [BitVec.mul_comm (BitVec.ofNat w 2)]
  exact xor_add_and_mul a b

theorem add_xor_and_shl : IRRewrite.add_xor_and_shl := by
  intro w a b _ hw _
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
  change (a ^^^ b) + BitVec.ofNat w ((a &&& b).toNat <<< 1) = _
  rw [Nat.shiftLeft_eq, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact xor_add_and_mul a b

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
