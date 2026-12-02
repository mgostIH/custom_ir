namespace IRRewrite.Proofs

theorem and_shl_mask : IRRewrite.and_shl_mask := by
  intro w a b c _ _
  exact (BitVec.shiftLeft_and_distrib a c b.toNat).symm

theorem and_lshr_mask : IRRewrite.and_lshr_mask := by
  intro w a b c _ _
  exact (BitVec.ushiftRight_and_distrib a c b.toNat).symm

theorem shl_zero_amount : IRRewrite.shl_zero_amount := by
  intro w a _ _
  exact BitVec.shiftLeft_zero a

theorem lshr_zero_amount : IRRewrite.lshr_zero_amount := by
  intro w a _ _
  exact BitVec.ushiftRight_zero a

theorem ashr_zero_amount : IRRewrite.ashr_zero_amount := by
  intro w a _ _
  exact BitVec.sshiftRight_zero

theorem shl_zero_input : IRRewrite.shl_zero_input := by
  intro w a _ _
  exact BitVec.zero_shiftLeft a.toNat

theorem lshr_zero_input : IRRewrite.lshr_zero_input := by
  intro w a _ _
  exact BitVec.zero_ushiftRight

theorem ashr_zero_input : IRRewrite.ashr_zero_input := by
  intro w a _ _
  exact BitVec.zero_sshiftRight

theorem shl_saturates : IRRewrite.shl_saturates := by
  intro w k a _ _ _ hk hwk
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt hk]
  exact BitVec.shiftLeft_eq_zero hwk

theorem lshr_saturates : IRRewrite.lshr_saturates := by
  intro w k a _ _ _ hk hwk
  rw [BitVec.ushiftRight_ofNat_eq, Nat.mod_eq_of_lt hk]
  exact BitVec.ushiftRight_eq_zero hwk

theorem rotate_left_shift_pair : IRRewrite.rotate_left_shift_pair := by
  intro w k j a _ _ _ hk _ hj _ hjpos hw
  rw [BitVec.shiftLeft_ofNat_eq, BitVec.ushiftRight_ofNat_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj, BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt (show k < w by omega), show w - k = j by omega]

theorem rotl_zero : IRRewrite.rotl_zero := by
  intro w a _ _
  change a.rotateLeft 0 = a
  rw [BitVec.rotateLeft_def, Nat.zero_mod, Nat.sub_zero, BitVec.shiftLeft_zero,
    BitVec.ushiftRight_eq_zero (Nat.le_refl w), BitVec.or_zero]

theorem rotr_zero : IRRewrite.rotr_zero := by
  intro w a _ _
  change a.rotateRight 0 = a
  rw [BitVec.rotateRight_def, Nat.zero_mod, Nat.sub_zero, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_eq_zero (Nat.le_refl w), BitVec.or_zero]

theorem rotate_left_right : IRRewrite.rotate_left_right := by
  intro w a b _ hw
  have hr := Nat.mod_lt b.toNat hw
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_rotateLeft]
  split <;> split
  all_goals
    first
    | omega
    | try simp (disch := omega) only [decide_eq_true, Bool.true_and]
      congr 1 <;> omega

theorem rotate_right_left : IRRewrite.rotate_right_left := by
  intro w a b _ hw
  have hr := Nat.mod_lt b.toNat hw
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight]
  split <;> split
  all_goals
    first
    | omega
    | try simp (disch := omega) only [decide_eq_true, Bool.true_and]
      congr 1 <;> omega

theorem extract_shifted_low : IRRewrite.extract_shifted_low := by
  intro out w k a _ _ _ _ _ _ hk _
  rw [BitVec.ushiftRight_ofNat_eq, Nat.mod_eq_of_lt hk]
  exact BitVec.setWidth_ushiftRight_eq_extractLsb

theorem narrow_shift_mask : IRRewrite.narrow_shift_mask := by
  intro w k a _ _ _ hk _ _
  rw [BitVec.shiftLeft_ofNat_eq, BitVec.ushiftRight_ofNat_eq, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [show ¬ k + i < k by omega, Bool.and_comm]

theorem sign_of_positive_lshr : IRRewrite.sign_of_positive_lshr := by
  intro w k a _ _ _ hk hpos
  rw [BitVec.ushiftRight_ofNat_eq, Nat.mod_eq_of_lt hk]
  simp [hpos]

theorem slice_of_shl_zero : IRRewrite.slice_of_shl_zero := by
  intro out w lo k a _ _ _ _ _ _ _ hk hbelow
  rw [BitVec.shiftLeft_ofNat_eq, Nat.mod_eq_of_lt hk]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hik : lo + i < k := by omega
  simp [hik]

end IRRewrite.Proofs
