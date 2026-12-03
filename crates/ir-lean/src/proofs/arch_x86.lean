namespace IRRewrite.Proofs

theorem x86_read_written_low_byte : IRRewrite.x86_read_written_low_byte := by
  intro high value
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq, BitVec.truncate_eq_setWidth,
    BitVec.append_eq, BitVec.setWidth_append_eq_right]

theorem x86_read_written_low_word : IRRewrite.x86_read_written_low_word := by
  intro high value
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq, BitVec.truncate_eq_setWidth,
    BitVec.append_eq, BitVec.setWidth_append_eq_right]

theorem x86_read_written_low_byte_from_word : IRRewrite.x86_read_written_low_byte_from_word := by
  intro high value
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq, BitVec.truncate_eq_setWidth,
    BitVec.append_eq, BitVec.setWidth_append]
  rfl

theorem x86_read_written_high_byte : IRRewrite.x86_read_written_high_byte := by
  intro high value low _
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq, BitVec.append_eq]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
  exact BitVec.extractLsb'_append_eq_right

theorem x86_read_high_byte_after_low_byte_write : IRRewrite.x86_read_high_byte_after_low_byte_write := by
  intro old value _ _
  simp only [BitVec.zeroExtend, BitVec.setWidth_eq, BitVec.append_eq]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
  change (old.extractLsb' 8 56).extractLsb' 0 8 = old.extractLsb' 8 8
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, show i < 56 by omega,
    decide_true, Bool.true_and, Nat.zero_add]

theorem x86_lea_word_scale : IRRewrite.x86_lea_word_scale := by
  intro k base index _ _ hk
  refine ⟨by omega, ?_⟩
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega),
    BitVec.setWidth_shiftLeft_of_le (show 32 ≤ 64 by decide)]
  rw [BitVec.zeroExtend, BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq]

theorem x86_lea_scale_offsets : IRRewrite.x86_lea_scale_offsets := by
  intro c k d base index _ _ _ _ _ _ _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 c), ← BitVec.add_assoc]

end IRRewrite.Proofs
