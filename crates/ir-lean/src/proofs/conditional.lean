namespace IRRewrite.Proofs

private theorem knownZero_bit {w i : Nat} {x mask : BitVec w}
    (h : KnownZero x mask) (hm : mask.getLsbD i = true) : x.getLsbD i = false := by
  have hb := congrArg (fun v : BitVec w => v.getLsbD i) h
  simpa [hm] using hb

private theorem knownOne_bit {w i : Nat} {x mask : BitVec w}
    (h : KnownOne x mask) (hi : i < w) (hm : mask.getLsbD i = true) :
    x.getLsbD i = true := by
  have hb := knownZero_bit (x := ~~~x) h hm
  simpa [hi] using hb

private theorem covered_bit {w i : Nat} {a b : BitVec w}
    (h : a ||| b = BitVec.allOnes w) (hi : i < w) :
    a.getLsbD i = true ∨ b.getLsbD i = true := by
  have hb := congrArg (fun v : BitVec w => v.getLsbD i) h
  simpa [hi, Bool.or_eq_true] using hb

private theorem high_mask_bit {w k i : Nat} (hi : i < w) (hk : k ≤ i) :
    (BitVec.allOnes w <<< k).getLsbD i = true := by
  simp [hi, Nat.not_lt_of_ge hk]

private theorem zero_of_fact {w : Nat} {b : BitVec w} (h : FactZero b) : b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa using knownZero_bit h (by simp [hi] : (BitVec.allOnes w).getLsbD i = true)

theorem shl_fact_zero_amount : IRRewrite.shl_fact_zero_amount := by
  intro w a b hw hwpos _ fact
  rw [zero_of_fact fact]
  exact shl_zero_amount w a hw hwpos

theorem lshr_fact_zero_amount : IRRewrite.lshr_fact_zero_amount := by
  intro w a b hw hwpos _ fact
  rw [zero_of_fact fact]
  exact lshr_zero_amount w a hw hwpos

theorem ashr_fact_zero_amount : IRRewrite.ashr_fact_zero_amount := by
  intro w a b hw hwpos _ fact
  rw [zero_of_fact fact]
  exact ashr_zero_amount w a hw hwpos

theorem rotl_fact_zero_amount : IRRewrite.rotl_fact_zero_amount := by
  intro w a b hw hwpos _ fact
  rw [zero_of_fact fact]
  exact rotl_zero w a hw hwpos

theorem rotr_fact_zero_amount : IRRewrite.rotr_fact_zero_amount := by
  intro w a b hw hwpos _ fact
  rw [zero_of_fact fact]
  exact rotr_zero w a hw hwpos

theorem and_fact_identity : IRRewrite.and_fact_identity := by
  intro w a b _ _ _ fact
  obtain ⟨za, ob, ha, hb, cover⟩ := fact
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases covered_bit cover hi with hc | hc
  · simp [knownZero_bit ha hc]
  · simp [knownOne_bit hb hi hc]

theorem or_fact_identity : IRRewrite.or_fact_identity := by
  intro w a b _ _ _ fact
  obtain ⟨oa, zb, ha, hb, cover⟩ := fact
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases covered_bit cover hi with hc | hc
  · simp [knownOne_bit ha hi hc]
  · simp [knownZero_bit hb hc]

theorem and_fact_disjoint : IRRewrite.and_fact_disjoint := by
  intro w a b _ _ _ fact
  obtain ⟨za, zb, ha, hb, cover⟩ := fact
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases covered_bit cover hi with hc | hc
  · simp [knownZero_bit ha hc]
  · simp [knownZero_bit hb hc]

theorem zext_fact_roundtrip : IRRewrite.zext_fact_roundtrip := by
  intro w k a _ _ _ _ _ _ _ fact
  change (a.setWidth k).setWidth w = a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hk : i < k
  · simp [hi, hk]
  · simpa [hi, hk] using (knownZero_bit fact (high_mask_bit hi (Nat.le_of_not_gt hk))).symm

theorem sext_fact_roundtrip : IRRewrite.sext_fact_roundtrip := by
  intro w k a _ _ _ hk _ _ hkw fact
  change (a.setWidth k).signExtend w = a
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hik : i < k
  · simp [hik]
  · have hs : k - 1 < k := by omega
    have hw : k - 1 < w := by omega
    have atSign := high_mask_bit hw (Nat.le_refl (k - 1))
    have aboveSign := high_mask_bit hi (show k - 1 ≤ i by omega)
    rcases fact with hz | ho
    · simp [hik, hs, knownZero_bit hz atSign, knownZero_bit hz aboveSign]
    · simp [hik, hs, knownOne_bit ho hw atSign, knownOne_bit ho hi aboveSign]

end IRRewrite.Proofs
