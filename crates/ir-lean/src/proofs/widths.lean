namespace IRRewrite.Proofs

private theorem msb_zeroExtend_of_lt {w v : Nat} (x : BitVec w) (h : w < v) :
    (x.zeroExtend v).msb = false := by
  change (x.setWidth v).msb = false
  rw [← BitVec.setWidth'_eq (Nat.le_of_lt h)]
  exact BitVec.msb_setWidth'_of_lt h

theorem zext_identity : IRRewrite.zext_identity := by
  intro w a _ _
  exact BitVec.setWidth_eq a

theorem sext_identity : IRRewrite.sext_identity := by
  intro w a _ _
  exact BitVec.signExtend_eq a

theorem low_identity : IRRewrite.low_identity := by
  intro w a _ _
  exact BitVec.setWidth_eq a

theorem zext_chain : IRRewrite.zext_chain := by
  intro out mid inp a _ _ _ _ hMidOut _ _ hInMid
  exact ⟨Nat.le_trans hInMid hMidOut, BitVec.setWidth_setWidth (by omega)⟩

theorem sext_chain : IRRewrite.sext_chain := by
  intro out mid inp a _ _ _ _ hMidOut _ _ hInMid
  refine ⟨Nat.le_trans hInMid hMidOut, ?_⟩
  exact congrArg (BitVec.ofInt out) (BitVec.toInt_signExtend_of_le hInMid)

theorem sext_after_zext : IRRewrite.sext_after_zext := by
  intro out mid inp a _ _ _ _ hMidOut _ _ hInMid hStrict
  refine ⟨Nat.le_trans hInMid hMidOut, ?_⟩
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (msb_zeroExtend_of_lt a hStrict)]
  exact BitVec.setWidth_setWidth (by omega)

theorem low_chain : IRRewrite.low_chain := by
  intro out mid inp a _ _ _ _ hOutMid _ _ hMidIn
  exact ⟨Nat.le_trans hOutMid hMidIn, BitVec.setWidth_setWidth (by omega)⟩

theorem low_of_zext : IRRewrite.low_of_zext := by
  intro out mid inp a _ _ _ _ hOutMid _ _ _ _
  exact BitVec.setWidth_setWidth (by omega)

theorem low_of_sext : IRRewrite.low_of_sext := by
  intro out mid inp a _ _ _ _ hOutMid _ _ _ hOutIn
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hiMid := Nat.lt_of_lt_of_le hi hOutMid
  have hiIn := Nat.lt_of_lt_of_le hi hOutIn
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
    hiMid, hiIn, decide_true, Bool.true_and, ite_true]

theorem sext_sign : IRRewrite.sext_sign := by
  intro out inp a _ _ _ _ hInOut
  rw [BitVec.msb_eq_toInt, BitVec.toInt_signExtend_of_le hInOut, ← BitVec.msb_eq_toInt]

theorem zext_sign : IRRewrite.zext_sign := by
  intro out inp a _ _ _ _ _ hStrict
  rw [msb_zeroExtend_of_lt a hStrict]
  rfl

private theorem signExtend_truncate_eq_iff {n w : Nat} (a : BitVec w)
    (hn : 0 < n) (hnw : n ≤ w) :
    (a.truncate n).signExtend w = a ↔
      -(2 : Int) ^ (n - 1) ≤ a.toInt ∧ a.toInt < 2 ^ (n - 1) := by
  have htrunc : (a.truncate n).toInt = (BitVec.ofInt n a.toInt).toInt := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toInt_setWidth, BitVec.toInt_ofInt,
      BitVec.toInt_eq_toNat_bmod, Int.bmod_bmod_of_dvd (Nat.pow_dvd_pow 2 hnw)]
  rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le hnw]
  constructor
  · intro he
    rw [← he]
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  · intro ⟨hl, hh⟩
    rw [htrunc, BitVec.toInt_ofInt_eq_self hn hl hh]

private theorem narrow_bias_iff {n w : Nat} (a : BitVec w)
    (hn : 0 < n) (hnw : n < w) :
    (a.toNat + 2 ^ (n - 1)) % 2 ^ w < 2 ^ n ↔
      -(2 : Int) ^ (n - 1) ≤ a.toInt ∧ a.toInt < 2 ^ (n - 1) := by
  have hn2 := Nat.two_pow_pred_add_two_pow_pred hn
  have hw2 := Nat.two_pow_pred_add_two_pow_pred (show 0 < w by omega)
  have hhalf : 2 ^ n ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos := Nat.two_pow_pos (n - 1)
  have ha := a.isLt
  have hcast : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) :=
    Int.natCast_pow 2 (n - 1)
  rw [BitVec.toInt_eq_toNat_cond, ← hcast]
  -- Nonnegative inputs cannot wrap. For negative inputs, the bias test
  -- passes exactly when the addition wraps into the low unsigned range.
  by_cases hs : 2 * a.toNat < 2 ^ w
  · simp only [hs, ite_true]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [hs, ite_false]
    by_cases h : a.toNat + 2 ^ (n - 1) < 2 ^ w
    · rw [Nat.mod_eq_of_lt h]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem signed_narrow_fits : IRRewrite.signed_narrow_fits := by
  intro w n a _ _ _ hn hnle hnw
  have hp : n - 1 < w := by omega
  refine ⟨hp, ?_⟩
  apply congrArg BitVec.ofBool
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.ult_iff_toNat_lt, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < 2 by decide) hp),
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (show 1 < 2 by decide) hnw)]
  exact (signExtend_truncate_eq_iff a hn hnle).trans (narrow_bias_iff a hn hnw).symm

end IRRewrite.Proofs
