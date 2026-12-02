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

end IRRewrite.Proofs
