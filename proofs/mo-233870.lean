import OMAStatements.S_mo_233870

theorem OMA.solution : type_of% @OMA.S_mo_233870.main := by
  intro T F C X Y P Q B a b c d e t R s f
  have n {X} (P : OMA.S_mo_233870.Flow C X) g : P.atT (C.neg C.o) g = g := by
    simpa [P.start] using P.inv C.o g
  have k h : P.atT t (B t h) = Y (P.atT t h) := by
    simpa [P.inv, P.start, n, a] using C.flat _ _ (P.forward _ _ (b _ _ (P.backward (P.atT t h)))) (by simp [c, C.assoc, C.cancel, C.right, P.zero]) t
  have := C.flat _ _ (Q.forward _ _ (e t _ _ (R.backward (R.atT s f)))) (by simp [d, k, C.cancel, Q.zero]) s
  simp only [R.inv, Q.start, n] at this
  rw [this, P.inv]
