import OMAStatements.S_mo_369409

theorem OMA.solution : type_of% @OMA.S_mo_369409.main := by
  intro A _ p q ⟨a, b⟩ ⟨c, d⟩
  refine ⟨fun ⟨x, y, e, f⟩ => ?_, fun ⟨v, e, f⟩ => ⟨v, star v, f, e⟩⟩
  let := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
  obtain ⟨Y, g, r, w⟩ : ∃ Y, x * Y = q ∧ Y * x = p ∧ Y * star q = Y := ⟨y * q, by rw [← mul_assoc, e, c.eq], by rw [← e, ← mul_assoc, f, mul_assoc, f, a.eq], by rw [d.star_eq, mul_assoc, c.eq]⟩
  let s := CFC.sqrt (Y * star Y)
  have h : Y * star Y * (star x * x) = p := by rw [← mul_assoc, mul_assoc Y, ← star_mul, g, w, r]
  have i : star x * x * (Y * star Y) = p := by simpa [b.star_eq, mul_assoc] using congrArg star h
  have S : s * s = Y * star Y := CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg Y)
  have T : star s = s := (CFC.sqrt_nonneg _).isSelfAdjoint
  have j : s * (star x * x) = star x * x * s := (show Commute _ _ from h.trans i.symm).cfcₙ_nnreal NNReal.sqrt
  exact ⟨x * s, by rw [star_mul, T, mul_assoc, ← mul_assoc _ x, ← mul_assoc, j, mul_assoc, S, i], by rw [star_mul, T, mul_assoc, ← mul_assoc s, S, mul_assoc Y, ← star_mul, g, w, g]⟩
