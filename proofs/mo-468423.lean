import OMAStatements.S_mo_468423

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e m i x y
  have o : e 0 = 0 := by simpa using m 0 (e.symm 0)
  have u : e 1 = 1 := by simpa [o] using i 0
  have n : e (-1) = -1 := by
    have ⟨z, h⟩ := e.surjective (-1)
    grind [mul_self_eq_one_iff.1 (e.injective (by simp [m, h, u]) : z * z = 1), mul_self_eq_one_iff.1 (by simp [← m, u] : e (-1) * e (-1) = 1)]
  by_cases h : x = 0
  · simp [h, o]
  · rw [show x + y = x * (1 - -1 * (x⁻¹ * y)) by simp [mul_add, h], m, i, m, n, m]
    simp [mul_add, ← mul_assoc, ← m, h, u]
