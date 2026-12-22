import OMAStatements.S_mo_492040

-- Credit: @menelikbaye-digitalmethod

theorem OMA.solution : type_of% @OMA.S_mo_492040.main := by
  unfold OMA.S_mo_492040.loss
  refine ⟨(·^2), fun x => -(x^2-1)^2, 0, by fun_prop, by fun_prop, sq_nonneg, by simp [sq_nonneg],
    ⟨1, by simp, fun y h => by nlinarith⟩, fun w _ z h m => ?_, fun w η x _ _ i s ⟨z, h, l⟩ => ?_⟩
  · have d := m.deriv_eq_zero
    simp (disch := fun_prop) at d h
    grind
  · have F n : x n = 0 := by induction n <;> simp (disch := fun_prop) [*]
    simp [funext F] at l
    grind
