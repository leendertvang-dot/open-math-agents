import OMAStatements.S_mo_288744

theorem OMA.solution : type_of% @OMA.S_mo_288744.main := by
  intro H _ _ _ L B U V l u v i j
  have k (L : ℝ → H →L[ℂ] H) (l : ∀ t, HasDerivAt L (B t * L t - L t * B t) t) t : V t * L t * U t = L 0 := by
    have h t : HasDerivAt (V * L * U) 0 t := (((v t).mul (l t)).mul (u t)).congr_deriv (by simp [mul_sub, sub_mul, add_mul, mul_assoc]; abel)
    simpa [i, j] using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
  refine ⟨k L l, fun t => by simpa using k (fun _ => 1) (fun t => by simpa using hasDerivAt_const t (1 : H →L[ℂ] H)) t, fun t h => ?_⟩
  rw [← k L l t, ← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
