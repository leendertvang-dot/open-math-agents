import OMAStatements.S_mo_489897
open OMA.S_mo_489897

theorem OMA.solution : type_of% @OMA.S_mo_489897.main := by
  have S {i} (s : Chart i) : Saturated (graph s) := fun c h v (e : c * v.2 = s * (c * v.1)) => mul_left_cancel₀ h (e.trans (mul_left_comm ..))
  have n i : sectionCoeff i ≠ 0 := by unfold sectionCoeff; split <;> simp
  refine ⟨fun i => ⟨S _, S _, eq_bot_iff.2 fun v ⟨(a : v.2 = 0 * v.1), (b : v.2 = _ * v.1)⟩ => ?_⟩, fun h => ?_⟩
  · simp_all [Prod.ext_iff]
  · have ⟨y, (a : y.2 = 0 * y.1), z, (b : z.2 = _ * z.1), e⟩ := Submodule.mem_sup.1 (h _ (n 1) (0, 1) (Submodule.mem_sup.2 ⟨(-1, 0), (zero_mul _).symm, (1, sectionCoeff 1), (mul_one _).symm, by simp⟩))
    have := congr(MvPolynomial.constantCoeff $e.2)
    simp [a, b, sectionCoeff] at this
