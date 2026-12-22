import OMAStatements.S_mo_346180
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_346180.main := by
  refine ⟨fun {R} _ I Q f e p g => ?_, fun {k σ} _ _ _ I f => ?_⟩
  · subst e
    simp only [Submodule.mem_finsetInf, id]
    refine ⟨fun ⟨n, h⟩ J j r => ?_, fun h => ((Filter.eventually_all_finset Q).2 fun J j => ?_ : ∀ᶠ n in Filter.atTop, ∀ J ∈ Q, f ^ n * g ∈ J).exists⟩
    · refine ((Ideal.isPrimary_iff.1 (p J j)).2 (mul_comm _ g ▸ h J j)).resolve_right fun ⟨m, q⟩ => r ⟨n * m, ?_⟩
      rwa [pow_mul]
    · by_cases r : f ∈ J.radical
      · obtain ⟨n, r⟩ := r
        exact Filter.eventually_atTop.2 ⟨n, fun m i => J.mul_mem_right _ (J.pow_mem_of_pow_mem r i)⟩
      · exact .of_forall fun n => J.mul_mem_left _ (h J j r)
  · ext x
    refine ⟨fun h g ⟨n, i⟩ => h g (mem_vanishingIdeal_iff.2 fun y ⟨a, b⟩ => ?_), fun h g i => ?_⟩
    · simp at b
      simpa [b] using a _ i
    · rw [mem_vanishingIdeal_iff] at i
      have : g * f ∈ vanishingIdeal k (zeroLocus k I) := mem_vanishingIdeal_iff.2 fun y a => by
        by_cases b : eval y f = 0
        · simp [b]
        · simpa [b] using i y ⟨a, by simpa using b⟩
      rw [vanishingIdeal_zeroLocus_eq_radical] at this
      obtain ⟨n, a⟩ := this
      have := h (g ^ n) ⟨n, by rwa [← mul_pow, mul_comm]⟩
      rw [map_pow] at this
      exact eq_zero_of_pow_eq_zero this
