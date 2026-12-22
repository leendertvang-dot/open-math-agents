import OMAStatements.S_mo_277257

theorem OMA.solution : type_of% @OMA.S_mo_277257.main := by
  intro k A ι σ _ _ _ _ x e h g
  have c (c : σ → k) j : e.repr (g * ∑ s, c s • e s) j = ∑ s, c s * e.repr (g * e s) j := by
    simp [Finset.mul_sum]
  refine ⟨fun h i => ?_, fun i a z => ?_⟩
  · have ⟨w, d⟩ := h (x i) 1
    exact ⟨e.repr w, fun j => by rw [← c, e.sum_repr, ← d, mul_one]⟩
  · have : a ∈ Algebra.adjoin k (Set.range x) := h ▸ trivial
    suffices ∃ w, a * g = g * w from let ⟨w, d⟩ := this; ⟨w * z, by rw [← mul_assoc, d, mul_assoc]⟩
    induction this using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨t, rfl⟩ := h
      have ⟨d, j⟩ := i t
      exact ⟨_, e.repr.injective (Finsupp.ext fun t => (j t).trans (c d t).symm)⟩
    | algebraMap r => exact ⟨_, Algebra.commutes r g⟩
    | add a b _ _ u v =>
      have ⟨u, p⟩ := u
      have ⟨v, q⟩ := v
      exact ⟨u + v, by rw [add_mul, p, q, mul_add]⟩
    | mul a b _ _ u v =>
      have ⟨u, p⟩ := u
      have ⟨v, q⟩ := v
      exact ⟨u * v, by rw [mul_assoc, q, ← mul_assoc, p, mul_assoc]⟩
