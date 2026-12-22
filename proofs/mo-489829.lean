import OMAStatements.S_mo_489829

theorem OMA.solution : type_of% @OMA.S_mo_489829.main := by
  intro A ⟨o⟩ r p q
  refine ⟨fun h => ⟨r o, p o, fun a b => ?_⟩, fun ⟨s, t, u⟩ a l => ?_⟩
  · have e a b : r b a = (r a b)⁻¹ := eq_inv_of_mul_eq_one_right (q a b)
    have i := h o [a, b]
    have j := h o [b, a]
    have := p o a
    have := p o b
    have := p a b
    simp only [OMA.S_mo_489829.chain, e a b, e o a, e o b] at i j
    field_simp at *
    linarith
  · suffices ∀ a b, OMA.S_mo_489829.chain r a l b = s b / s a by simp [this, (t a).ne']
    induction l <;> simp_all [OMA.S_mo_489829.chain, (t _).ne']
