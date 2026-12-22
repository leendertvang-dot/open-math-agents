import OMAStatements.S_mo_487472
open OMA.S_mo_487472

theorem OMA.solution : type_of% @OMA.S_mo_487472.main := by
  intro p _ d n c
  have m y : y ∈ S p d n c ↔ ∀ i, y = -c i → c i ^ 2 = d := by
    refine ⟨fun ⟨x, h⟩ i e => by grind, fun h => ⟨fun i => (c i * y + d) / (y + c i), fun i => ?_⟩⟩
    by_cases e : y + c i = 0
    · simp [e]
      linear_combination h i (eq_neg_of_add_eq_zero_left e) - c i * e
    · field_simp
      ring
  have r : R p d ⊆ S p d n c := fun y (h : y ^ 2 = d) => (m y).2 fun i e => by simp_all
  refine r.ge_iff_eq'.symm.trans (forall_congr' fun y => ?_)
  rw [← not_imp_not, m]
  simp
