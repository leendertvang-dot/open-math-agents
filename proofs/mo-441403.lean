import OMAStatements.S_mo_441403

theorem OMA.solution : type_of% @OMA.S_mo_441403.main := by
  intro α S a z t h p
  induction t with
  | leaf => rfl
  | node b l r i j =>
    simp only [OMA.S_mo_441403.visit, OMA.S_mo_441403.ids]
    split_ifs with o
    · simp [or_and_right, exists_or, i h.2.1, j h.2.2]
    · refine ⟨by simp, fun ⟨s, m, q, x, u, v, w⟩ => (o fun k => ?_).elim⟩
      have := h.1 s m p q k
      have y := sub_add_cancel 1 x
      exact ⟨(Convex.min_le_combo _ _ (sub_nonneg.2 v) u y).trans (w k ▸ this.2), (w k ▸ this.1).trans (Convex.combo_le_max _ _ (sub_nonneg.2 v) u y)⟩
