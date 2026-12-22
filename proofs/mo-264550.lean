import OMAStatements.S_mo_264550
open OMA.S_mo_264550

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264550.main) := by
  intro h
  obtain ⟨a, b, c, d, -, t⟩ := h ⟨2, 1, 6⟩ ⟨3, 1, 4⟩ ⟨1, 1, 3⟩ ⟨2, 2, -1⟩ ⟨3, 3, -1⟩ ⟨-1, -1, -2⟩ rfl ⟨1, 0, 0, 1, by simp, fun x y => by simp only [compose, BQF.eval]; ring⟩ (by simp [Proportional]) (by simp [Proportional]) (by simp [Proportional]) (by simp [Proportional]) (by simp [Proportional]) (by simp [Proportional])
  have := t 1 0
  simp [BQF.eval] at this
  obtain rfl : c = 0 := by
    by_contra z
    nlinarith [sq_nonneg (4 * a + c), Int.one_le_abs z, sq_abs c]
  grind
