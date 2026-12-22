import OMAStatements.S_mo_106381

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ w h
  simp only [h, one_mul]
  refine ⟨fun ⟨f, a, e⟩ => ?_, fun ⟨⟨f, a, e⟩, b, c⟩ => ⟨f, a, fun z => ⟨fun i => by_contra fun j => let ⟨d, t, u⟩ := b z j; let ⟨n, v, _⟩ := e d t; c d t (u d ((mul_comm z d).trans (v z (i n)))), fun i => by simp [i]⟩⟩⟩
  have m x (c : x ≠ 0) : ∃ n, f n * x ≠ 0 ∧ ∀ z, x * z = 0 → f n * z = 0 := let ⟨n, i⟩ := not_forall.1 (mt (e x).1 c); ⟨n, i, fun z d => (a n).2 _ i (fun y e => by rw [mul_right_comm, e, zero_mul]) z (by simp [mul_assoc, d])⟩
  exact ⟨⟨f, a, fun b c => (m b c.1).imp fun n i => ⟨c.2 _ (a n).1 i.2, i.2⟩⟩, fun x c => let ⟨n, i⟩ := m x c; ⟨f n, a n, i.2⟩, fun b c s => let ⟨n, i, j⟩ := m b c.1; i (j b s)⟩
