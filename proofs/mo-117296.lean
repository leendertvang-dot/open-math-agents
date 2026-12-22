import OMAStatements.S_mo_117296

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p l h k
  have : Fact l.Prime := ⟨k⟩
  have : Fact p.Prime := ⟨h⟩
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, Int.cast_pow]
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' k.one_le]
  refine ⟨fun ⟨n, e⟩ => ?_, ?_⟩
  · generalize (n : ZMod l) = x at e
    by_cases o : x = 1
    · simp [o, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq k h] at e
      exact .inl e
    · have g : x ^ p = 1 := by grind [geom_sum_mul x p]
      exact .inr (orderOf_eq_prime g o ▸ ZMod.orderOf_dvd_card_sub_one fun f => by simp [f, h.ne_zero] at g)
  · rintro (rfl | e)
    · exact ⟨1, by simp⟩
    · have ⟨u, o⟩ := exists_prime_orderOf_dvd_card (G := (ZMod l)ˣ) p (by rwa [ZMod.card_units])
      rw [← orderOf_units] at o
      exact ⟨(u : ZMod l).val, by simpa using (o ▸ IsPrimitiveRoot.orderOf (u : ZMod l)).geom_sum_eq_zero h.one_lt⟩
