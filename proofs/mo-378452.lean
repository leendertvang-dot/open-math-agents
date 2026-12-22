import OMAStatements.S_mo_378452
open OMA.S_mo_378452

theorem OMA.solution : type_of% @OMA.S_mo_378452.main := by
  intro Q n
  have A a b : Q.add (num Q a) (num Q b) = num Q (a + b) := by
    induction b <;> simp_all [num, Q.az, Q.asu, ← add_assoc]
  have M a b : Q.mul (num Q a) (num Q b) = num Q (a * b) := by
    induction b <;> simp_all [num, Q.mz, Q.msu, mul_add]
  have I a : ∀ b, num Q a = num Q b → a = b := by
    induction a <;> rintro (_ | b) h <;> grind [num, Q.nz, Q.inj.eq_iff]
  have S n : ∀ x y, Q.add x y = num Q n → (∃ a, x = num Q a) ∧ ∃ b, y = num Q b := by
    induction n with
    | zero =>
      intro x y h
      obtain rfl | ⟨y, rfl⟩ := Q.pred y
      exacts [⟨⟨0, Q.az x ▸ h⟩, 0, rfl⟩, (Q.nz _ (Q.asu x y ▸ h)).elim]
    | succ m i =>
      intro x y h
      obtain rfl | ⟨y, rfl⟩ := Q.pred y
      · exact ⟨⟨_, Q.az x ▸ h⟩, 0, rfl⟩
      · have ⟨a, b, c⟩ := i x y (Q.inj (Q.asu x y ▸ h))
        exact ⟨a, b + 1, congrArg _ c⟩
  have T x n (h : Q.mul x x = num Q n) : ∃ a, x = num Q a := by
    obtain rfl | ⟨x, rfl⟩ := Q.pred x
    exacts [⟨0, rfl⟩, (S n _ _ (Q.msu _ x ▸ h)).2]
  have F x y (h : represents Q n x y) : ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a ^ 2 + b ^ 2 = n := by
    have ⟨⟨u, c⟩, v, d⟩ := S n _ _ h
    have ⟨a, c⟩ := T x u c
    have ⟨b, d⟩ := T y v d
    exact ⟨a, b, c, d, I _ _ (by rw [← h, c, d, M, M, A, sq, sq])⟩
  rw [← Nat.eq_sq_add_sq_iff]
  exact ⟨F, fun ⟨x, y, h⟩ => let ⟨a, b, _, _, c⟩ := F x y h; ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨num Q a, num Q b, by rw [represents, M, M, A, c, sq, sq]⟩⟩
