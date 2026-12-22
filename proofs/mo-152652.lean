import OMAStatements.S_mo_152652

theorem OMA.solution : type_of% @OMA.S_mo_152652.main := by
  refine ⟨⟨Nat.succ_injective, Nat.succ_ne_zero, Nat.rec .refl fun _ h => h.tail rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun A z s p m ⟨i, j, r, a, b, c, d⟩ => ?_⟩
  let f : ℕ → A := Nat.rec z fun _ => s
  have F n : f (n + 1) = s (f n) := rfl
  have Z : f 0 = z := rfl
  have I : f.Injective := fun m => by
    induction m <;> rintro (_ | n) h <;> grind [Function.Injective]
  have P m n : f (m + n) = p (f m) (f n) := by
    induction n <;> grind
  exact ⟨.ofBijective f ⟨I, fun x => (r x).rec ⟨0, rfl⟩ fun _ e ⟨n, h⟩ => ⟨n + 1, (congrArg s h).trans e⟩⟩, ⟨Z, F, P, fun k n => (by
    induction n with
    | zero => exact (c _).symm
    | succ n h => rw [Nat.mul_succ, P, h, F, d] : f (k * n) = m (f k) (f n))⟩, fun e ⟨u, v, _⟩ => Equiv.ext fun n => (by induction n <;> grind : e n = f n)⟩
