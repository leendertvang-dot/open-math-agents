import OMAStatements.S_mo_340268
open OMA.S_mo_340268

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  have c : Continuous (q m) := by unfold q; fun_prop
  let u (s : ℤˣ) (x : B m) : C m := ⟨(x.1, (s : ℤ) * √(1 - q m x.1)), by
    have : ((s : ℤ) : ℝ) ^ 2 = 1 := by norm_cast; simp
    simp [mul_pow, this, Real.sq_sqrt (sub_nonneg.2 x.2)]⟩
  have k s : Continuous (u s) := by fun_prop
  have i s : (u s).Injective := fun x y e => Subtype.ext congr($e.1.1)
  refine ⟨u 1, u (-1), k _, i _, k _, i _, fun x h => by simp [u, h], fun ⟨H, a, b, d, e, f⟩ => ?_⟩
  let z : B m := ⟨0, by simp [q]⟩
  obtain ⟨y, g⟩ : H 1 z ∈ Set.range (u (-1)) := e ▸ ⟨z, rfl⟩
  obtain ⟨t, T, g⟩ : (0 : ℝ) ∈ _ '' _ := intermediate_value_Icc' zero_le_one (f := fun t => (H t z).1.2) (by fun_prop) ⟨by simp [← g, u], by rw [d]; simp [u, z, q]⟩
  have r := (H t z).2
  simp only [g] at r
  have s : q m (H t z).1.1 = 1 := by simpa using r
  have w := b t T ((f t T ⟨_, s.le⟩ s).trans (Subtype.ext (Prod.ext rfl (by simp [u, s, g]))))
  exact absurd ((congrArg (q m ·.1) w).symm.trans s) (by simp [z, q])
