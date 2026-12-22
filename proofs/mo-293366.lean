import OMAStatements.S_mo_293366

theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e i h ⟨m, u⟩ ⟨n, v⟩
  have E := (IsSimpleModule.ker_toSpanSingleton_isMaximal A u).eq_of_le (IsSimpleModule.ker_toSpanSingleton_isMaximal A v).ne_top fun a (x : a • e • m = 0) => by_contra fun y : ¬ a • e • n = 0 => by
    obtain ⟨b, z⟩ := IsSimpleModule.toSpanSingleton_surjective A y (e • n)
    obtain ⟨c, w⟩ := h (b * a)
    have p := congr($w • m)
    have q := congr($w • n)
    simp only [LinearMap.toSpanSingleton_apply] at z
    simp only [mul_smul, x, z, smul_zero, algebraMap_smul, ← mul_smul e e, i] at p q
    rw [eq_comm, smul_eq_zero, or_iff_left u] at p
    simp [p, v] at q
  exact ⟨((LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective A u)).symm.trans (Submodule.quotEquivOfEq _ _ E)).trans (LinearMap.quotKerEquivOfSurjective _ (IsSimpleModule.toSpanSingleton_surjective A v))⟩
