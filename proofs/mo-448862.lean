import OMAStatements.S_mo_448862

theorem OMA.solution : type_of% @OMA.S_mo_448862.main := by
  intro A M _ _ _ _ _ v _ e N h i
  have k m : N m = ‖v (e.symm m)‖ * N (e 1) := by simpa [← map_smul] using h (e.symm m) (e 1)
  exact ⟨⟨fun z => ‖z‖ * N (e 1), ⟨⟨by fun_prop, fun z => by positivity, fun z => by simp [i.ne'], fun c z => by simp [mul_assoc], fun z w => by simpa [add_mul] using mul_le_mul_of_nonneg_right (norm_add_le z w) i.le⟩, fun m => (k m).symm⟩, fun F ⟨_, f⟩ => funext fun z => by simpa using (f (e (algebraMap ℂ A z))).trans (k _)⟩, fun m => by rw [k]; simp [i.ne']⟩
