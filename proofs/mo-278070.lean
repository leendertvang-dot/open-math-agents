import OMAStatements.S_mo_278070
open OMA.S_mo_278070 Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278070.main) := by
  intro h
  have u n : (univ \ Iic (n : ℕ)).Nonempty := ⟨n + 1, by simp⟩
  have ⟨B, _, b, c⟩ := h (fun S => ⨆ _ : S.Nonempty, 1) (by simp) (fun S T i => iSup_const_mono (·.mono i)) (fun S T => by simp [union_nonempty, iSup_or]) (fun S => (iSup_congr_Prop ⟨fun ⟨k, h⟩ => ⟨k, k, h, by simp⟩, fun ⟨_, h⟩ => h.left⟩ fun _ => rfl).trans iSup_exists) univ (by simp [tailNorm, u]) (by simp [tailNorm, u]) (by simp)
  refine c.not_ge (iInf_mono fun n => iSup_const_mono fun _ => ?_)
  by_contra e
  exact b.not_ge (iInf_le_of_le n (by simp [e]))
