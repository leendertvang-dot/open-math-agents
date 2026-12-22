import OMAStatements.S_mo_317267
open OMA.S_mo_317267 Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_317267.main := by
  intro M N _ _ _
  choose r h using fun i : Image M N => i.2
  refine ⟨r, h, fun f ⟨R, W⟩ => ⟨fun a => ?_, fun a p z => ?_⟩⟩
  · choose d b e using fun i => R (r i * a)
    obtain ⟨B, q⟩ := Finite.exists_le b
    simp_rw [mul_smul] at d e
    exact ⟨by simpa [Finset.sum_fn] using MDifferentiable.sum (t := Finset.univ) fun i _ => d i, B,
      .fun_sum fun i _ => (e i).trans (isBigO_of_le _ fun z => by simp [z.im_pos, q i])⟩
  · let j : Image M N := ⟨red N a, a, p, rfl⟩
    exact Fintype.sum_equiv (.mulRight j) _ _ fun i => by
      simpa [← mul_smul] using W (r i * a * (r (i * j))⁻¹) (by change red N _ = 1; simp [h, j]) (r (i * j) • z)
