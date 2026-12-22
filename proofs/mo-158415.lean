import OMAStatements.S_mo_158415
open RealInnerProductSpace Finset

theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  intro L W ι _ _ _ _ _ _ _ B _ _ b ρ r H
  have k u v : ⟪H u, v⟫ = -∑ i, ⟪ρ (b i) u, ρ (b i) v⟫ := by
    simp [H, sum_inner, r _ (ρ _ u), real_inner_comm]
  have q w : ⟪H w, w⟫ = -∑ i, ‖ρ (b i) w‖ ^ 2 := by simp [k]
  refine ⟨fun u v => by rw [k, real_inner_comm, k]; simp only [real_inner_comm], fun μ w h e => ?_, fun w => ⟨fun h x => ?_, fun h => by simp [H, h]⟩⟩
  · have := q w
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
    have n : 0 < ‖w‖ ^ 2 := by positivity
    have p : 0 ≤ ∑ i, ‖ρ (b i) w‖ ^ 2 := by positivity
    exact ⟨(eq_div_iff n.ne').2 this, by nlinarith⟩
  · have := q w
    simp [h, sum_eq_zero_iff_of_nonneg] at this
    rw [← b.sum_repr x]
    simp [-Module.Basis.sum_repr, this]
