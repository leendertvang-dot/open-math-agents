import OMAStatements.S_mo_236984
open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_236984.main := by
  intro V W _ _ _ _ E C H d P L M c p q r m t ψ h s _ i j
  have a x (h : x ∈ E ⊔ H) : d x = 0 := by rwa [← c] at h
  have D k (g : k ∈ H) : d (s + k + L (ψ + h)) = d s + M (d ψ) := by
    simp [a k (mem_sup_right g), a _ (mem_sup_left (t h i)), ← m]
  refine ⟨D, fun k g => ?_⟩
  have y : P (s + k + L (ψ + h)) = k + P (L ψ) := by simp [q s j, r k g, p _ (t h i)]
  rw [← D k g]
  generalize s + k + L (ψ + h) = x at y ⊢
  refine ⟨fun e => ⟨a x (mem_sup_left e), eq_neg_of_add_eq_zero_left (y ▸ p x e)⟩, fun ⟨e, f⟩ => ?_⟩
  obtain ⟨u, v, w, z, rfl⟩ := mem_sup.1 (c ▸ (show x ∈ d.ker from e))
  have : w = 0 := by simpa [p u v, r w z, f] using y
  simpa [this]
