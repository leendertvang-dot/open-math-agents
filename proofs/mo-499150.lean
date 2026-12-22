import OMAStatements.S_mo_499150
open OMA.S_mo_499150

theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  classical
  refine ⟨fun P _ _ _ _ => ⟨.filter orderedTable .univ, .filter (fun m => orderedTable m ∧ hasIdentity m) .univ, by simp, by simp⟩, fun P _ m => ⟨fun ⟨⟨h, i, c⟩, n⟩ => ?_, fun h => ?_⟩⟩
  · have d a : m a a = a := by
      obtain ⟨b, j, -⟩ := i a
      obtain ⟨g, k, l⟩ | ⟨g, k, l⟩ := (le_total a (m a b)).imp (n _ _).2 (n _ _).2 <;>
        grind [c (m a b) g (by rw [← h, j]) k]
    intro a b
    obtain h' | h' := le_total a b <;> obtain ⟨g, _, l⟩ := (n _ _).2 h' <;> grind
  · obtain rfl : m = min := funext₂ h
    exact ⟨⟨min_assoc, fun a => ⟨a, by simp⟩, fun a b _ _ => min_comm a b⟩, fun a b => ⟨fun ⟨e, _, k⟩ => k ▸ min_le_right _ _, fun l => ⟨a, by simp [l]⟩⟩⟩
