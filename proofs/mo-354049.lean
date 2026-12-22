import OMAStatements.S_mo_354049
open OMA.S_mo_354049

theorem OMA.solution : type_of% @OMA.S_mo_354049.main := by
  intro I M U
  refine ⟨fun ⟨i, k, x, a, c⟩ ⟨_, j, _, _, b⟩ h => ?_, fun ⟨j, k, x, b, c⟩ ⟨i, _, _, a, _⟩ h => ?_, fun ⟨j, k, x, b, c⟩ ⟨i, _, _, a, _⟩ h => ?_⟩ <;> cases h <;> exact ⟨⟨i, j, k, x, a, b, c⟩, ⟨rfl, rfl⟩, by rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩; rfl⟩
