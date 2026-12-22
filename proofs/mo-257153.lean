import OMAStatements.S_mo_257153
open OMA.S_mo_257153 List

theorem OMA.solution : type_of% @OMA.S_mo_257153.main := by
  have k s U : Cover s U ↔ DenseCover s U := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | mem u => exact fun t h => ⟨t, prefix_rfl, _, u, h⟩
      | down h _ i => exact fun w j => i w (h.trans j)
      | ax f _ i => exact fun t h => let ⟨w, j, k⟩ := i t h _ prefix_rfl; ⟨w, (f.2 t h).trans j, k⟩
    · choose! f a u b c using h
      exact .ax ⟨f, a⟩ fun t h => .down (c t h) (.mem (b t h))
  refine ⟨k, fun s U V h i => (k ..).2 fun t j => let ⟨w, a, u, b, c⟩ := (k ..).1 h t j; let ⟨v, d, e⟩ := (k ..).1 (i u b) w c; ⟨v, a.trans d, e⟩, fun s t U h i => (k ..).2 fun v j => let ⟨w, a, u, b, c⟩ := (k ..).1 i v (h.trans j); ⟨w, a, w, ⟨u, b, j.trans a, c⟩, prefix_rfl⟩, fun s h => let ⟨_, _, _, h, _⟩ := (k ..).1 h s prefix_rfl; h.elim, fun _ _ => trivial, fun ⟨P, a, b, c⟩ => ?_⟩
  have ⟨u, d, e⟩ := c [] Pᶜ a ((k ..).2 fun t _ => by
    by_cases h : t ++ [false] ∈ P
    · refine ⟨_, prefix_append t [true], _, fun i => ?_, prefix_rfl⟩
      have ⟨w, _, c, d⟩ := b _ _ h i
      simpa using prefix_of_prefix_length_le c d (by simp)
    · exact ⟨_, prefix_append t [false], _, h, prefix_rfl⟩)
  exact e d
