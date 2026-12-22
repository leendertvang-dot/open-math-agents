import OMAStatements.S_mo_394791

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L s i e a
  simp only [OMA.S_mo_394791.translated, Set.ext_iff, Set.mem_ofPred_eq]
  exact ⟨⟨fun h x c y d => let ⟨z, j⟩ := h y d; let ⟨w, k⟩ := i _ c y d; ⟨z + w, by simp at k; grind⟩, fun h => h a (by simp)⟩, ⟨fun h x c => let ⟨z, j⟩ := h _ c; let ⟨w, k⟩ := e _ c; ⟨z + w, by simp at j k; grind⟩, fun h y c => let ⟨z, j⟩ := h (a + y) (by simpa); let ⟨w, k⟩ := e y c; ⟨z - w, by simp at j; grind⟩⟩, fun b => ⟨fun h => (h b).2 (by simp), fun h x => by simpa using L.add_mem_cancel_right h (y := x - b)⟩, fun T h y => ⟨by rintro ⟨x, c, rfl⟩; simpa [← map_sub, h], fun c => ⟨T.symm y, (h _).1 (by simpa), by simp⟩⟩⟩
