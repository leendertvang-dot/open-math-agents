import OMAStatements.S_mo_31732
open CategoryTheory OMA.S_mo_31732

theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h c
  have s : (point (A := A)).Surjective := fun p => let ⟨e, i, j⟩ := c p; ⟨⟨⟨e, i⟩, p, j⟩, rfl⟩
  refine ⟨⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun f => ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩⟩, ⟨fun p => ?_⟩⟩, ⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun f => ⟨⟨f.down⟩, Subsingleton.elim _ _⟩⟩, ⟨fun y => let ⟨x, e⟩ := s (point y); ⟨x, ⟨⟨⟨e⟩, ⟨e.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩⟩, (isOpenMap_sigma.2 fun e => e.1.open_source.isOpenMap_subtype_val).isQuotientMap (continuous_sigma fun _ => continuous_subtype_val) s⟩
  obtain ⟨x, e⟩ := s p.as
  exact ⟨x, ⟨Discrete.eqToIso e⟩⟩
