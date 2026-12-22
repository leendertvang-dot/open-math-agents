import OMAStatements.S_mo_265818

theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G h
  have n := Subgroup.normal_of_index_eq_two h
  have c {x y : E} (e : ConjClasses.mk x = .mk y) : x ∈ G ↔ y ∈ G := by
    obtain ⟨g, rfl⟩ := isConj_iff.1 (Quotient.exact e)
    rw [n.mem_comm_iff, inv_mul_cancel_left]
  have r x : .mk x ∈ Set.range (ConjClasses.map G.subtype) ↔ x ∈ G := ⟨by rintro ⟨⟨g⟩, e⟩; exact (c e).1 g.2, fun h => ⟨.mk ⟨x, h⟩, rfl⟩⟩
  have o x : .mk x ∈ OMA.S_mo_265818.outerColumns G ↔ x ∉ G := ⟨fun ⟨y, h, e⟩ i => h ((c e).2 i), fun h => ⟨x, h, rfl⟩⟩
  refine ⟨by ext ⟨x⟩; exact (o x).trans (r x).not.symm, fun x i => ?_⟩
  have := Subgroup.zpowers_le.2 (Subgroup.sq_mem_of_index_two h x) (mem_zpowers_pow_iff.2 (Nat.coprime_two_left.2 i))
  exact ⟨(r x).2 this, fun h => (o x).1 h this⟩
