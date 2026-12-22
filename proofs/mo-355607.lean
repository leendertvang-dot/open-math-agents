import OMAStatements.S_mo_355607

theorem OMA.solution : type_of% @OMA.S_mo_355607.main :=
  ⟨fun X Y f r s _ ⟨⟨y, a⟩, b⟩ => ⟨fun h => h ▸ ⟨⟨y, a⟩, b⟩, fun ⟨⟨z, c⟩, d⟩ => le_antisymm (let ⟨_, h⟩ := d y; h.trans (a _)) (let ⟨_, h⟩ := b z; h.trans (c _))⟩,
    fun X Y f e r h ⟨⟨x, a⟩, b⟩ => ⟨⟨e x, fun z => (h z _).trans_le (by simpa using a (e z))⟩, fun y => let ⟨v, c⟩ := b (e.symm y); ⟨e.symm v, c.trans_eq (by simp [h (e.symm v)])⟩⟩,
    fun p => Real.cos p.1, by fun_prop, ⟨⟨Real.pi, by simp⟩, fun x => ⟨0, Real.neg_one_le_cos x⟩⟩, ⟨0, fun x => Real.cos_le_one x⟩, fun y => ⟨0, by simp⟩⟩
