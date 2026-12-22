import OMAStatements.S_mo_299830
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_299830.main := by
  intro I _ U _ ⟨j, i, r⟩
  refine ⟨j.comp ⟨⟨⟨Germ.const, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩,
    j.comp ⟨⟨⟨Germ.map Germ.const, rfl⟩, by rintro ⟨⟩ ⟨⟩; rfl⟩, rfl, by rintro ⟨⟩ ⟨⟩; rfl⟩,
    RingHom.injective _, RingHom.injective _, fun s => ⟨r s, r s⟩, ?_⟩
  rintro ⟨s⟩ h
  by_contra! n
  exact h _ (Eventually.exists (Quotient.exact (i (n.1.trans n.2.symm)))).choose_spec
