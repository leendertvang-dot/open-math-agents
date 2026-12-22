import OMAStatements.S_mo_5934

theorem OMA.solution : type_of% @OMA.S_mo_5934.main :=
  fun _ _ _ => ⟨⟨fun h f a g b => h b f a, fun h g a f b => h b g a⟩,
    Set.Subset.antisymm (fun f h g i => h g (Subgroup.subset_closure i)) fun f h g i => (Subgroup.closure_le (OMA.S_mo_5934.stab {f})).2 (fun x a _ b => b ▸ h x a) i f rfl,
    ⟨Set.Subset.antisymm (fun f h g i => h g fun _ a => a g i) fun f h g i => i f h, fun _ h g i f a => h.ge a g i⟩,
    le_antisymm (fun g h f a => h f fun _ b => b f a) fun g h f a => a g h, fun _ h f a g i => h.ge i f a⟩
