import OMAStatements.S_mo_250201

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_250201.main := by
  refine fun L _ => ⟨fun ⟨n, ⟨e⟩⟩ => ⟨n, fun i => ⟨⟨(e · i), by simp⟩, by simp⟩, e.injective,
    fun i a => (e.surjective fun _ => a).imp fun _ h => by simp [h],
    fun i j h a b => (e.surjective fun k => if k = i then a else b).imp fun _ t => by simp [t, h.symm]⟩,
    fun ⟨n, f, h, s, p⟩ => ⟨n, ⟨RelIso.ofSurjective (orderEmbeddingOfInjective (⟨fun x i => f i x, fun _ _ => by ext; simp⟩ : InfHom L _) h) fun v => ?_⟩⟩⟩
  choose w a b using fun i j => show ∃ x, f i x = v i ∧ f j x = v j from
    if e : i = j then by simpa [e] using s j (v j) else p i j e _ _
  refine ⟨univ.sup' (by simp) fun i => univ.inf' (by simp) (w i), funext fun k => (map_finset_sup' (f k) _ _).trans ?_⟩
  apply le_antisymm <;> simp [map_finset_inf']
  exacts [fun i => ⟨k, (b i k).le⟩, ⟨k, fun j => (a k j).ge⟩]
