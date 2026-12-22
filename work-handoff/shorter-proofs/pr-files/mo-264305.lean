import OMAStatements.S_mo_264305

theorem OMA.solution : type_of% @OMA.S_mo_264305.main := by
  intro I _ _ _ T L M _ C g φ G n m
  obtain ⟨b, h, k⟩ := T (Σ i, {a // G i a}) (·.1)
    (fun s t => s.1 ≤ t.1 ∧ ∀ j p q, s.2.1 ⟨j, p⟩ = t.2.1 ⟨j, q⟩)
    (fun t => ⟨le_rfl, fun _ _ _ => rfl⟩)
    (fun ⟨h, e⟩ ⟨h', f⟩ => ⟨h.trans h', fun j p q => (e j p (p.trans h)).trans (f j _ q)⟩)
    (·.1)
    (by rintro ⟨i, a, _⟩ ⟨_, c, _⟩ ⟨h, e⟩ rfl; congr; ext j; exact e j j.2 j.2)
    (fun t i h => ⟨⟨i, fun j => t.2.1 ⟨j, j.2.trans h⟩, fun c p => t.2.2 c (p.trans h)⟩, rfl, h, fun _ _ _ => rfl⟩)
    (by rintro ⟨i, a, _⟩ ⟨_, c, _⟩ r ⟨h, e⟩ ⟨_, f⟩ rfl; congr; ext j; exact (e j j.2 (j.2.trans h)).trans (f j j.2 _).symm)
    (fun i => let ⟨a, h⟩ := n i; ⟨⟨i, a, h⟩, rfl⟩)
    (fun i => (Cardinal.mk_congr (.sigmaSubtype i)).trans_lt (m i))
  refine ⟨fun j => (b j).2.1 ⟨j, (h j).ge⟩, fun c => ?_⟩
  convert (b (g c)).2.2 c (h _).ge using 2 with j
  exact (k j _ j.2).2 j _ _
