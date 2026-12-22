import OMAStatements.S_mo_471617
open OMA.S_mo_471617

theorem OMA.solution : type_of% @OMA.S_mo_471617.main := by
  intro U T
  have K G (h : ∀ x, T.mem x G → ¬ isEdge T.edge x) (c : ∀ X Y, X ≠ Y → isUnion T.mem G X Y → isConnected T.mem T.edge X Y) : ∃ a, isNode T.edge a ∧ ¬ T.mem a G := by
    have := T.nodes_exhaust G
    grind [isSCG, isSimple, isContinuous, isSeparate, isGraph, isEdge]
  have N a : isNode T.edge a → isElm T.mem a := fun ⟨b, x, h⟩ => by
    have ⟨z, i⟩ := T.elements a
    have := T.simplicity x a b
    have := T.simplicity x b a
    grind [isAtom]
  by_cases h : ∃ a, isNode T.edge a
  · have ⟨a, h⟩ := h
    have ⟨G, g⟩ := T.comprehension _ ⟨a, N a h, h⟩
    have ⟨b, i, j⟩ := K G (fun x h => T.dichotomy x ((g x).1 h).2) fun X Y _ u => by
      have ⟨p, i⟩ := T.elements X
      have ⟨q, j⟩ := T.elements Y
      have := T.edges_total p q
      grind [isUnion, isConnected]
    exact j ((g b).2 ⟨N b i, i⟩)
  · have ⟨u⟩ := T.nonempty
    have ⟨a, i⟩ := T.elements u
    have ⟨b, i, _⟩ := K a (fun x _ ⟨p, q, e⟩ => h ⟨p, q, x, .inl e⟩) fun X Y n u => by
      have ⟨p, i⟩ := T.elements X
      have ⟨q, j⟩ := T.elements Y
      have := T.extensionality X Y
      have := T.flatness
      grind [isUnion]
    exact h ⟨b, i⟩
