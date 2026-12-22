import OMAStatements.S_mo_161032
open OMA.S_mo_161032

theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨fun α t => ⟨⟨fun h s r x => h x s r, fun h x s r => h s r x⟩, fun h s r x => h x s r, fun h x s r => h s r x⟩, ⟨fun h t => (h _ t fun _ _ => trivial).imp fun _ => And.left, fun h φ t g => (h t).imp fun s a => ⟨a, g s a⟩⟩, ⟨fun h t => (h _ t fun _ _ => trivial).imp fun _ => And.left, fun h φ t g => (h t).imp fun s a => ⟨a, g s a⟩⟩, ⟨fun h a b c d e => h (R a) a (fun _ => id) b d c e, ?_⟩, ⟨fun h a b c d e => h (R · c) c (fun _ => id) b e a d, ?_⟩, ⟨fun h t a b c d => h (R b) t ⟨b, d, fun _ => id⟩ a c, ?_⟩, fun h t a b c d => h (R · b) t ⟨b, d, fun _ => id⟩ a c, ?_⟩ <;> grind [G, F, H, P]
