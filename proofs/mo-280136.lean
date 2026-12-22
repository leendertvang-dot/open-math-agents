import OMAStatements.S_mo_280136
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_280136.main := by
  refine ⟨fun k M Y _ _ _ _ _ d e a b => ⟨fun s f m => ?_, fun f => ?_, fun f g h => ?_⟩, ⟨fun X A M T _ _ _ _ p q r s t u v w a b c d e f g => ⟨fun x m => ?_, fun x y m => ?_⟩, fun I J A _ B _ X _ M _ Y _ p q r s t u v w => ⟨fun P ⟨a, b, c⟩ => ⟨a, b, fun i j x m => ?_⟩, fun P ⟨a, b, c⟩ => ⟨a, b, fun i j x m => ?_⟩, fun _ => rfl, fun _ => rfl⟩⟩, fun I J o A _ B _ M _ Y _ i c p q r s t u v a b d e f g h => ⟨fun P ⟨j, k, l⟩ => ⟨fun _ _ => k _ _ _ _, fun x m => ?_⟩, fun P ⟨j, k⟩ => ⟨fun _ _ _ x y m => ?_, fun _ _ _ x m y => ?_, fun _ _ x m => ?_⟩, fun P ⟨j, _⟩ => ?_, fun P => ?_⟩, fun k M Y Z _ _ _ _ _ _ _ d e f p a s g m => ?_, fun E F _ _ d e p a b c s t => ⟨fun z h => ?_, fun x h ⟨w, i⟩ => ?_⟩⟩
  · simp [a, b]
  · simp [sub_eq_zero]
  · simp
  · simp [a, b, c, d]
  · simp only [e, f, g, map_add, AddMonoidHom.add_apply]
    abel
  · simp [c]
  · simp [c]
  · simp [l, f, g]
  · simp [d]
  · simp [e, j]
  · simp [k, h]
  · ext x y m z
    simp [← j, a]
  · ext x m
    simp [b]
  · simp [a]
  · obtain ⟨x, rfl⟩ := s z
    obtain ⟨y, i, j⟩ := t (d x) (a x) (by rw [← c, h])
    exact ⟨x - y, by simp [j], by simp [i]⟩
  · obtain ⟨y, rfl⟩ := s w
    obtain ⟨z, j, k⟩ := t (x - d y) (by simp [h, a]) (by simp [i, c])
    exact ⟨z + y, by simp [k]⟩
