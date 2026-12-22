import OMAStatements.S_mo_325948
open OMA.S_mo_325948

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E s c d e l m A
  have k x y : E x y = D x y + A x y := by simp [A]
  clear_value A
  have q x y : A x y = A y x := by grind
  have H x y z : g (A x y) (C z) + g y (C (A x z)) = g y (endDeriv D C x z) := by
    simp only [k, endDeriv, map_add, map_sub, AddMonoidHom.add_apply] at *
    linear_combination l x y (C z) - m x y z
  constructor
  · intro x y z
    grind [H x z y, H y z x, H z y x]
  · intro x y z w
    simp [curvature, ← d, k]
    ring
