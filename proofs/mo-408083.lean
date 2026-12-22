import OMAStatements.S_mo_408083
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B s i C
  have a x y z : B ⁅y, x⁆ z = -B ⁅x, y⁆ z := by simp [← lie_skew y x, -lie_skew]
  have c x y z : C x y z = C y z x := (i x y z).trans (s _ _)
  have d x y z : C z y x = -C x y z := (a ..).trans (neg_inj.2 (c ..).symm)
  have z x y : C x x y = 0 := by simp [C]
  refine ⟨fun x y z => ⟨a .., (c ..).trans (d ..), d .., c .., by rw [c, c]⟩, fun x y => ⟨z .., (c ..).trans (z ..), (c x x y).symm.trans (z ..)⟩, fun x y z w => ?_⟩
  have := congr(B $(lie_jacobi z x y) w)
  simp only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] at this
  rw [a z, a x, a y, ← neg_add, ← neg_add, this, neg_zero]
