import OMAStatements.S_mo_426463

theorem OMA.solution : type_of% @OMA.S_mo_426463.main := by
  refine ⟨fun R _ h => ?_, fun R _ h => ?_⟩
  · have t (x y z : R) : x * y * z + x * y * z = 0 := by
      linear_combination (norm := noncomm_ring) h x y * z - y * h x z + h (y * z) x
    exact ⟨t, fun k x y z l => k _ (t x y z) ▸ List.foldl_fixed' zero_mul l⟩
  · have t : (2 : R) = 0 := by simpa [eq_neg_iff_add_eq_zero, one_add_one_eq_two] using h 1 1
    exact ⟨t, fun x y => by linear_combination (norm := noncomm_ring) h x y - t * (y * x)⟩
