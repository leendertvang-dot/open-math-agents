import OMAStatements.S_mo_405454

theorem OMA.solution : type_of% @OMA.S_mo_405454.main := by
  intro I u h s m
  refine ⟨fun f k => ?_, fun n x => u x - n, fun n => ⟨h.sub (BoxIntegral.integrable_const _), fun x => by simp⟩, fun ⟨l, k⟩ => let ⟨n, i⟩ := exists_nat_gt (u 0 - l 0); i.not_ge (le_sub_comm.1 (k ⟨n, rfl⟩ 0))⟩
  have b : BddAbove (Set.range f) := ⟨u, Set.forall_mem_range.2 fun n => (k n).2⟩
  refine ⟨⨆ n, f n, ?_, ciSup_le fun n => (k n).2, isLUB_ciSup b⟩
  convert m _ (partialSups f).monotone fun n => ?_ with x
  · rw [← ciSup_partialSups_eq b, iSup_apply]
  · induction n with
    | zero => exact k 0
    | succ n i => exact partialSups_add_one f n ▸ ⟨s _ _ i.1 (k _).1 i.2 (k _).2, sup_le i.2 (k _).2⟩
