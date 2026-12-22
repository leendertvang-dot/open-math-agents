import OMAStatements.S_mo_418731
import Mathlib

-- Problem: mo-418731
-- Upstream: https://mathoverflow.net/questions/418731
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_418731.main := by
  intro U u
  constructor <;> exact ⟨fun h => by
      choose f p q using h.exists_gt
      exact ⟨f, fun k => Germ.coe_lt.2 (le_cofinite_iff_compl_singleton_mem.2 (fun n => U.compl_mem_iff_notMem.2 (u n)) ((Set.finite_Iic k).subset fun n h => (q n).le.trans (not_lt.1 h))), Eventually.of_forall p⟩,
    by
      rintro ⟨⟨f⟩, h, p⟩
      exact Set.infinite_of_forall_exists_gt fun k => let ⟨n, a, b⟩ := ((Germ.coe_lt.1 (h k)).and p).exists; ⟨_, b, a⟩⟩
