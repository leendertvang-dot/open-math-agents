import OMAStatements.S_mo_295336
import Mathlib
open OMA.S_mo_295336

theorem OMA.solution : type_of% @OMA.S_mo_295336.main := by
  have p n : (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧ 0 < (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
    induction n with
    | zero => simp [pellSeq]
    | succ n i => simp only [pellSeq]; grind
  have z {k : Type} [Field k] (s : k) (c : (2 : k) ≠ 0) (d : s * s = 2) : s ≠ -s := fun h => c (mul_self_eq_zero.1 (by grind))
  have t {k : Type} [Field k] (s u v : k) (d : s * s = 2) (h : u * u - 2 * (v * v) = 0) : u = s * v ∨ u = -(s * v) := mul_self_eq_mul_self_iff.1 (by grind)
  refine ⟨⟨fun R _ u v => ?_, fun k _ s c d => ⟨?_, fun X Y e f => ?_, ?_, fun u v e f => ?_⟩, fun n => ⟨(p n).1, ?_⟩⟩, fun R _ u v => ?_, fun k _ u v c d e f => by
    simp only [tacParam]
    generalize h : u * u - 2 * (v * v) = w at *
    field_simp
    grind, fun k _ c => ⟨?_, fun X Y e f => ?_⟩, fun k _ s c d => ⟨?_, ?_, ?_, fun u v e f => ?_⟩, fun n => ⟨?_, ?_⟩⟩ <;> grind [pellHom, pellParam, projEq1, projEq2, pellSeq, tacHom, tacParam, tacIntSeq]
