import OMAStatements.S_mo_171438
open OMA.S_mo_171438

theorem OMA.solution : type_of% @OMA.S_mo_171438.main := by
  refine ⟨fun M C => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => .rfl⟩, fun A s => ⟨rfl, ?_⟩, ⟨⟨not, fun n => ?_⟩, rfl⟩, fun ⟨⟨_, e⟩, h⟩ => ?_⟩
  · rintro ⟨X, f, o, m⟩ (rfl : X = A) h
    have h : f (1 : Nat) = s := eq_of_heq h
    obtain rfl : f = (iterFlow X s).act := funext fun n => by
      induction n with
      | zero => exact o
      | succ n i => exact (m n (1 : Nat)).trans (by rw [h, i]; rfl)
    rfl
  · induction n with
    | zero => rfl
    | succ n i => exact funext fun x => congrArg not (congrFun i x)
  · subst h
    exact absurd (congrFun (e (1 : Nat)) false) Bool.false_ne_true
