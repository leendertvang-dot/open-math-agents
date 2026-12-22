import OMAStatements.S_mo_223525
open OMA.S_mo_223525 Formula

def ev : ℕ → Formula → Prop
  | _, atom _ => True
  | _, falsum => False
  | n, imp p q => ev n p → ev n q
  | n, conj p q => ev n p ∧ ev n q
  | n, box p => ∀ m < n, ev m p

theorem sound {c p} (h : Derivable c p) : ∀ n, ev n p := by
  induction h with
  | tautology p h =>
    have k n p : propositionalValue (ev n) p ↔ ev n p := by induction p <;> simp_all [propositionalValue, ev]
    exact fun n => (k n p).1 (h _)
  | loeb p => exact fun n h m => m.strong_induction_on fun m i l => h m l fun k j => i k j (j.trans l)
  | coNecessitation _ _ i => exact fun n => i _ n n.lt_add_one
  | _ => simp_all [ev] <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_223525.main := by
  intro Γ h
  have a := sound h 0
  have b := sound h 1
  simp [Formula.equiv, neg, ev] at a b
  exact ⟨fun d => a (sound d 0), fun d => sound d 1 (b.2 a)⟩
