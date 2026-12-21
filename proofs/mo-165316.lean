import OMAStatements.S_mo_165316
import Mathlib

open Subgroup commutatorElement

abbrev F := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def c : F := ⟨!![2, 2; 0, 2], by decide⟩

def a : F := ⟨!![0, 1; 2, 0], by decide⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro h
  have hc := fun i : ℕ => pow_mem (mem_zpowers c) i
  have hF : IsCoatom (zpowers c) := by
    refine ⟨fun htop => ?_, fun N hN => ?_⟩
    · exact (by decide : ¬ a * c = c * a) (setLike_mul_comm (s := zpowers c) (htop ▸ mem_top a) (mem_zpowers c))
    · obtain ⟨hMN, y, hyN, hyM⟩ := SetLike.lt_iff_le_and_exists.1 hN
      refine eq_top_iff.2 fun x _ => ?_
      rcases (by decide : ∀ g x : F, (∀ i < 6, g ≠ c ^ i) →
        (∃ i < 6, x = c ^ i) ∨ ∃ i < 6, ∃ j < 6, x = c ^ i * g * c ^ j) y x
        (fun i _ hi => hyM (hi ▸ hc i)) with ⟨i, _, rfl⟩ | ⟨i, _, j, _, rfl⟩
      · exact hMN (hc i)
      · exact mul_mem (mul_mem (hMN (hc i)) hyN) (hMN (hc j))
  let p : ULift (F × Multiplicative ℤ) →* F := (MonoidHom.fst _ _).comp MulEquiv.ulift.toMonoidHom
  have hp : Function.Surjective p := fun x => ⟨⟨(x, 1)⟩, rfl⟩
  obtain ⟨-, h2⟩ := h _ ⟨(zpowers c).comap p, isCoatom_comap_of_surjective hp hF,
    .of_setLike_mul_comm fun x hx y hy => ULift.ext _ _
      (Prod.ext (setLike_mul_comm (s := zpowers c) (a := p x) (b := p y) hx hy) (mul_comm _ _))⟩
  have h3 := map_derivedSeries_eq hp 2
  rw [h2, Subgroup.map_bot] at h3
  have hmem : ⁅⁅a, c⁆, ⁅a, c ^ 2⁆⁆ ∈ derivedSeries F 2 :=
    commutator_mem_commutator (commutator_mem_commutator (mem_top _) (mem_top _))
      (commutator_mem_commutator (mem_top _) (mem_top _))
  exact absurd (mem_bot.1 (h3 ▸ hmem)) (by decide)
