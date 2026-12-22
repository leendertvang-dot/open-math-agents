import OMAStatements.S_mo_277648
import Mathlib
open Matrix OMA.S_mo_277648

lemma cs (a : ℝ) (v : Triple) : crosses (a • v) = (a*a) • crosses v := by
  ext i : 1
  fin_cases i <;> simp [crosses, smul_smul]

lemma cc (v : Triple) : crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crosses, crossProduct, dotProduct, Fin.sum_univ_three] <;> ring

lemma rp (v : Triple) (h : v 0 ≠ 0) : 0 < radius v :=
  (norm_pos_iff.mpr (by simpa using h)).trans_le (le_max_left _ _)

lemma sets (v : Triple) (z : Vec) : (∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z) ↔ z ∈ signed (crosses v) := by
  simp [signed, crosses, Fin.exists_fin_succ, cross_self, Set.mem_range] <;> grind [cross_anticomm]

lemma ns (v : Triple) (a : ℝ) (h : 0 < a) : normalize (a • v) = normalize v := by
  have e : radius (a • v) = a * radius v := by
    simp [radius, norm_smul, abs_of_pos h, mul_max_of_nonneg _ _ h.le]
  simp [OMA.S_mo_277648.normalize, e, h.ne', smul_smul, mul_comm]

lemma negmem (v : Triple) (z : Vec) : -z ∈ signed v ↔ z ∈ signed v := by
  simp [signed, neg_eq_iff_eq_neg, or_comm]

theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  constructor
  · intro v
    refine ⟨Set.ext (sets v), ?_⟩
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      have h1 i j : v i ⨯₃ v j ∈ signed (crosses v) := (sets v _).1 ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      rcases ha with rfl | ⟨i,rfl | rfl⟩ <;> rcases hb with rfl | ⟨j,rfl | rfl⟩ <;> simp [h1, negmem] <;> exact Or.inl rfl
    · intro h
      obtain ⟨a,⟨i,rfl⟩,b,⟨j,rfl⟩,rfl⟩ := (sets _ _).2 h
      exact ⟨_,Or.inr ⟨i,Or.inl rfl⟩,_,Or.inr ⟨j,Or.inl rfl⟩,rfl⟩
  · intro v h
    have hv : v 0 ≠ 0 := fun e => by simp [e] at h
    have hw : crosses v 0 ≠ 0 := by intro e; change v 1 ⨯₃ v 2 = 0 at e; simp [e] at h
    let a := (radius (crosses v))⁻¹
    let b := (a*a)*(v 0 ⬝ᵥ (v 1 ⨯₃ v 2))
    have hb : b ≠ 0 := mul_ne_zero (mul_self_ne_zero.2 (inv_ne_zero (rp _ hw).ne')) h
    have e : crosses (step v) = b • v := by change crosses (a • crosses v) = _; rw [cs, cc, smul_smul]
    let c := (radius (b • v))⁻¹ * b
    have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (rp _ (smul_ne_zero hb hv)).ne') hb
    have f : step (step v) = c • v := by rw [step, e, OMA.S_mo_277648.normalize, smul_smul]
    rw [f, step, cs, ns _ _ (mul_self_pos.mpr hc)]
    rfl
