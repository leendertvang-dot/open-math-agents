import OMAStatements.S_mo_291281
import Mathlib
open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p hp
  have hs := Ideal.Quotient.mk_surjective (I := p)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) hs
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk p) hs
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) :=
    map_maximalIdeal_of_surjective _ hs
  have hcm (I : Ideal R) : (I.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = I ⊔ p := by
    rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hmax : maximalIdeal R = (maximalIdeal (R ⧸ p)).comap (Ideal.Quotient.mk p) :=
    (maximalIdeal_comap _).symm
  constructor
  · rintro ⟨x, hx⟩
    have hprin : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨⟨Ideal.Quotient.mk p x, ?_⟩⟩
      rw [← hmap, hx, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        Set.image_singleton]
    by_cases hF : IsField (R ⧸ p)
    · let := hF.toField
      infer_instance
    · have key := (IsDiscreteValuationRing.TFAE (R ⧸ p) hF).out 4 3
      exact (key.1 hprin).1
  · intro hdim hic
    by_cases hF : IsField (R ⧸ p)
    · refine ⟨0, ?_⟩
      rw [hmax, (isField_iff_maximalIdeal_eq.1 hF), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      simp
    · have hne : maximalIdeal (R ⧸ p) ≠ ⊥ := isField_iff_maximalIdeal_eq.not.mp hF
      have hP : IsIntegrallyClosed (R ⧸ p) ∧ ∃! P : Ideal (R ⧸ p), P ≠ ⊥ ∧ P.IsPrime :=
        ⟨hic, maximalIdeal (R ⧸ p), ⟨hne, inferInstance⟩, fun P ⟨hP0, hPp⟩ =>
          IsLocalRing.eq_maximalIdeal (hPp.isMaximal_of_ne_bot hP0)⟩
      obtain ⟨⟨y, hy⟩⟩ := ((IsDiscreteValuationRing.TFAE (R ⧸ p) hF).out 3 4).1 hP
      obtain ⟨x, rfl⟩ := hs y
      refine ⟨x, ?_⟩
      rw [hmax, show maximalIdeal (R ⧸ p) = (Ideal.span {x}).map (Ideal.Quotient.mk p) by
        rw [hy, Ideal.map_span, Set.image_singleton], hcm, sup_comm]
