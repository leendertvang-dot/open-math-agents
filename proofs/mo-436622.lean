import OMAStatements.S_mo_436622
import Mathlib
open OMA.S_mo_436622

theorem OMA.solution : type_of% @OMA.S_mo_436622.main := by
  have r : y⁻¹ * x ^ 2 * y = x ^ 3 := mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Set.mem_singleton _))
  have k n : y⁻¹ * x ^ (2 * n) * y = x ^ (3 * n) := by
    rw [pow_mul, pow_mul, ← r]
    simpa using (conj_pow (a := y⁻¹) (b := x ^ 2) (i := n)).symm
  let f : BS23 →* BS23 := PresentedGroup.toGroup (f := ![x ^ 6, y]) (by rintro _ rfl; simpa [← pow_mul, mul_inv_eq_one] using k 6)
  have a : f x = x ^ 6 := PresentedGroup.toGroup.of _
  have b : f y = y := PresentedGroup.toGroup.of _
  have c : y * x ^ 6 * y⁻¹ = x ^ 4 := by rw [← k 2]; group
  refine ⟨f, a, b, PresentedGroup.generated_by _ f.range (Fin.forall_fin_two.2 ⟨⟨y⁻¹ * x * y * x⁻¹ * (y * x * y⁻¹ * x⁻¹), ?_⟩, y, b⟩)⟩
  simp only [map_mul, map_inv, a, b, c, k 3]
  change _ = x
  group
