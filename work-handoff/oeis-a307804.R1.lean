import OMAStatements.S_oeis_a307804
import Mathlib

-- Uncompiled draft. Reserve and validate before submitting.
namespace OMA.R_oeis_a307804_R1
open Finset OMA.S_oeis_a307804
def H1 : Prop :=
  ∀ (b : ℕ → ℚ), b 1 = 1 → ∀ n k, 0 < k → k < n →
    table b n k =
      (∑ j ∈ Icc 2 (n-k+1), aux b (j-1) * (n.choose j : ℚ) *
        table b (n-j+1) k) / ((n : ℚ)-k)
def H2 : Prop :=
  ∀ (b : ℕ → ℚ) (hb : b 1 = 1) n k,
    table b (n+1) (k+1) = ∑ j ∈ Icc k n,
      (j.choose k : ℚ) * inverseEuler b hb (j-k) * table b n j
def H3 : Prop :=
  ∀ n k, graphEntry n k = table connectedCount n k
private theorem table_above (b : ℕ → ℚ) (k : ℕ) :
    ∀ n, n < k → table b n k = 0 := by
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    cases n with
    | zero => simp [table]
    | succ n =>
      rw [table]
      apply Finset.sum_eq_zero
      intro i hi
      rw [ih (n-i) (by omega), mul_zero]
private theorem table_diag (b : ℕ → ℚ) (hb : b 1 = 1) (n : ℕ) :
    table b n n = 1 := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [table, Finset.sum_eq_single 0]
    · simp [hb, ih]
    · intro i hi hne
      have hil : i < n+1 := Finset.mem_range.mp hi
      rw [table_above b n (n-i) (by omega), mul_zero]
    · simp
private theorem connected_one : connectedCount 1 = 1 := by
  classical
  unfold connectedCount
  rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
  have heq : (univ.filter (fun G : Matrix 1 => Regular G ∧ Connected G)) =
      {fun _ _ => (2 : Fin 3)} := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro h
      funext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst i
      subst j
      have hrow := h.1.1 0
      apply Fin.ext
      simpa using hrow
    · rintro rfl
      constructor
      · constructor <;> intro i <;> simp
      · intro A hne hproper
        exfalso
        obtain ⟨i, hi⟩ := hne
        apply hproper
        ext j
        have hj : j = i := Subsingleton.elim _ _
        simp [hj, hi]
  rw [heq]
  simp
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a307804.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_⟩
  · intro b hb
    exact ⟨table_diag b hb, h1 b hb, h2 b hb⟩
  · refine ⟨connected_one, ?_, ?_, ?_⟩
    · intro n
      rw [h3]
      exact table_diag connectedCount connected_one n
    · intro n k hk hkn
      simp only [h3]
      exact h1 connectedCount connected_one n k hk hkn
    · intro n k
      simp only [h3]
      exact h2 connectedCount connected_one n k
end OMA.R_oeis_a307804_R1
