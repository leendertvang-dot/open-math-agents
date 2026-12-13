import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey
import Mathlib

-- Uncompiled candidate for Erdos162.erdos_162.R1.H2.R1.H1.R2, H2.
namespace RamseyMonotonicityDraft
open Finset SimpleGraph

lemma finiteRamsey {V : Type} (G : SimpleGraph V) :
    ∀ (k l : ℕ) (S : Finset V), 2 ^ (k + l) ≤ S.card →
      (∃ T : Finset V, T ⊆ S ∧ G.IsNClique k T) ∨
      (∃ T : Finset V, T ⊆ S ∧ Gᶜ.IsNClique l T) := by
  classical
  intro k
  induction k with
  | zero =>
    intro l S hS
    exact Or.inl ⟨∅, by simp, by simp⟩
  | succ k ihk =>
    intro l
    induction l with
    | zero =>
      intro S hS
      exact Or.inr ⟨∅, by simp, by simp⟩
    | succ l ihl =>
      intro S hS
      have hp : 0 < S.card := lt_of_lt_of_le (by positivity) hS
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
      let A := (S.erase v).filter (fun w => G.Adj v w)
      let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
      have hA : A ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hB : B ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hpart : A.card + B.card = (S.erase v).card := by
        exact Finset.card_filter_add_card_filter_not (s := S.erase v) (fun w => G.Adj v w)
      have herase := Finset.card_erase_add_one hv
      have hpow : 2 ^ (k.succ + l.succ) = 2 * 2 ^ (k + l.succ) := by
        rw [show k.succ + l.succ = (k + l.succ) + 1 by omega, pow_succ]
        omega
      have hpow' : 2 ^ (k.succ + l) = 2 ^ (k + l.succ) := by
        congr 1 <;> omega
      rw [hpow] at hS
      by_cases ha : 2 ^ (k + l.succ) ≤ A.card
      · rcases ihk l.succ A ha with ⟨T, hT, hTc⟩ | ⟨T, hT, hTc⟩
        · refine Or.inl ⟨insert v T, ?_, hTc.insert ?_⟩
          · exact Finset.insert_subset_iff.mpr ⟨hv, hT.trans hA⟩
          · intro w hw
            exact (Finset.mem_filter.mp (hT hw)).2
        · exact Or.inr ⟨T, hT.trans hA, hTc⟩
      · have hb : 2 ^ (k.succ + l) ≤ B.card := by
          rw [hpow']
          omega
        rcases ihl B hb with ⟨T, hT, hTc⟩ | ⟨T, hT, hTc⟩
        · exact Or.inl ⟨T, hT.trans hA, hTc⟩
        · refine Or.inr ⟨insert v T, ?_, hTc.insert ?_⟩
          · exact Finset.insert_subset_iff.mpr ⟨hv, hT.trans hB⟩
          · intro w hw
            have hw' := Finset.mem_filter.mp (hT hw)
            exact (SimpleGraph.compl_adj G v w).mpr
              ⟨(Finset.mem_erase.mp hw'.1).1.symm, hw'.2⟩

lemma diagonal_exists (k : ℕ) :
    {n : ℕ | ∀ G : SimpleGraph (Fin n),
      (completeGraph (Fin k)).IsContained G ∨
      (completeGraph (Fin k)).IsContained Gᶜ}.Nonempty := by
  classical
  refine ⟨2 ^ (k + k), ?_⟩
  intro G
  have h := finiteRamsey G k k Finset.univ (by simp)
  rcases h with ⟨T, _, hT⟩ | ⟨T, _, hT⟩
  · exact Or.inl ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hT.not_cliqueFree)
  · exact Or.inr ((SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hT.not_cliqueFree)

lemma diagonal_mono : Monotone SimpleGraph.diagonalRamsey := by
  intro a b hab
  unfold SimpleGraph.diagonalRamsey SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  apply Nat.sInf_le
  have h := Nat.sInf_mem (diagonal_exists b)
  intro G
  rcases h G with hG | hG
  · left
    apply (SimpleGraph.not_cliqueFree_iff_top_isContained a).mp
    intro ha
    exact hG.not_cliqueFree (ha.mono hab)
  · right
    apply (SimpleGraph.not_cliqueFree_iff_top_isContained a).mp
    intro ha
    exact hG.not_cliqueFree (ha.mono hab)

theorem log_diagonal_mono : Monotone (fun j : ℕ =>
    Real.log (SimpleGraph.diagonalRamsey j : ℝ)) := by
  intro a b hab
  have h := diagonal_mono hab
  by_cases hz : SimpleGraph.diagonalRamsey a = 0
  · rw [hz, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · have hp : (0 : ℝ) < (SimpleGraph.diagonalRamsey a : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    exact Real.log_le_log hp (by exact_mod_cast h)
end RamseyMonotonicityDraft
