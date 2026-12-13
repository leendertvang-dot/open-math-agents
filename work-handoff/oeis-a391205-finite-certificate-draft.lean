import OMAReductions.R_oeis_a391205_R1_H1_R3_H1_R1
import Mathlib

/-! Scratch certificate harness for A391205 finite leaf.
Not compiled; not an upstream proof. Keep under work-handoff.
AI assistance: ChatGPT GPT-6.2.
The exhaustive independent BigInt run is documented in research/2026-12-13-a391205-finite-sieve.md.
The remaining tasks are the suffix-coverage lemma and a kernel-checked certificate.
-/

namespace A391205FiniteDraft

def has7 (n : ℕ) : Bool := (Nat.digits 10 n).contains 7

def admissible (r : ℕ) : Bool :=
  decide (r % 2 = 1 ∧ r % 10 ≠ 5)

def badSuffix (d r : ℕ) : Bool :=
  admissible r && (List.range 14).all (fun i =>
    !(has7 (r ^ (i+1) % 10^d)))

def survivors : ℕ → List ℕ
  | 0 => [0]
  | d+1 => (survivors d).flatMap (fun x =>
      ((List.range 10).map (fun t => x + t * 10^d)).filter
        (badSuffix (d+1)))

def fullHit (r : ℕ) : Bool :=
  (List.range 14).any (fun i => has7 (r ^ (i+1)))

def certificate : Bool :=
  (survivors 12).all (fun r => decide (r < 3) || fullHit r)

/- Independent expected survivor counts:
[2,12,35,79,186,448,1011,2375,5517,12706,29201,67210].
Expected certificate = true.
First try evaluating the harness locally; evaluation is NOT a kernel proof.
For kernel check try decide +kernel on smaller partitioned certificates.
Do not use native_decide without confirming project axiom policy.
-/

-- Conditional bridge: prove these two lemmas separately using pinned Mathlib.
-- No theorem named OMA.solution until the missing pieces are verified.
def Coverage : Prop :=
  ∀ m : ℕ, m < 10^12 → m%2=1 → m%10≠5 →
    (∀ k : ℕ, 1 ≤ k → k ≤ 14 → 7 ∉ Nat.digits 10 (m^k)) →
    m ∈ survivors 12

def CheckedCertificate : Prop :=
  ∀ r ∈ survivors 12, 3 ≤ r →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 7 ∈ Nat.digits 10 (r^k)

theorem finite_from_certificate
    (hc : Coverage) (hv : CheckedCertificate) :
    OMA.R_oeis_a391205_R1_H1_R3_H1_R1.H1 := by
  intro m hm hlo hodd hfive
  by_contra h
  have hn : ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      7 ∉ Nat.digits 10 (m^k) := by
    intro k _ hk hmem
    exact h ⟨k, hk, hmem⟩
  obtain ⟨k, _, hk, hmem⟩ := hv m (hc m hlo hodd hfive hn) hm
  exact h ⟨k, hk, hmem⟩

end A391205FiniteDraft
