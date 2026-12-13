import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R3
import Mathlib
import Std.Tactic.BVDecide

-- UNCOMPILED candidate. Do not submit until reserved and checked.
-- Parent reduction by @remuonageru, PR #165212.
-- Credit: @leendertvang-dot
open Finset
private def enc (n : ℕ) : BitVec 10 := BitVec.ofNat 10 n
private def bmin (a b : BitVec 10) : BitVec 10 := if a ≤ b then a else b
private def bmax (a b : BitVec 10) : BitVec 10 := if a ≤ b then b else a

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem core (a0 a1 a2 a3 a4 t0 t1 t2 t3 t4 u0 u1 u2 u3 u4 : BitVec 10) :
  a0 ≤ 23 → a1 ≤ 23 → a2 ≤ 23 → a3 ≤ 23 → a4 ≤ 23 →
  a0+a1+a2+a3+a4 = 23 →
  t0 ≤ a0 → t1 ≤ a1 → t2 ≤ a2 → t3 ≤ a3 → t4 ≤ a4 →
  u0 ≤ a0 → u1 ≤ a1 → u2 ≤ a2 → u3 ≤ a3 → u4 ≤ a4 →
  (a0 * a1 + bmin (t0+t1+t3) (t2+t4) +
    bmin (u0+u1+u3) (u2+u4) ≤ 25 + bmax (t0*t1) (u0*u1)) ∨
  (a1 * a2 + bmin (t1+t2+t4) (t3+t0) +
    bmin (u1+u2+u4) (u3+u0) ≤ 25 + bmax (t1*t2) (u1*u2)) ∨
  (a2 * a3 + bmin (t2+t3+t0) (t4+t1) +
    bmin (u2+u3+u0) (u4+u1) ≤ 25 + bmax (t2*t3) (u2*u3)) ∨
  (a3 * a4 + bmin (t3+t4+t1) (t0+t2) +
    bmin (u3+u4+u1) (u0+u2) ≤ 25 + bmax (t3*t4) (u3*u4)) ∨
  (a4 * a0 + bmin (t4+t0+t2) (t1+t3) +
    bmin (u4+u0+u2) (u1+u3) ≤ 25 + bmax (t4*t0) (u4*u0)) := by
  unfold bmin bmax
  bv_decide

private theorem enc_le {x y : ℕ} (hx : x < 1024) (hy : y < 1024) :
    enc x ≤ enc y ↔ x ≤ y := by
  change (enc x).toNat ≤ (enc y).toNat ↔ x ≤ y
  simp [enc, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
private theorem enc_add (x y : ℕ) : enc (x+y) = enc x + enc y := by
  unfold enc
  first | exact BitVec.ofNat_add | exact? | simp [BitVec.toNat_add, Nat.add_mod]
private theorem enc_mul (x y : ℕ) : enc (x*y) = enc x * enc y := by
  unfold enc
  first | exact BitVec.ofNat_mul | exact? | simp [BitVec.toNat_mul, Nat.mul_mod]
private theorem enc_min {x y : ℕ} (hx : x < 1024) (hy : y < 1024) :
    enc (min x y) = bmin (enc x) (enc y) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, bmin, if_pos ((enc_le hx hy).2 h)]
  · rw [min_eq_right (by omega), bmin, if_neg (fun h' => h ((enc_le hx hy).1 h'))]
private theorem enc_max {x y : ℕ} (hx : x < 1024) (hy : y < 1024) :
    enc (max x y) = bmax (enc x) (enc y) := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, bmax, if_pos ((enc_le hx hy).2 h)]
  · rw [max_eq_left (by omega), bmax, if_neg (fun h' => h ((enc_le hx hy).1 h'))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R3.H1 := by
  intro a t u ha ht hu
  have ab (i : Fin 5) : a i ≤ 23 := by
    have h : a i ≤ ∑ j : Fin 5, a j :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have tb (i : Fin 5) : t i ≤ 23 := (ht i).trans (ab i)
  have ub (i : Fin 5) : u i ≤ 23 := (hu i).trans (ab i)
  have hsum : a 0+a 1+a 2+a 3+a 4 = 23 := by
    simpa [Fin.sum_univ_succ, add_assoc] using ha
  have ea (i : Fin 5) : enc (a i) ≤ 23 :=
    (enc_le (by have := ab i; omega) (by decide : 23 < 1024)).2 (ab i)
  have et (i : Fin 5) : enc (t i) ≤ enc (a i) :=
    (enc_le (by have := tb i; omega) (by have := ab i; omega)).2 (ht i)
  have eu (i : Fin 5) : enc (u i) ≤ enc (a i) :=
    (enc_le (by have := ub i; omega) (by have := ab i; omega)).2 (hu i)
  have es : enc (a 0)+enc (a 1)+enc (a 2)+enc (a 3)+enc (a 4) = 23 := by
    simp only [← enc_add, hsum] <;> rfl
  have transfer (i : Fin 5)
      (h : enc (a i)*enc (a (i+1)) +
        bmin (enc (t i)+enc (t (i+1))+enc (t (i+3))) (enc (t (i+2))+enc (t (i+4))) +
        bmin (enc (u i)+enc (u (i+1))+enc (u (i+3))) (enc (u (i+2))+enc (u (i+4))) ≤
        25 + bmax (enc (t i)*enc (t (i+1))) (enc (u i)*enc (u (i+1)))) :
      a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) ≤
        25 + max (t i*t (i+1)) (u i*u (i+1)) := by
    have tleft : t i+t (i+1)+t (i+3) ≤ 69 := by
      have := tb i; have := tb (i+1); have := tb (i+3); omega
    have tright : t (i+2)+t (i+4) ≤ 46 := by
      have := tb (i+2); have := tb (i+4); omega
    have uleft : u i+u (i+1)+u (i+3) ≤ 69 := by
      have := ub i; have := ub (i+1); have := ub (i+3); omega
    have uright : u (i+2)+u (i+4) ≤ 46 := by
      have := ub (i+2); have := ub (i+4); omega
    have ap : a i*a (i+1) ≤ 529 := Nat.mul_le_mul (ab i) (ab (i+1))
    have tp : t i*t (i+1) ≤ 529 := Nat.mul_le_mul (tb i) (tb (i+1))
    have up : u i*u (i+1) ≤ 529 := Nat.mul_le_mul (ub i) (ub (i+1))
    have hl : a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) +
        min (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4)) < 1024 := by
      have h₁ := min_le_left (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4))
      have h₂ := min_le_left (u i+u (i+1)+u (i+3)) (u (i+2)+u (i+4))
      omega
    have hr : 25 + max (t i*t (i+1)) (u i*u (i+1)) < 1024 := by
      have hm : max (t i*t (i+1)) (u i*u (i+1)) ≤ 529 := max_le tp up
      omega
    apply (enc_le hl hr).1
    rw [enc_add, enc_add, enc_mul, enc_add, enc_max (by omega : t i*t (i+1) < 1024) (by omega : u i*u (i+1) < 1024)]
    rw [enc_min (by omega : t i+t (i+1)+t (i+3) < 1024) (by omega : t (i+2)+t (i+4) < 1024),
        enc_min (by omega : u i+u (i+1)+u (i+3) < 1024) (by omega : u (i+2)+u (i+4) < 1024)]
    simp only [enc_add, enc_mul]
    exact h
  have hc := core (enc (a 0)) (enc (a 1)) (enc (a 2)) (enc (a 3)) (enc (a 4)) (enc (t 0)) (enc (t 1)) (enc (t 2)) (enc (t 3)) (enc (t 4)) (enc (u 0)) (enc (u 1)) (enc (u 2)) (enc (u 3)) (enc (u 4))
    (ea 0) (ea 1) (ea 2) (ea 3) (ea 4) es
    (et 0) (et 1) (et 2) (et 3) (et 4)
    (eu 0) (eu 1) (eu 2) (eu 3) (eu 4)
  rcases hc with h | h | h | h | h
  · exact ⟨0, transfer 0 (by simpa using h)⟩
  · exact ⟨1, transfer 1 (by simpa using h)⟩
  · exact ⟨2, transfer 2 (by simpa using h)⟩
  · exact ⟨3, transfer 3 (by simpa using h)⟩
  · exact ⟨4, transfer 4 (by simpa using h)⟩
