import OMAReductions.R_oeis_a177356_R1_H1_R1
import Mathlib

-- Credit: @leendertvang-dot
-- Group the short paths at their common checkpoints. Seeds 13 and 27
-- coalesce after just two steps. The remaining 12174 steps are shared.
open OMA.S_oeis_a177356
namespace Rumor54

private theorem shift (b n z k t : ℕ) :
    rumorSeq b n z (k+t) = rumorSeq b (n+k) (rumorSeq b n z k) t := by
  induction t with
  | zero => simp [rumorSeq]
  | succ t ih =>
    change (b * rumorSeq b n z (k+t)) % (k+t+1+n) =
      (b * rumorSeq b (n+k) (rumorSeq b n z k) t) % (t+1+(n+k))
    rw [ih, show k+t+1+n = t+1+(n+k) by omega]

private theorem advance {n z t u v w : ℕ}
    (h : rumorSeq 2 n z t = u)
    (h' : rumorSeq 2 (n+t) u v = w) :
    rumorSeq 2 n z (t+v) = w := by
  rw [shift, h, h']

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase0 :
    ∀ z : Fin 55, z.val ≠ 13 → z.val ≠ 27 →
      rumorSeq 2 54 z.val 10 = 0 ∨ rumorSeq 2 54 z.val 10 = 2 ∨ rumorSeq 2 54 z.val 10 = 8 ∨ rumorSeq 2 54 z.val 10 = 10 ∨ rumorSeq 2 54 z.val 10 = 24 ∨ rumorSeq 2 54 z.val 10 = 32 ∨ rumorSeq 2 54 z.val 10 = 34 ∨ rumorSeq 2 54 z.val 10 = 56 ∨ rumorSeq 2 54 z.val 10 = 58 := by
  decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase1 (z : ℕ) (hz : z = 0 ∨ z = 2 ∨ z = 8 ∨ z = 10 ∨ z = 24 ∨ z = 32 ∨ z = 34 ∨ z = 56 ∨ z = 58) :
    rumorSeq 2 64 z 32 = 0 ∨ rumorSeq 2 64 z 32 = 26 ∨ rumorSeq 2 64 z 32 = 40 ∨ rumorSeq 2 64 z 32 = 72 := by
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase2 (z : ℕ) (hz : z = 0 ∨ z = 26 ∨ z = 40 ∨ z = 72) :
    rumorSeq 2 96 z 46 = 0 ∨ rumorSeq 2 96 z 46 = 2 ∨ rumorSeq 2 96 z 46 = 136 := by
  rcases hz with rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase3 (z : ℕ) (hz : z = 0 ∨ z = 2 ∨ z = 136) :
    rumorSeq 2 142 z 92 = 0 ∨ rumorSeq 2 142 z 92 = 118 := by
  rcases hz with rfl | rfl | rfl <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase4 (z : ℕ) (hz : z = 0 ∨ z = 118) :
    rumorSeq 2 234 z 158 = 0 := by
  rcases hz with rfl | rfl <;> decide

private theorem short54 (z : ℕ) (hz : z ≤ 54) (h13 : z ≠ 13) (h27 : z ≠ 27) :
    rumorSeq 2 54 z 338 = 0 := by
  have h0 := phase0 ⟨z, by omega⟩ h13 h27
  have h1 := phase1 (rumorSeq 2 54 z 10) h0
  rw [← shift 2 54 z 10 32] at h1
  have h2 := phase2 (rumorSeq 2 54 z 42) h1
  rw [← shift 2 54 z 42 46] at h2
  have h3 := phase3 (rumorSeq 2 54 z 88) h2
  rw [← shift 2 54 z 88 92] at h3
  have h4 := phase4 (rumorSeq 2 54 z 180) h3
  rw [← shift 2 54 z 180 158] at h4
  exact h4

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sharedTail : rumorSeq 2 56 52 12174 = 0 := by
  have h0 : rumorSeq 2 56 52 256 = 162 := by decide
  have h1 : rumorSeq 2 56 52 512 = 226 := advance (t := 256) (v := 256) h0 (by decide : rumorSeq 2 312 162 256 = 226)
  have h2 : rumorSeq 2 56 52 768 = 362 := advance (t := 512) (v := 256) h1 (by decide : rumorSeq 2 568 226 256 = 362)
  have h3 : rumorSeq 2 56 52 1024 = 786 := advance (t := 768) (v := 256) h2 (by decide : rumorSeq 2 824 362 256 = 786)
  have h4 : rumorSeq 2 56 52 1280 = 984 := advance (t := 1024) (v := 256) h3 (by decide : rumorSeq 2 1080 786 256 = 984)
  have h5 : rumorSeq 2 56 52 1536 = 250 := advance (t := 1280) (v := 256) h4 (by decide : rumorSeq 2 1336 984 256 = 250)
  have h6 : rumorSeq 2 56 52 1792 = 1600 := advance (t := 1536) (v := 256) h5 (by decide : rumorSeq 2 1592 250 256 = 1600)
  have h7 : rumorSeq 2 56 52 2048 = 152 := advance (t := 1792) (v := 256) h6 (by decide : rumorSeq 2 1848 1600 256 = 152)
  have h8 : rumorSeq 2 56 52 2304 = 1786 := advance (t := 2048) (v := 256) h7 (by decide : rumorSeq 2 2104 152 256 = 1786)
  have h9 : rumorSeq 2 56 52 2560 = 842 := advance (t := 2304) (v := 256) h8 (by decide : rumorSeq 2 2360 1786 256 = 842)
  have h10 : rumorSeq 2 56 52 2816 = 784 := advance (t := 2560) (v := 256) h9 (by decide : rumorSeq 2 2616 842 256 = 784)
  have h11 : rumorSeq 2 56 52 3072 = 2472 := advance (t := 2816) (v := 256) h10 (by decide : rumorSeq 2 2872 784 256 = 2472)
  have h12 : rumorSeq 2 56 52 3328 = 1170 := advance (t := 3072) (v := 256) h11 (by decide : rumorSeq 2 3128 2472 256 = 1170)
  have h13 : rumorSeq 2 56 52 3584 = 2218 := advance (t := 3328) (v := 256) h12 (by decide : rumorSeq 2 3384 1170 256 = 2218)
  have h14 : rumorSeq 2 56 52 3840 = 3432 := advance (t := 3584) (v := 256) h13 (by decide : rumorSeq 2 3640 2218 256 = 3432)
  have h15 : rumorSeq 2 56 52 4096 = 3880 := advance (t := 3840) (v := 256) h14 (by decide : rumorSeq 2 3896 3432 256 = 3880)
  have h16 : rumorSeq 2 56 52 4352 = 2690 := advance (t := 4096) (v := 256) h15 (by decide : rumorSeq 2 4152 3880 256 = 2690)
  have h17 : rumorSeq 2 56 52 4608 = 3314 := advance (t := 4352) (v := 256) h16 (by decide : rumorSeq 2 4408 2690 256 = 3314)
  have h18 : rumorSeq 2 56 52 4864 = 2434 := advance (t := 4608) (v := 256) h17 (by decide : rumorSeq 2 4664 3314 256 = 2434)
  have h19 : rumorSeq 2 56 52 5120 = 4530 := advance (t := 4864) (v := 256) h18 (by decide : rumorSeq 2 4920 2434 256 = 4530)
  have h20 : rumorSeq 2 56 52 5376 = 336 := advance (t := 5120) (v := 256) h19 (by decide : rumorSeq 2 5176 4530 256 = 336)
  have h21 : rumorSeq 2 56 52 5632 = 1640 := advance (t := 5376) (v := 256) h20 (by decide : rumorSeq 2 5432 336 256 = 1640)
  have h22 : rumorSeq 2 56 52 5888 = 1560 := advance (t := 5632) (v := 256) h21 (by decide : rumorSeq 2 5688 1640 256 = 1560)
  have h23 : rumorSeq 2 56 52 6144 = 576 := advance (t := 5888) (v := 256) h22 (by decide : rumorSeq 2 5944 1560 256 = 576)
  have h24 : rumorSeq 2 56 52 6400 = 5378 := advance (t := 6144) (v := 256) h23 (by decide : rumorSeq 2 6200 576 256 = 5378)
  have h25 : rumorSeq 2 56 52 6656 = 200 := advance (t := 6400) (v := 256) h24 (by decide : rumorSeq 2 6456 5378 256 = 200)
  have h26 : rumorSeq 2 56 52 6912 = 4562 := advance (t := 6656) (v := 256) h25 (by decide : rumorSeq 2 6712 200 256 = 4562)
  have h27 : rumorSeq 2 56 52 7168 = 4392 := advance (t := 6912) (v := 256) h26 (by decide : rumorSeq 2 6968 4562 256 = 4392)
  have h28 : rumorSeq 2 56 52 7424 = 3570 := advance (t := 7168) (v := 256) h27 (by decide : rumorSeq 2 7224 4392 256 = 3570)
  have h29 : rumorSeq 2 56 52 7680 = 6458 := advance (t := 7424) (v := 256) h28 (by decide : rumorSeq 2 7480 3570 256 = 6458)
  have h30 : rumorSeq 2 56 52 7936 = 2906 := advance (t := 7680) (v := 256) h29 (by decide : rumorSeq 2 7736 6458 256 = 2906)
  have h31 : rumorSeq 2 56 52 8192 = 3298 := advance (t := 7936) (v := 256) h30 (by decide : rumorSeq 2 7992 2906 256 = 3298)
  have h32 : rumorSeq 2 56 52 8448 = 1466 := advance (t := 8192) (v := 256) h31 (by decide : rumorSeq 2 8248 3298 256 = 1466)
  have h33 : rumorSeq 2 56 52 8704 = 2024 := advance (t := 8448) (v := 256) h32 (by decide : rumorSeq 2 8504 1466 256 = 2024)
  have h34 : rumorSeq 2 56 52 8960 = 370 := advance (t := 8704) (v := 256) h33 (by decide : rumorSeq 2 8760 2024 256 = 370)
  have h35 : rumorSeq 2 56 52 9216 = 2984 := advance (t := 8960) (v := 256) h34 (by decide : rumorSeq 2 9016 370 256 = 2984)
  have h36 : rumorSeq 2 56 52 9472 = 4648 := advance (t := 9216) (v := 256) h35 (by decide : rumorSeq 2 9272 2984 256 = 4648)
  have h37 : rumorSeq 2 56 52 9728 = 6152 := advance (t := 9472) (v := 256) h36 (by decide : rumorSeq 2 9528 4648 256 = 6152)
  have h38 : rumorSeq 2 56 52 9984 = 6810 := advance (t := 9728) (v := 256) h37 (by decide : rumorSeq 2 9784 6152 256 = 6810)
  have h39 : rumorSeq 2 56 52 10240 = 6504 := advance (t := 9984) (v := 256) h38 (by decide : rumorSeq 2 10040 6810 256 = 6504)
  have h40 : rumorSeq 2 56 52 10496 = 6802 := advance (t := 10240) (v := 256) h39 (by decide : rumorSeq 2 10296 6504 256 = 6802)
  have h41 : rumorSeq 2 56 52 10752 = 786 := advance (t := 10496) (v := 256) h40 (by decide : rumorSeq 2 10552 6802 256 = 786)
  have h42 : rumorSeq 2 56 52 11008 = 4818 := advance (t := 10752) (v := 256) h41 (by decide : rumorSeq 2 10808 786 256 = 4818)
  have h43 : rumorSeq 2 56 52 11264 = 3834 := advance (t := 11008) (v := 256) h42 (by decide : rumorSeq 2 11064 4818 256 = 3834)
  have h44 : rumorSeq 2 56 52 11520 = 4968 := advance (t := 11264) (v := 256) h43 (by decide : rumorSeq 2 11320 3834 256 = 4968)
  have h45 : rumorSeq 2 56 52 11776 = 2088 := advance (t := 11520) (v := 256) h44 (by decide : rumorSeq 2 11576 4968 256 = 2088)
  have h46 : rumorSeq 2 56 52 12032 = 6944 := advance (t := 11776) (v := 256) h45 (by decide : rumorSeq 2 11832 2088 256 = 6944)
  have h47 : rumorSeq 2 56 52 12174 = 0 := advance (t := 12032) (v := 142) h46 (by decide : rumorSeq 2 12088 6944 142 = 0)
  exact h47


private theorem long54 (z : ℕ) (hz : z = 13 ∨ z = 27) :
    rumorSeq 2 54 z 12176 = 0 := by
  have h : rumorSeq 2 54 z 2 = 52 := by
    rcases hz with rfl | rfl <;> decide
  exact advance (t := 2) (v := 12174) h sharedTail

end Rumor54
open Rumor54

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z hn hn54 hz hzn
  by_cases h : n = 54
  · subst n
    by_cases hlong : z = 13 ∨ z = 27
    · exact ⟨12176, by decide, long54 z hlong⟩
    · exact ⟨338, by decide, short54 z hzn (fun e => hlong (Or.inl e)) (fun e => hlong (Or.inr e))⟩
  · let t := 53-n
    have ht : t+1+n = 54 := by dsimp [t]; omega
    let w := rumorSeq 2 n z (t+1)
    have hw : w = (2 * rumorSeq 2 n z t) % 54 := by
      dsimp only [w]
      rw [rumorSeq, ht]
    have hwle : w ≤ 54 := by rw [hw]; omega
    have hwe : w % 2 = 0 := by rw [hw]; omega
    have h13 : w ≠ 13 := by omega
    have h27 : w ≠ 27 := by omega
    have hzero := short54 w hwle h13 h27
    refine ⟨t+1+338, by omega, ?_⟩
    rw [shift, show n+(t+1)=54 by omega]
    exact hzero
