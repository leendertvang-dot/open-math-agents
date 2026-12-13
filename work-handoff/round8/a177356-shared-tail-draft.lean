import OMAReductions.R_oeis_a177356_R1_H1_R1
import Mathlib

-- Credit: @leendertvang-dot
-- Round 8: uncompiled draft; shared short-path phases and one long tail.
open OMA.S_oeis_a177356

private theorem shift (b n z k t : ℕ) :
    rumorSeq b n z (k+t) = rumorSeq b (n+k) (rumorSeq b n z k) t := by
  induction t with
  | zero => simp [rumorSeq]
  | succ t ih =>
    simp only [Nat.add_succ, rumorSeq, ih]
    rw [show k+t+1+n = t+1+(n+k) by omega]

private theorem advance {n z t u v w : ℕ}
    (h : rumorSeq 2 n z t = u)
    (h' : rumorSeq 2 (n+t) u v = w) :
    rumorSeq 2 n z (t+v) = w := by
  rw [shift, h, h']

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem phase0 (z : ℕ) (hz : z ≤ 54) (h13 : z ≠ 13) (h27 : z ≠ 27) :
    rumorSeq 2 54 z 10 = 0 ∨ rumorSeq 2 54 z 10 = 2 ∨ rumorSeq 2 54 z 10 = 8 ∨ rumorSeq 2 54 z 10 = 10 ∨ rumorSeq 2 54 z 10 = 24 ∨ rumorSeq 2 54 z 10 = 32 ∨ rumorSeq 2 54 z 10 = 34 ∨ rumorSeq 2 54 z 10 = 56 ∨ rumorSeq 2 54 z 10 = 58 := by
  interval_cases z <;> first | contradiction | decide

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
  have h0 := phase0 z hz h13 h27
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
private theorem prefix13 : rumorSeq 2 54 13 338 = 2 := by
  have h0 : rumorSeq 2 54 13 256 = 274 := by decide
  have h1 : rumorSeq 2 54 13 338 = 2 := advance (t := 256) (v := 82) h0 (by decide : rumorSeq 2 310 274 82 = 2)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem prefix27 : rumorSeq 2 54 27 338 = 2 := by
  have h0 : rumorSeq 2 54 27 256 = 274 := by decide
  have h1 : rumorSeq 2 54 27 338 = 2 := advance (t := 256) (v := 82) h0 (by decide : rumorSeq 2 310 274 82 = 2)
  exact h1

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem sharedTail : rumorSeq 2 392 2 11838 = 0 := by
  have h0 : rumorSeq 2 392 2 256 = 56 := by decide
  have h1 : rumorSeq 2 392 2 512 = 522 := advance (t := 256) (v := 256) h0 (by decide : rumorSeq 2 648 56 256 = 522)
  have h2 : rumorSeq 2 392 2 768 = 362 := advance (t := 512) (v := 256) h1 (by decide : rumorSeq 2 904 522 256 = 362)
  have h3 : rumorSeq 2 392 2 1024 = 1248 := advance (t := 768) (v := 256) h2 (by decide : rumorSeq 2 1160 362 256 = 1248)
  have h4 : rumorSeq 2 392 2 1280 = 370 := advance (t := 1024) (v := 256) h3 (by decide : rumorSeq 2 1416 1248 256 = 370)
  have h5 : rumorSeq 2 392 2 1536 = 872 := advance (t := 1280) (v := 256) h4 (by decide : rumorSeq 2 1672 370 256 = 872)
  have h6 : rumorSeq 2 392 2 1792 = 1690 := advance (t := 1536) (v := 256) h5 (by decide : rumorSeq 2 1928 872 256 = 1690)
  have h7 : rumorSeq 2 392 2 2048 = 1386 := advance (t := 1792) (v := 256) h6 (by decide : rumorSeq 2 2184 1690 256 = 1386)
  have h8 : rumorSeq 2 392 2 2304 = 2384 := advance (t := 2048) (v := 256) h7 (by decide : rumorSeq 2 2440 1386 256 = 2384)
  have h9 : rumorSeq 2 392 2 2560 = 512 := advance (t := 2304) (v := 256) h8 (by decide : rumorSeq 2 2696 2384 256 = 512)
  have h10 : rumorSeq 2 392 2 2816 = 2642 := advance (t := 2560) (v := 256) h9 (by decide : rumorSeq 2 2952 512 256 = 2642)
  have h11 : rumorSeq 2 392 2 3072 = 3234 := advance (t := 2816) (v := 256) h10 (by decide : rumorSeq 2 3208 2642 256 = 3234)
  have h12 : rumorSeq 2 392 2 3328 = 1536 := advance (t := 3072) (v := 256) h11 (by decide : rumorSeq 2 3464 3234 256 = 1536)
  have h13 : rumorSeq 2 392 2 3584 = 106 := advance (t := 3328) (v := 256) h12 (by decide : rumorSeq 2 3720 1536 256 = 106)
  have h14 : rumorSeq 2 392 2 3840 = 1688 := advance (t := 3584) (v := 256) h13 (by decide : rumorSeq 2 3976 106 256 = 1688)
  have h15 : rumorSeq 2 392 2 4096 = 3306 := advance (t := 3840) (v := 256) h14 (by decide : rumorSeq 2 4232 1688 256 = 3306)
  have h16 : rumorSeq 2 392 2 4352 = 2656 := advance (t := 4096) (v := 256) h15 (by decide : rumorSeq 2 4488 3306 256 = 2656)
  have h17 : rumorSeq 2 392 2 4608 = 2922 := advance (t := 4352) (v := 256) h16 (by decide : rumorSeq 2 4744 2656 256 = 2922)
  have h18 : rumorSeq 2 392 2 4864 = 1112 := advance (t := 4608) (v := 256) h17 (by decide : rumorSeq 2 5000 2922 256 = 1112)
  have h19 : rumorSeq 2 392 2 5120 = 4266 := advance (t := 4864) (v := 256) h18 (by decide : rumorSeq 2 5256 1112 256 = 4266)
  have h20 : rumorSeq 2 392 2 5376 = 3562 := advance (t := 5120) (v := 256) h19 (by decide : rumorSeq 2 5512 4266 256 = 3562)
  have h21 : rumorSeq 2 392 2 5632 = 5792 := advance (t := 5376) (v := 256) h20 (by decide : rumorSeq 2 5768 3562 256 = 5792)
  have h22 : rumorSeq 2 392 2 5888 = 5906 := advance (t := 5632) (v := 256) h21 (by decide : rumorSeq 2 6024 5792 256 = 5906)
  have h23 : rumorSeq 2 392 2 6144 = 4090 := advance (t := 5888) (v := 256) h22 (by decide : rumorSeq 2 6280 5906 256 = 4090)
  have h24 : rumorSeq 2 392 2 6400 = 3608 := advance (t := 6144) (v := 256) h23 (by decide : rumorSeq 2 6536 4090 256 = 3608)
  have h25 : rumorSeq 2 392 2 6656 = 6000 := advance (t := 6400) (v := 256) h24 (by decide : rumorSeq 2 6792 3608 256 = 6000)
  have h26 : rumorSeq 2 392 2 6912 = 1656 := advance (t := 6656) (v := 256) h25 (by decide : rumorSeq 2 7048 6000 256 = 1656)
  have h27 : rumorSeq 2 392 2 7168 = 3122 := advance (t := 6912) (v := 256) h26 (by decide : rumorSeq 2 7304 1656 256 = 3122)
  have h28 : rumorSeq 2 392 2 7424 = 2898 := advance (t := 7168) (v := 256) h27 (by decide : rumorSeq 2 7560 3122 256 = 2898)
  have h29 : rumorSeq 2 392 2 7680 = 8032 := advance (t := 7424) (v := 256) h28 (by decide : rumorSeq 2 7816 2898 256 = 8032)
  have h30 : rumorSeq 2 392 2 7936 = 4210 := advance (t := 7680) (v := 256) h29 (by decide : rumorSeq 2 8072 8032 256 = 4210)
  have h31 : rumorSeq 2 392 2 8192 = 5312 := advance (t := 7936) (v := 256) h30 (by decide : rumorSeq 2 8328 4210 256 = 5312)
  have h32 : rumorSeq 2 392 2 8448 = 4192 := advance (t := 8192) (v := 256) h31 (by decide : rumorSeq 2 8584 5312 256 = 4192)
  have h33 : rumorSeq 2 392 2 8704 = 336 := advance (t := 8448) (v := 256) h32 (by decide : rumorSeq 2 8840 4192 256 = 336)
  have h34 : rumorSeq 2 392 2 8960 = 1552 := advance (t := 8704) (v := 256) h33 (by decide : rumorSeq 2 9096 336 256 = 1552)
  have h35 : rumorSeq 2 392 2 9216 = 4466 := advance (t := 8960) (v := 256) h34 (by decide : rumorSeq 2 9352 1552 256 = 4466)
  have h36 : rumorSeq 2 392 2 9472 = 8626 := advance (t := 9216) (v := 256) h35 (by decide : rumorSeq 2 9608 4466 256 = 8626)
  have h37 : rumorSeq 2 392 2 9728 = 408 := advance (t := 9472) (v := 256) h36 (by decide : rumorSeq 2 9864 8626 256 = 408)
  have h38 : rumorSeq 2 392 2 9984 = 7594 := advance (t := 9728) (v := 256) h37 (by decide : rumorSeq 2 10120 408 256 = 7594)
  have h39 : rumorSeq 2 392 2 10240 = 3058 := advance (t := 9984) (v := 256) h38 (by decide : rumorSeq 2 10376 7594 256 = 3058)
  have h40 : rumorSeq 2 392 2 10496 = 10528 := advance (t := 10240) (v := 256) h39 (by decide : rumorSeq 2 10632 3058 256 = 10528)
  have h41 : rumorSeq 2 392 2 10752 = 5152 := advance (t := 10496) (v := 256) h40 (by decide : rumorSeq 2 10888 10528 256 = 5152)
  have h42 : rumorSeq 2 392 2 11008 = 1176 := advance (t := 10752) (v := 256) h41 (by decide : rumorSeq 2 11144 5152 256 = 1176)
  have h43 : rumorSeq 2 392 2 11264 = 4032 := advance (t := 11008) (v := 256) h42 (by decide : rumorSeq 2 11400 1176 256 = 4032)
  have h44 : rumorSeq 2 392 2 11520 = 5738 := advance (t := 11264) (v := 256) h43 (by decide : rumorSeq 2 11656 4032 256 = 5738)
  have h45 : rumorSeq 2 392 2 11776 = 9802 := advance (t := 11520) (v := 256) h44 (by decide : rumorSeq 2 11912 5738 256 = 9802)
  have h46 : rumorSeq 2 392 2 11838 = 0 := advance (t := 11776) (v := 62) h45 (by decide : rumorSeq 2 12168 9802 62 = 0)
  exact h46

private theorem long54 (z : ℕ) (hz : z = 13 ∨ z = 27) :
    rumorSeq 2 54 z 12176 = 0 := by
  have h : rumorSeq 2 54 z 338 = 2 := by
    rcases hz with rfl | rfl
    · exact prefix13
    · exact prefix27
  exact advance (t := 338) (v := 11838) h sharedTail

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
