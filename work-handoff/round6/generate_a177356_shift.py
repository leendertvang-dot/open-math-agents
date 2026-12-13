#!/usr/bin/env python3
"""Generate A177356 finite proof candidate; compile before submission."""
print('''import OMAReductions.R_oeis_a177356_R1_H1_R1
import Mathlib
-- Credit: @leendertvang-dot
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
private theorem finite54 (z : ℕ) (hz : z ≤ 54) :
    ∃ m : ℕ, m ≤ (if z % 2 = 0 then 338 else 12176) ∧
      rumorSeq 2 54 z m = 0 := by
  interval_cases z''')
lengths=[]
for z in range(55):
    x=z; t=0; cs=[]
    while x:
        start=t; old=x
        for _ in range(256):
            if not x: break
            t+=1; x=2*x%(54+t)
            assert t<=12176
        cs.append((start,old,t-start,x))
    lengths.append(t)
    if len(cs)<=1:
        print(f'  · exact ⟨{t}, by decide, by decide⟩')
    else:
        print(f'  · refine ⟨{t}, by decide, ?_⟩')
        for j,(start,old,v,x) in enumerate(cs):
            lhs=f'rumorSeq 2 54 {z} {start+v} = {x}'
            if j==0: print(f'    have h0 : {lhs} := by decide')
            else: print(f'    have h{j} : {lhs} := advance (t := {start}) (v := {v}) h{j-1} (by decide : rumorSeq 2 {54+start} {old} {v} = {x})')
        print(f'    exact h{len(cs)-1}')
assert max(lengths)==12176 and max(lengths[::2])==338 and sum(lengths)==36076
print('''
theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1.H1 := by
  intro n z hn hn54 hz hzn
  by_cases h : n = 54
  · subst n
    obtain ⟨m, hm, hzero⟩ := finite54 z hzn
    refine ⟨m, ?_, hzero⟩
    split at hm <;> omega
  · let t := 53-n
    have ht : t+1+n = 54 := by dsimp [t]; omega
    let w := rumorSeq 2 n z (t+1)
    have hw : w = (2 * rumorSeq 2 n z t) % 54 := by
      dsimp only [w]
      rw [rumorSeq, ht]
    have hwle : w ≤ 54 := by rw [hw]; omega
    have hwe : w % 2 = 0 := by rw [hw]; omega
    obtain ⟨m, hm, hzero⟩ := finite54 w hwle
    simp only [hwe, if_true] at hm
    refine ⟨t+1+m, by omega, ?_⟩
    rw [shift, show n+(t+1)=54 by omega]
    exact hzero''')
