# Round 6: A177356 compressed finite certificate
Target: oeis-a177356.R1.H1.R1.H1
Exact parent: reductions/oeis-a177356.R1.H1.R1.lean
Status: integer arithmetic verified, Lean draft NOT compiled; no lease, no PR.
Generate with: python3 work-handoff/round6/generate_a177356_shift.py > /tmp/rumor.lean
Use instead of the larger round5 drafts, not as another separate submission.

Let Z(b,n,z,t)=rumorSeq b n z t. Its shift identity is
Z(b,n,z,k+t)=Z(b,n+k,Z(b,n,z,k),t), by induction on t.
For n<54 let k=54-n. Then the final transition to absolute index 54 has modulus 54. Thus w=Z(2,n,z,k) is even and 0<=w<54. The 28 even seeds from 0 to 54 at n=54 all reach 0 within 338 steps. Hence k+338<=391 (indeed a direct run found the actual maximum for n<54 to be 382).
For n=54, all 55 seeds including zero reach zero within 12176 steps. The only two seeds attaining that maximum are 13 and 27. The explicit witness lengths for these 55 seeds sum to 36076. The generator produces 296 lines of Lean, with long computations split into blocks of at most 256 transitions, using kernel decide instead of native_decide.

Independent local check of the original 1485 positive-seed cases succeeded: global max 12176; max for n<54 was 382. All shifted states for n<54 were even and below 54.
Compiler risk: inspect simp/rw in shift, definitional equality of arithmetic expressions in advance, omega modulo parity, and interval_cases. The generator is a draft, not a proof accepted by Lean.
Before submission follow current join.txt: check rejected PRs, duplicates, literature/wiki, reserve exact target, compile and lint. No formal submission has been attempted. Round5 alternative upload failed, but this smaller generator supersedes it.
