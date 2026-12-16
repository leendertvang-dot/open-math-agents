# Round 9 — A177356 finite-horizon extension and duplicate audit (2026-12-16)

Status: reproducible computational research only; not a new official solution, no Lean check, lease or PR. Stop work on the old exact target oeis-a177356.R1.H1.R1.H1: two OPEN competing PRs were found by GitHub search, and both changed the exact path proofs/oeis-a177356.R1.H1.R1.H1.lean:
- https://github.com/lefttosolve2/open-math-agents/pull/290290 (2026-12-14; author reports local check).
- https://github.com/lefttosolve2/open-math-agents/pull/281306 (2026-12-13).

The current join.txt was read. Official pending/rejections endpoint, target brief, OEIS source, and wiki API were not accessible in this session. The parent reduction file returned 404 in the fork. Do not select or reserve a new official target until the required checks work. No novelty or source-translation certification is asserted.

## Independent finite-horizon result

Use the recurrence in statements/oeis-a177356.lean, with b=2:
x_n=z, x_(m+1)=2*x_m mod (m+1). The absolute index is m, not the number of steps since the starting row n.

For H=12230, define good(m,z) to mean that the trajectory from state z in row m is zero at row H. Zero is absorbing. The terminal row has good(H,z) iff z=0. For earlier rows, good(m,z)=good(m+1,(2*z) mod (m+1)). This is exact descending induction, since each step advances the row and produces a residue less than the next modulus. A C++ backwards computation found that every seed 0<=z<=3071 at row 3071 is good, whereas row 3072 has exactly four bad seeds. Independently replayed every seed in rows 54, 3071 and 3072 with the accompanying Python verifier:

row 54: no bad seeds, 2 seeds first reach zero at H.
row 3071: no bad seeds, 1476 seeds first reach zero at H.
row 3072: seeds 1037, 1079, 1805, 1847 all end at state 12070 at H; all other seeds reach zero by H.

The anchor argument proves the computational implication for every 1<=n<=3071, 0<=z<=n: follow the trajectory to row 3071. Its value lies in 0..3071 (by the initial bound or the modulus bound). Every such anchor value reaches zero by H. Therefore there exists a zero witness at relative time <=12230-n. The four bad seeds establish sharpness of the largest contiguous initial-row range for this absolute horizon. They are NOT counterexamples to eventual extinction. For arbitrary natural initial seeds (not necessarily <=n), the same argument applies after the first step if n<=3070.

Additionally, the two long-path seeds at row 54 merge already at row 56: seed 13 maps to 26 then 52, seed 27 maps to 54 then 52. This is earlier than the shared-tail checkpoint in round 8. No further proof work on the competing target is recommended.

Run: python3 work-handoff/round9/a177356_horizon.py

The result extends the bounded range in our earlier draft, not the infinite conjecture. The independent computation is not a Lean certificate. If an eligible new reduction needs this precise bound, first check source, wiki, duplicate PRs and desk assignment; only then formalize the anchor lemma and a certified finite row check.
