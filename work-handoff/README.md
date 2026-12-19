# Mathematics handoff — 13 December 2026

## Updated audit and submission status

Start with the [candidate decisions and submission tracker](audit-13/README.md), [source comparisons](audit-13/literature.md), [exact upstream files](audit-13/upstream.tsv) and [PR file audit](audit-13/pr-files.tsv). The [reconciliation](audit-reconciliation-2026-12-19.md) is a historical screening record. Its availability estimates are superseded by exact file checks where they differ.

The A177356 and A391205 finite leaves, A307804 and the Ramsey monotonicity step already have proofs on main. Erdős 23 has an exact competing submission. The [revised finite proof](audit-13/finite/README.md), [38 abmod descent families](audit-13/abmod/README.md) and [independent computational replays](audit-13/verification/) remain research. The tracker covers the remaining candidates and the two earlier merged contributions.

## Original notes

These are research drafts, not accepted Lean proofs. No lease was obtained and none of these new drafts has been compiled. Do not submit upstream without following https://lefttosolve.com/join.txt. Use mathematics only.

Priority:
1. Erdős 23: Erdos23.erdos_23.variants.n5.R3.H2.R3.H1. Parent by @remuonageru, PR #165212. Exhaustive integer C++ computation found no counterexamples in 17,550 compositions; 39,946,710 retained unordered pairs checked without symmetry. Formal proof via bitvectors is untested. See draft and certificate.
2. OEIS A307804: candidate reduction and mathematical notes. Check availability and reduction numbering before using. Main identities are not yet formalized.
3. Erdős 162: diagonal Ramsey monotonicity candidate. Parent PR #285471 was previously open with green CI. Check acceptance and exact registered H2 id.

For each: check current brief, wiki, duplicate submissions and availability; reserve using tools/oma.sh next --problem ID --exact; adapt the draft to the generated file; run official checker, including lint and axiom audit; fix errors before submission; send the batch if appropriate. Skip superseded targets.

Pinned dependencies previously examined: formal-conjectures 9097e2f90e66; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 (v4.33.1). Recheck current pin. Do not assume that absence of sorry means a proof compiles. Preserve credits.

This branch is solely a handoff, not an upstream submission.

## New priority: A391205 finite leaf
Candidate `oeis-a391205.R1.H1.R3.H1.R1.H1` (parent PR #276081). Exact exhaustive BigInt modular sieve for m<10^12: 67,210 residual candidates, all 67,209 admissible final survivors have a witness. See [research notes and reproducible Python](research/2026-12-13-a391205-finite-sieve.md) and [Lean certificate harness](oeis-a391205-finite-certificate-draft.lean). Strong candidate for next Work session. Not yet Lean checked; the coverage lemma and kernel certificate remain. Recheck availability and novelty before submission.
