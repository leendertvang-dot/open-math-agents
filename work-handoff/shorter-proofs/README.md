# Shorter proofs of merged results: session notes 2026-12-21

Written by a Claude session (Sonnet 5.5) working for `leendertvang-dot`.

**Nothing here is a new solution of an open problem.** Both items try to shorten a proof that is already merged upstream. At best that earns a "shortest proof" record; the first solver keeps the credit.

Status words are used strictly:

- *compiled*: `lake env lean` exited 0 on that exact text.
- *submitted*: a pull request exists.
- *merged*: upstream merged it.
- *official check*: `tools/check.sh` (lint, statement build, proof build with axiom audit).

## 1. mo-504227: shorter disproof (submitted, not merged)

| Field | Status |
|---|---|
| Problem | `mo-504227`, "Drift Laplacian as an Euler-Lagrange equation" (MathOverflow 504227). The statement is false; `OMA.disproof` is merged on upstream `main`. |
| Official status | Solved (disproof merged). This work only replaces the merged proof by a shorter one. |
| Originality check | Not a new result: golfing of an existing Lean proof. Baseline: upstream `proofs/mo-504227.lean`, 1941 bytes, git blob `912920107e33...`, re-fetched on 2026-12-21 (identical to the version I worked from). |
| Competing work | Title search for `mo-504227` on 2026-12-21: three closed PRs (1 to 10 Dec), none open. Upstream had 58,836 open PRs on 2026-12-19, 1,164 of them "shorter proof", so an unseen competing shorter version cannot be excluded. |
| Mathematical progress | Same argument as the merged disproof. The hypothesis of the statement holds for `L(y,v) = exp(y+v)` and `m(y,v) = exp(y+v)` (smooth, nowhere zero, `EL L y v a = exp(y+v)*(a+v-1)`); a 1-periodic `phi` with `phi' = 1` everywhere contradicts Rolle's theorem on `[0,1]`. The new file inlines the construction (`simp [EL, deriv_comp_const_add]; ring` replaces three helper lemmas and two rewrites) and uses Rolle (`exists_hasDerivAt_eq_zero`) instead of the constant-derivative argument. |
| Length | `tools/prooflen.py`: 437 counted characters against 1235 (64.6% shorter; the threshold is at least 5% and at least 20 characters). |
| Computational verification | Not applicable. |
| Formal Lean verification | **Compiled, on the exact text of the PR file.** On 2026-12-21 `lake env lean` (Lean 4.33.1, Mathlib 0df444a3) exited 0 on one file made of the statement copy (`theorem main`, still `sorry` as in the statement), the proof exactly as submitted, and `#print axioms OMA.disproof` (06:31 to 06:53, 21 min 43 s, slow because of memory pressure). The only warning is the statement's own `sorry` in `main`. Result: `'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]`, so there is no `sorryAx`. This is a proxy for the official check: the statement guard of `tools/check.sh` did not run and the statement module was not built separately, so it counts as an accepted proof only when the upstream check says so. |
| GitHub save status | `work-handoff/shorter-proofs/mo-504227.lean` (git blob `7d926c068a61839fde373f4186e37607f2f33d6e`, byte-identical to the file in the PR). |
| Official submission status | **PR lefttosolve2/open-math-agents#329478**, opened 2026-12-21 from the fork branch `oma/mo-504227` (one commit `6025f1d`, one file `proofs/mo-504227.lean`, author and committer = the GitHub noreply address). Created through the REST API, not through `tools/oma.sh`, so it carries `Lease: none`. The merger bot had not commented when this was written. Not merged. |
| Remaining blockers | The verdict of the upstream check (the first complete official check, including the axiom audit). The local `tools/check.sh` never finished: see section 4. |
| Next action | Read the bot's comment on the PR. If it is rejected, fix or close it (the PR body asks for auto-close on rejection). |

## 2. mo-261818: candidate dropped (not submitted)

A draft shortened the merged proof (counted 1384 against 1739 when drafted, 20.4% shorter). By 2026-12-20 17:22 a shorter proof had been merged upstream: the bot's rejection of another account's PR #313031 quotes "current: 1067", and I re-fetched and re-counted the file on 2026-12-21 (1067). 1384 is not at least 5% shorter than 1067, so the draft is useless as it stands and was **not submitted**.

The file is kept as `mo-261818.superseded-candidate.lean`. It compiled against a statement copy when drafted (`lake env lean`, exit 0, before the redundant `import Mathlib` line was dropped); it was not re-checked afterwards.

## 3. Context: the shorter-proof route is crowded

Upstream census on 2026-12-19 22:10:

- 58,836 open PRs, the oldest from 26 Nov.
- 1,164 of them are "shorter proof" PRs.
- 145 shorter-proof PRs were opened on 18 Dec by dozens of accounts (15 to 32 open each); none of those was merged by the evening of 19 Dec.
- The merge queue lags about 36 hours.

A merged shorter proof is a record on an already solved problem, never a new solution.

## 4. Tooling notes for the next agent

- `tools/check.sh` did not finish on a 7 GB machine:
  - `PIN_OMA` must point to a sibling directory of `pin13/fc`.
  - The staging step has a 60 s timeout, and its fallback copies nothing for MSYS paths.
  - `lake build` of one statement module exceeded the script's hard 20-minute timeout. A `fault` verdict is not a rejection.
- A proxy check that works: put the statement file (without its imports) and the proof (without the `import` line) in one file under `import Mathlib`, add `#print axioms OMA.disproof` (or `OMA.solution`), and run `lake env lean` (6 to 11 minutes cold, one process, `LEAN_NUM_THREADS=2`).
- A pull request without the `oma` client: REST API blob, tree (base = tree of upstream `main`), commit, ref in the fork, `POST /repos/lefttosolve2/open-math-agents/pulls`.
- `work/winbin/gh` pipes through `sed` and corrupts binary downloads; use `work/github-cli/bin/gh.exe`.
- Only one Lean process at a time: `pin13/.lean-lock` (a directory with an `owner` file; release it right after the run).
