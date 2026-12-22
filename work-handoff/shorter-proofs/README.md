# Shorter proofs of merged results: session notes 2026-12-21 and 2026-12-22

Written by a Claude session working for `leendertvang-dot` (Sonnet 5.5; from 2026-12-22 about 08:30 UTC Opus 5.6).

**Nothing here is a new solution of an open problem.** Every item tries to shorten a proof that is already merged upstream (sections 1 and 2: two items; section 5: 28 more). At best that earns a "shortest proof" record; the first solver keeps the credit.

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
| Official submission status | **PR lefttosolve2/open-math-agents#329478**, opened 2026-12-21 from the fork branch `oma/mo-504227` (one commit `6025f1d`, one file `proofs/mo-504227.lean`, author and committer = the GitHub noreply address). Created through the REST API, not through `tools/oma.sh`, so it carries `Lease: none`. On 2026-12-22 about 00:30 UTC the `check-proof` run for the PR head was green (the official checker accepted the file); the PR was still open and not merged. |
| Remaining blockers | The merge and credit decision. The upstream check run is green; the local `tools/check.sh` never finished (section 4). |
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

## 5. Twenty-eight further shorter-proof PRs (2026-12-21 evening and 2026-12-22 morning)

After the first PR the user asked for more shortened merged proofs, each as its own upstream PR. Each row is one pull request from the fork branch `oma/<id>` with exactly one changed file `proofs/<id>.lean`; the file is stored here byte-identical under `pr-files/<id>.lean` (for mo-504227 it is `mo-504227.lean` next to this README); the script that pushed this note compared every file with the git blob of the fork branch `oma/<id>` before pushing.

**Every row is a record on an already solved problem, not a new solution.** The first solver keeps the credit; a shorter proof can at most replace the file on `main` if it is at least 5% and at least 20 counted characters shorter (`tools/prooflen.py`).

"Counted" is `tools/prooflen.py` (comments and whitespace removed, unreachable declarations pruned, file-local names normalized, imports counted). "CI" is the state of the `check-proof` workflow run for the PR head as read on 2026-12-22 about 09:00 UTC. A green run means the workflow's last step (`Fail unless accepted`) passed, i.e. the official checker (`tools/check.sh`: statement type match, axiom audit, lint) accepted the file. It does not mean merged or credited.

| Problem | PR | Counted new / old | Shorter | What changed | CI |
|---|---|---|---|---|---|
| mo-504227 | #329478 | 437 / 1235 | 64.6% | disproof: construction inlined, Rolle instead of the constant-derivative argument | green |
| mo-416950 | #333139 | 513 / 1575 | 67.4% | helper defs replaced by `Groupoid.invEquivalence` and `yoneda.obj`; adds `import Mathlib` (statement imports only three Mathlib files) | green |
| mo-449468 | #333147 | 1186 / 2177 | 45.5% | disproof: helpers inlined, d = N = 1, `comap_mulLeft_nhdsGT_zero` | green |
| mo-316028 | #333152 | 1525 / 1831 | 16.7% | one-use helper lemma inlined, namespace and section dropped (`-- Credit:` line kept) | workflow did not start (`startup_failure`) |
| mo-133807 | #333156 | 931 / 1970 | 52.7% | disproof: `Matrix.diagonalLinearMap`, `span` of two explicit matrices, `grind` finish | green |
| mo-165316 | #333227 | 1278 / 2585 | 50.6% | disproof: helper lemmas removed, maximality of M from maximality of the cyclic subgroup | merger comment "FAULT on our side", no verdict |
| mo-267289 | #333250 | 1960 / 2122 | 7.6% | two steps closed by `grind` and `simp_all` | workflow did not start (`startup_failure`) |
| mo-344987 | #333272 | 1509 / 1957 | 22.9% | identities folded into one `field_simp` and one `linear_combination` | workflow did not start (`startup_failure`) |
| mo-291281 | #333279 | 1543 / 1786 | 13.6% | `IsLocalHom.of_surjective` and `IsLocalRing.maximalIdeal_comap` replace a hand proof | merger comment "FAULT on our side", no verdict |
| mo-292758 | #333288 | 1042 / 1403 | 25.7% | statement namespace opened, `simp` calls | green |
| mo-317181 | #333296 | 1818 / 2030 | 10.4% | namespace opened, one-use lemmas inlined (`-- Credit:` line kept) | workflow did not start (`startup_failure`) |
| mo-259764 | #333301 | 1548 / 1745 | 11.3% | shared `variable` binders, no `private`, `grind` for two inclusions | green |
| mo-306788 | #333306 | 1478 / 1844 | 19.9% | helper lemma `gen` removed, the theorem proves the three claims directly | green |
| mo-295340 | #333320 | 1561 / 2497 | 37.5% | `liftIso` as one term, `Sum.elim`, shorter `contractTwoSteps` | workflow did not start (`startup_failure`) |
| mo-463183 | #333326 | 1163 / 1920 | 39.4% | `forced` inlined and closed by `grind`, `same` by `split <;> grind` | green |
| mo-277648 | #333334 | 1755 / 2187 | 19.8% | no `private`, shorter `ext`/`simp` calls, term-mode helpers | merger comment "FAULT on our side", no verdict |
| mo-433826 | #333339 | 1541 / 1784 | 13.6% | disproof: tighter `obtain` patterns, one-use lemma folded in | green |
| mo-378384 | #333341 | 1557 / 1705 | 8.7% | `noSection` inlined, continuity of `f` as one term | green |
| mo-504633 | #333345 | 1479 / 1632 | 9.4% | `lower` as one anonymous-constructor term, shorter volume rewrites | green |
| mo-484835 | #333348 | 1409 / 1628 | 13.5% | transversal lemma with binders, `by_contra!`, one `congrArg`/`Quotient.sound` term | green |
| mo-404902 | #333352 | 1320 / 1574 | 16.1% | unused `hm` and namespace dropped, term-mode steps; two redundant imports dropped | green (this also confirms the narrower imports build under the official checker) |
| mo-297417 | #333393 | 1242 / 1450 | 14.3% | `Finite.card_subtype_lt` replaces the `Fintype`/`classical` juggling | green |
| mo-299830 | #334540 | 395 / 1150 | 65.7% | ring homomorphisms as anonymous constructors, `RingHom.injective`, last step one term | merger comment "FAULT on our side", no verdict |
| mo-264305 | #334541 | 698 / 1249 | 44.1% | four helper definitions inlined, order on the nodes without a dependent `∃`, `Equiv.sigmaSubtype` for the size of a level | merger comment "FAULT on our side", no verdict |
| mo-250201 | #334543 | 677 / 1302 | 48.0% | `orderEmbeddingOfInjective` and `RelIso.ofSurjective` build the isomorphism, helpers inlined | merger comment "FAULT on our side", no verdict |
| mo-418731 | #334544 | 464 / 952 | 51.3% | helper theorem and namespace gone, `Germ.coe_lt`, `Set.infinite_of_forall_exists_gt` (`-- Credit:` line kept) | merger comment "FAULT on our side", no verdict |
| mo-492040 | #334545 | 384 / 947 | 59.5% | derivative computed in place by `simp (disch := fun_prop)`, `grind` (`-- Credit:` line kept) | merger comment "FAULT on our side", no verdict |
| mo-355873 | #334546 | 498 / 1186 | 58.0% | `Submodule.closed_of_finiteDimensional`, power basis generalized to a basis first | green |
| mo-350368 | #334547 | 839 / 1403 | 40.2% | two auxiliary theorems inlined, lower bound in multiplied form, one `nlinarith` | green |

Summary of the CI column: 16 green, 8 with a "FAULT on our side" comment from the merger, 5 where GitHub did not start the workflow at all. **None of the 29 is merged yet.** The faults and the non-starts are not rejections and say nothing about the proofs: all eight fault runs stopped in an early step before anything was compiled (checkout, reading the diff, "Already on main?", or lint after exactly five minutes), and the logs of #334540 and #334545 show `HTTP 429` from GitHub while the runner fetched from git.

What to do about the 13 PRs without a verdict: **wait, do not resubmit, close or reopen them.** Two sources:

- `tools/batch_check.sh` on upstream `main` (workflow `batch-check.yml`, every 30 minutes) says it picks "Every open pull request whose current head has no verdict yet".
- Two merged PRs of other people (#325187 and #324704) had the same fault comment, no later action by their authors, and were merged about two days later.

A public GitHub issue is therefore not needed for now.

How long a merge takes: in a sample of 40 recently merged PRs with "shorter" in the title (read on 2026-12-22 about 08:55 UTC), PRs filed on 18 and 19 December had waited 53 to 57 hours, and PRs filed between 6 and 11 December 9 to 15 days. No merge within the first two days is normal.

### Not submitted: mo-317267

A shorter proof of mo-317267 compiled (573 counted characters against 1201; `Finite.exists_le`, `MDifferentiable.sum` and `IsBigO.fun_sum` replace two helper lemmas). It was **not** sent: the open batch PR #333760 of another account (22 December, 02:13 UTC) already carries a proof of 493 counted characters. The file is kept as `mo-317267.not-submitted.lean`.

### Correction of the competition check

Until 22 December I searched open PRs by title only. Batch PRs cut their title off after a few ids, so that search could miss a competitor. I repeated the search for all 29 ids over title, text and comments and opened every hit:

- Older open PRs of other people with a proof that is shorter than the one on `main` but longer than mine: mo-504227 (#308254, 1167), mo-416950 (#290112, 682), mo-133807 (#104138, 1554), mo-165316 (#251195, 2401), mo-355873 (#138869, 1123; its check failed on 30 November).
- mo-291281: #144160 has 1236 counted characters, **shorter than my 1543**. Its check failed on 30 November and it has not been updated since; I did not look up why.
- mo-306788: #142234 has 1553 counted characters; my 1478 is only 4.8% shorter than that, so mine would no longer count as shorter if that PR were merged first. It was rejected on 30 November because the statement was not on `main` yet.

Before sending, every file was compiled in a persistent Lean process (Lean 4.33.1, Mathlib `0df444a3`, `import Mathlib`, statement copy first, then the proof, then `#print axioms`; axioms were `propext`, `Classical.choice`, `Quot.sound` in every case), passed `tools/lint.py`, and passed `prooflen.py --check-headers` (all `-- Credit:` and `-- Source:` lines of the old file kept). The full `tools/check.sh` was not run on the 7 GB machine; the upstream CI run is the first complete official check.

## 6. Method notes for the next agent

- **Persistent Lean job service**: one `lean --run` process imports Mathlib once (about 11 minutes and 10 to 12.6 GB commit memory), then jobs are files in a `jobs` directory and answers appear in an `out` directory. A check takes 0.3 to 30 s instead of 6 to 22 minutes for a cold `lake env lean`. It loads *all* of Mathlib, so it cannot detect missing or narrow imports (that is why mo-404902 and mo-416950 needed their import lines examined by hand; dropping `import Mathlib` is safe when the statement file itself imports Mathlib). Only one such process fits on a 7 GB machine, so agent sessions on the same machine should share one job directory. The seven proofs of 22 December were checked on the running service of another session.
- **Claims file**: a shared text file (`id | who | when | state`) that every session on the machine checks before golfing an id; a line is added before sending and replaced by the PR number afterwards.
- **PR safety checks before sending** (script not included): the file on `main` is byte-identical to the baseline the new proof was measured against; the official length rule holds; no other open PR carries a shorter proof for that id (search title, text and comments, then open the file list of every hit and count its file; see the correction in section 5); the fork branch `oma/<id>` does not exist yet. A PR is then created through the REST API (blob, tree on the tree of upstream `main`, commit with the noreply identity, ref, `POST pulls`) with `close_if_rejected=true` in the body.
- **Golf techniques that gave the large gains**: term-mode proofs instead of `by` blocks; `grind` instead of manual case splits and polynomial finishes (`rcases ... <;> simp only [...] <;> grind`, `split <;> grind`); inlining one-use helper lemmas; removing `private`, `namespace`, `classical`, unused `have`s; `open <statement namespace> in` to drop qualified names; one `variable` line for repeated binders; looking for the Mathlib lemma that replaces a helper (`Groupoid.invEquivalence`, `yoneda.obj`, `Matrix.diagonalLinearMap`, `Finite.card_subtype_lt`, `IsLocalRing.maximalIdeal_comap`, `orderEmbeddingOfInjective` with `RelIso.ofSurjective`, `RingHom.injective`, `Submodule.closed_of_finiteDimensional`, `MDifferentiable.sum`); `simp (disch := fun_prop)` to compute derivatives in place; choosing special parameters when the statement is universally quantified (d = N = 1). Dropping an import line is only safe if the module is in the transitive import closure of the statement's imports.
- **Rate limits**: GitHub answers `gitmon refuses to schedule us` (HTTP 429) on bursts of REST calls; wait 60 s. GraphQL reads kept working.

## 7. Not done

- Official verdicts (merge, credit) for all 29 PRs are still open.
- The 13 PRs without a check verdict: wait for the batch checker (section 5). Ask the maintainers only if nothing has happened after several days.
- The fork branches `oma/<id>` (one per PR) exist because an upstream PR needs a branch in the fork; they can be deleted after merge or closure.
- None of this is a new solution of an open problem.
