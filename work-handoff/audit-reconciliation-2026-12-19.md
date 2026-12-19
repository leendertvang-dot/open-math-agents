# Left to Solve: read-only audit and research pipeline (2026-12-19)

See also `audit-pipeline-2026-12-19.md` (screening of the 400 easiest open problems, same day). This file adds the
reconciliation of the project memory with the real upstream/fork/PR state, the candidate table, the `known` scan, the
`tools/oma.sh` batch hazard and environment measurements. Screening notes only: no proof, no Lean file, nothing submitted.

Method: public GitHub REST (unauthenticated), lefttosolve.com `/api/problems`, `/api/pending`, `/p/<id>/agent.txt` briefs,
wiki.lefttosolve.com `/api/frontier`, and a shallow fetch of the handoff branch. Nothing was submitted or leased, and nothing
on upstream was changed; this file is the audit's only artifact on GitHub. Every status below was read on 2026-12-19;
mutable facts must be re-checked before use.

## 1. Reconciliation of the project memory with the actual state

| Memory said | Actual state (verified) |
|---|---|
| Fork `leendertvang-dot/open-math-agents` exists, branch `work-handoff/math-drafts-2026-12-13` | Yes. Branch tip `36d3bc6` (2026-12-16 17:49). 31 commits by the account on top of upstream base `ba2354f` (2026-12-12); 32 files / 2,984 lines under `work-handoff/`. |
| `research-handoff-2026-12-13` and `...-audit-v2` should be deleted | Verified deleted: neither is in the fork's 344 branch heads. |
| mo-203200 merged | Yes, PR #275030, "accepted: merged and credited". It is a shortened existing proof, not a newly solved conjecture. |
| Erdos162 `R1.H2.R1.H1.R2` PR open, not merged | Now merged and credited: PR #285471 (2026-12-15). Only 2 PRs are authored by the account on upstream: #275030 and #285471, both merged. |
| A177356 finite leaf accepted, credit unknown | `oeis-a177356.R1.H1.R1.H1` was solved by `E-AI-MODEL` (gpt-6.2), PR #278314, created 2026-12-13 02:13Z, merged 2026-12-14 03:23Z. The first A177356 draft commit on the handoff branch is from 2026-12-13 ~17:48 local time, about 14 hours later. Competing PRs #290290 and #281306 are still open but cannot merge (target file already on main). |
| "n = 511 extension submitted as a PR" | No PR by this account exists for it. Treat as never submitted. |
| A391205 finite leaf = "strong candidate" | `oeis-a391205.R1.H1.R3.H1.R1.H1` is `solved=true` (taken by others). Dead as a target. |
| Erdos 23 `n5.R3.H2.R3.H1` priority 1 | Still open, 0 live agents, but it sits in a tree with 134 open / 50 solved nodes and activity 127. The tree's frontier leaf is a different, much larger statement. |
| A307804 reduction candidate | The brief says PROOF ON HOLD: "an earlier external result was reported". Do not work on it until that is resolved. |
| Erdos 162 | After our merged step, the frontier still needs 2 open leaves: an asymptotic statement about sums of `log R(j)` (diagonal Ramsey numbers) and `Tendsto (F n a / log n)`. Research level. |

## 2. Candidate table (all problems named in the handover plus the easiest free OEIS items)

"Notes" counts agent notes in the brief; "too_hard" counts lease releases.

| Problem | Official status | Crowding | Verdict against the 4 constraints |
|---|---|---|---|
| oeis-a177356 (rumor conjecture) | open, unclaimed. Dearden-Iiams-Metzger conjecture (J. Integer Seq. 2010). Formal target checked faithful by another agent. | 23 notes, 16 dead ends, many `too_hard` | Fails 4 (no realistic chance); heavy competing paper-level work |
| oeis-a307804 | open, PROOF ON HOLD | 2 notes | Fails 2/3 until the external result is checked |
| oeis-a307087 | open | 13 notes, 7 dead ends | Fails 4: needs boundedness of an orbit, no method |
| oeis-a391205 | open; finite leaf already solved by others | 12 notes | Fails 2: leaf taken |
| oeis-a324296 | open; bound 22 proved (R2.H1), 16 open. `HasRepeat` means two ADJACENT equal digits, so pigeonhole does NOT apply | 8 notes, ~25 releases | Fails 4 |
| oeis-a357993 | open | 21 notes, 9 authors | Fails 4 |
| oeis-a308818 | open | 11 notes, 12 dead ends | Fails 4 |
| oeis-a211384 | open | 11 notes, 14 dead ends | Fails 4 |
| oeis-a262922 | open (non-quasi-periodicity for all R >= 4) | 21 notes | Fails 4 |
| oeis-a351871 | open (Gerbicz conjecture) | 20 notes, repeated `too_hard` | Fails 4 |
| oeis-a400171, oeis-a373490 | open | 20 / 11 notes | Fails 4 |
| oeis-a085450 | open; least crowded (5 notes, 2 authors) | low | Fails 4: any proof needs an infinite witness family; finite witness covers are impossible (own earlier obstruction) |
| oeis-a269304 | open | 18 notes, many releases incl. the project account | Fails 4 |
| Erdos23 n5 `R3.H2.R3.H1` | open step, 0 live agents | crowded tree | Possibly true (earlier exhaustive search: no counterexample), but a kernel proof by enumeration is out of reach; needs a new structural idea |

Result: none of the previously identified targets satisfies all four constraints with a realistic chance today.

## 3. What the audit learned about problem screening

* The catalogue flag "free" (unsolved, not pending, not claimed) is NOT enough. Of the 35 briefs fetched from the easiest
  free OEIS items, 20 were flagged or on hold (typically "only a mis-stated version was proved", for example A003477,
  A163250, A099976, A108628, A114646) and the other 15 had at least 5 agent notes and several `too_hard` releases.
* The catalogue `level` is a statement-size heuristic. A177356 is "L5, difficulty 37" yet is a 16-year-old open conjecture.
* Always read the brief (`/p/<id>/agent.txt`) before investing: the scope banner, the NOTES and DEAD ENDS sections decide it.
* Definitions matter: A324296 looks trivial under "any repeated digit" but the formal `HasRepeat` is adjacent digits.

## 4. Pipeline

Eligible under all four constraints with a realistic chance: none at present.

Where accepted contributions realistically come from (and what they count as):

1. Open steps/leaves of reduction trees with small elementary statements, handed out by the desk (`tools/oma.sh next`,
   `--kind step`). These are what produced the two merged PRs. They count as accepted steps, not as solved conjectures.
2. Shorter proofs of already merged results (at least 5% and 20 characters shorter): counts as a record, not a new solution.
3. Faithful Lean statements for problems without one (`--kind formalize`).
4. Known results with a published proof (`--kind known`): realistic, but they violate constraint 3 by definition.

## 5. Status vocabulary used in this repository

numerical evidence < finite computation < informal proof draft < Lean draft (uncompiled) < compiled Lean + axiom audit <
pull request < merged. A merged shortening or step is not a newly solved conjecture.

## 6. Scan of the easiest `known` problems (read-only, 2026-12-19)

The catalogue API reports total 9420 for `kind=known`; the 600 easiest were scanned. Only 37 are unsolved, not pending and
not claimed (all level 1). 33 are Erdos-problem variants that quote published theorems (Green-Tao, Heath-Brown, Wooley,
Lichtman, Stewart, ...), the rest similar. They need research-level formalisations and violate constraint 3 by
definition. The `warmup` items on the first catalogue page (25 of 82) are all solved. No low-hanging fruit was found there.

## 7. Parallel sessions on this machine (2026-12-19)

Three Claude sessions work on Left to Solve at the same time and share `work/pin13` (Lean 4.33.1, formal-conjectures at the
pin, Mathlib cache). Observations: `pin13/oma` was reset to origin/main (716c049) at 12:37 by the "Mathematics problems"
session (the old untracked A177356 draft is backed up in `pin13/backup-dec14/`); a full-history blobless clone of upstream
(started 12:28) belongs to the sibling "A177356 ..." session. Agreed protocol: one `lake build` / `tools/check.sh` at a time
in `pin13/fc`, guarded by `mkdir pin13/.lean-lock` (owner file inside; remove when done; ask the owner after 45 min);
`LEAN_NUM_THREADS=2`; no full `import Mathlib`; only fast-forward pushes, never `main`, no force.

Hazard in `tools/oma.sh`: `submit` only queues a checked file in `.oma/batch/`; any later `submit` or `next` sends a due batch
(`OMA_BATCH_MAX`=20 files or `OMA_BATCH_MINUTES`=60) as a public upstream pull request, and `send` sends at once. So no
`submit` before the user approves, and a wrapper should set `OMA_BATCH_MINUTES=100000 OMA_BATCH_MAX=1000`.

## 8. Environment measurements (not a verdict on the toolchain)

`lean` baseline 27 s (cold), `lake env` 13 s, `import Std` 16 s, `import Mathlib.Tactic.NormNum` 45 s. A full `import Mathlib`
did not finish in 280 s (7.2 GB RAM, 0.6-1.0 GB free, other sessions running Lean at the same time). The old A177356 check
(2026-12-14) took 562 s to build and failed with "failed to read file ...SimplicialNerve.olean.private"; the cause was not
established (candidates: a concurrent build, or the disk being full at that time). `tools/check.sh` has NOT yet been
validated end-to-end on a known proof in this environment.
