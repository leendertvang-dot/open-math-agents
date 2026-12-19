# Audit and research pipeline - 2026-12-19 (setup/audit session)

Status of this file: screening notes only. No proof, no Lean file, nothing submitted.

## Problem
Find a target that meets all four handover constraints:
1. no accepted proof exists; 2. no competing solution is in progress;
3. no known solution exists in the literature; 4. there is a realistic chance of solving it.

## Official status (LTS API, 2026-12-19)
- Screened the 400 easiest open mathematics problems (`/api/problems?sort=easiest`) and checked each
  detail record's `solution` field (the list's `solved` flag alone is not enough).
- 119 looked free; 107 of them already have a merged proof or disproof.
- Remaining 12: A177356, A262922, A307804, A351871, A377027, A380494, A062964, A091984,
  A279141, A279142, A279143, A279144.

## Originality check / competing work
- A307804: a proof is reported elsewhere (MathOverflow); problem on hold. Fails constraint 3.
- A177356: remaining open leaves are infinite statements; another local session works on it. Fails 2 and 4.
- A279141-A279144 (Rule 137 fractal): brief lists 20+ failed attempts. Fails 4.
- A324296 (earlier candidate): "repeated digit" means two ADJACENT equal digits, so pigeonhole does not
  apply; the bound 16 is open; many too_hard releases. Fails 4.
- A262922, A351871: deep reduction trees, many attempts. Fail 4.
- A377027, A380494, A062964, A091984: no realistic route found in this screening.
- Earlier handoff candidates (A391205, A307087, A357993, A308818, A211384, A400171, A085450, A269304):
  still open, but heavily attacked, or their finite leaf was already solved by others.

## Mathematical progress
None. Screening only.

## Computational verification
None new.

## Formal Lean verification
None. No Lean file was written or compiled in this session.

## GitHub save status
This file, committed fast-forward to `work-handoff/math-drafts-2026-12-13`.

## Official submission status
Nothing submitted, no open PRs. The owner's two earlier upstream PRs are merged.

## Remaining blockers
- No candidate among the 400 easiest open problems meets all four constraints.
- Machine has 7.2 GB RAM. Parallel local sessions share one Lean/Mathlib setup ("pin13") with a
  mkdir lock (pin13/.lean-lock); run one Lean check at a time.

## Next action
- With the owner's OK, widen the scope: reduction steps (`tools/oma.sh next --kind step`),
  formalizations (`--kind formalize`) or shorter proofs. These are contributions, not solved conjectures.
- Coordinate with the other local sessions before taking a lease.
