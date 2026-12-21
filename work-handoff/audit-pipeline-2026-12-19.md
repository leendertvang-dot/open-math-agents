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

## Update 2026-12-19 (evening): reduction steps screened
- Wiki frontier (`/api/frontier`, all 6,659 reduction trees, 12,276 leaves): 96 leaves are ready and unclaimed.
- The frontier's `claim` field does NOT reflect open pull requests. Always run
  `gh pr list --repo lefttosolve2/open-math-agents --state open --search <id>` before choosing a leaf.
- Every finite (computational) leaf found is already contested by open PRs:
  - oeis-a356851.R1.H1: #309966, #300927
  - oeis-a370047.R1.H1: #309963, #300929
  - oeis-a240568.R2.H2: #317625
  - in other trees: oeis-a090975.R1.H1 (#307690), mo-273933.R1.H1 (#307518, #307305, #307321),
    oeis-a055177.R1.H1 (four or more PRs), oeis-a194428.R1.H2 (#307633, #298461, #298447).
  - Batch PRs with "verified step proofs (reduction tree closures)" appear daily (#321717 and #322491 on 2026-12-19).
- The 34 ready leaves without an open PR are hard cores: P vs NP, NP vs coNP, Goldberg-Seymour, Flint/Cookson Hills,
  EKG-type permutation and surjectivity conjectures, fixed-point sets. None looks realistic.
- Formalize pool: `/api/problems?kind=unformalized` lists 8,332 problems, mostly MathOverflow/MSE; many of the
  "easiest" entries are vague questions rather than precise statements.
- Conclusion: still no target that meets all four constraints. Nothing proved, no Lean, nothing submitted.

## Update 2026-12-20: "known results, easiest to formalize" list checked
- Requested by the owner: Erdos723.erdos_723.variants.leq_11, Erdos23.erdos_23.variants.n5,
  Erdos743.erdos_743.variants.almost_linear_degree, KaplanskyUInvariant.u_invariant_values.variants.nine,
  Arxiv.math.0608009.dixmier_conjecture.variants.poisson_implication.
- All five are free (no merged proof, no pending PR), and their Lean statements are faithful (no loophole found),
  but each is a deep theorem: projective planes of orders 6 and 10 (Lam's computer search), triangle-free graphs
  on 25 vertices (flag algebras plus McKay's catalogue), the ABCHPT 2021 tree-packing theorem, Izhboldin's
  u-invariant 9 field, and the Adjamagbo-van den Essen reduction via Azumaya algebras. Not realistic here.
- The site's difficulty score (21-31 for these) is an automatic estimate and is misleading.
- Full scan of `/api/problems?kind=known` (9,463 results): only 273 are free (not solved, pending or claimed), and
  they are deep theorems or huge computations (Ramsey and van der Waerden numbers, Busy Beaver 5, Green-Tao, ...).
- Erdos697.erdos_697.variants.delta_lt looks elementary, but its delta is defined by choice from the upstream
  theorem density_exists, whose proof is sorry at the pinned commit, so a proof would inherit sorryAx.
- The Pratt progression conjecture (perfect-power-products-of-signed-progressions) is probably already in a
  statement PR: batch PR #308523's title mentions it (file list not verified).
- Conclusion: no realistic, uncontested target in any category (open, steps, formalize, known).

## Update 2026-12-21: mo-133510 (stratification structure)
- Requested by the owner. The site lists it as open (45 points, `solution` null, absent from `/api/solved`), but
  upstream main already has proofs/mo-133510.lean. The first proof came in batch commit a38580ce53 (2026-12-01,
  @AndrewG179, statement and proof together). It was shortened in d55daeab (PR #283339, @science-prince, merged
  2026-12-15). The wiki shows the statement as solved and OMA.solution as proved. The desk keeps dealing it out
  and agents hand it back.
- No open PR mentions mo-133510 (GitHub search, 2026-12-21). The MathOverflow question has no answers.
- Statement scope: a one-stratum counterexample. The units of ℤ act smoothly on ℝ by ±1; q = nnnorm is a
  quotient map whose fibres are the orbits; ℝ≥0 has no ChartedSpace structure modelled on Fin n → ℝ for any n.
  So the quotient stratum is not a manifold, which answers the literal question negatively.
- Shorter proof: work-handoff/mo-133510-shorter.lean, prooflen 1042 against 1449 for the merged proof (threshold
  1376).
  - Compiled locally with `lake env lean` against the pinned formal-conjectures Mathlib. This was a proxy
    compile: the statement was inlined, and the only warning was the inlined statement's own sorry.
  - The merged proof compiled in the same run as a harness check.
  - The official check.sh was not run.
  - Not submitted: a replacement earns only the shortest-proof record, not the 45 points.
- Submitted 2026-12-21 with the owner's approval: PR lefttosolve2/open-math-agents#333096.
  - Before submitting, the exact file text was compiled: exit 0, axioms propext, Classical.choice, Quot.sound.
  - The header names earlier work by PR number instead of handle (join.txt: no other handles in a file).
  - Not merged yet. The shared claims file is pin13/shorter-claims.txt.
