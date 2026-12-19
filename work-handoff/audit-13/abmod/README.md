# A307087 diagonal descent and finite orbit certificates

The [OEIS conjecture](https://oeis.org/A307087) asks whether every nonnegative diagonal seed eventually cycles. The [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/716c049c5c8338cd2515e4bb6f23a80ca7eccb97/statements/oeis-a307087.lean) asks for a positive period of the first coordinate from some index onward. Repetition of the pair implies this by deterministic iteration. Conversely, eventual periodicity gives repetition of both consecutive terms. Seed 0 is fixed and the orbit of 8 enters the repeating block 4,4,7 after 13 steps. Neither a finite prefix nor a list of descent classes covers every seed.

## Algebraic replay

Run `python -X utf8 verify.py` here with Python 3.10+ and assertions enabled. It parses the two original files as data and independently constructs affine candidates to depth 12 with moduli through 200,000. The earlier cases (6,3), (20,12), (156,131) are excluded. Compare [PR 219409](https://github.com/lefttosolve2/open-math-agents/pull/219409) before claiming anything about novelty.

For inputs At+B, Ct+D let E=A+C and G=B+D+1. The certificate checks the polynomial identity

    (At+B)(Ct+D) = (Et+G)(Qt+H) + Ut+V

coefficient by coefficient, with Q,H nonnegative, 0 ≤ U ≤ E and 0 ≤ V < G. Consequently the last summand is the remainder at every natural t. After k steps the diagonal Mt+r reaches ut+v where u ≤ M and v < r. Each line in [results.txt](results.txt) just after the two summary lines gives M, r, k, u, v for one additional progression. All 111 transitions for the original 19 progressions and 135 transitions for the additional 19 were checked. [generate.py](generate.py) emits [descents.lean](descents.lean), an unverified collection of helper lemmas. The work was reconstructed independently. The referenced ZIP was unavailable, so no equivalence with its contents is claimed.

## Uniform bound on the finite interval

Run `python -X utf8 verify.py --finite` for the classification or `python -X utf8 replay.py` to check the cycle lists and their basins by an independent traversal. The latter checks each directed edge and follows each unclassified orbit to a classified state. Distances are assigned in reverse. This is a finite integer computation.

For the 100,001 seeds from 0 through 100,000 there are 2,232,903 reached pairs on trajectories leading to 59 distinct directed cycles. The largest entrance time is 542, first attained by 66,796. The least common multiple of the cycle lengths is 5,148. Thus for those seeds the pair at step 542 agrees with the pair at step 5,690. This does not classify the cycles for arbitrary seeds. A proof for every unhandled seed or an independent global bound remains necessary.
