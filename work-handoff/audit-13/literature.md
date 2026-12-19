# OEIS source comparisons for ten handoff targets

I checked the definitions and conjecture comments in the [OEIS data repository](https://github.com/oeis/oeisdata/tree/main/seq) and compared them with the [Lean statements at 5fecc7c](https://github.com/lefttosolve2/open-math-agents/tree/5fecc7c286ef260e0717edc650216d195be2e1da/statements). Each linked Lean target below is `OMA.S_oeis_aNNNNNN.main` for the six digits of its ID. Searches by sequence ID and subject did not establish a published solution to any of these ten **full** targets. That search does not certify novelty. Recheck the upstream revision, competing submissions, editorial flags and wiki before any proof attempt. The [recurrence outputs](verification/recurrences.txt) and [suffix counts](verification/suffix.txt) are finite tests.

## A324296 · decimal repetitions

[OEIS A324296, Comments](https://oeis.org/A324296) describes a finite list of at most 16 first-occurrence indices. [A217157, Wu's comment of February 2019](https://oeis.org/A217157) gives the precise upper bound used by [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a324296.lean). For each integer base ≥ 2 some positive exponent ≤ 16 must give two adjacent equal decimal digits. A witness bounds the least such exponent, and the least exponent is a witness. Reversing the digits preserves adjacency. The length check excludes leading padding. The first hit for 2 is 65536 at exponent 16, and 11 works at exponent 1.

A bound on the number of attained indices alone would allow gaps. Use the explicit A217157 conjecture as the source for this interpretation. Lean omits the additional strict inequality for bases above 2. Israel's [linked note](https://oeis.org/A217157/a217157.pdf) is described by OEIS as a boundedness proof. Its PDF was unavailable in this search. The suffix replay covers bases below 10¹¹. The unbounded tail remains.

## A357993 · positions of powers of two

[Scheuerle's displacement conjecture](https://oeis.org/A357993) concerns the position of 2ᵉ in [A357961](https://oeis.org/A357961). In [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a357993.lean), the next positive unused value has exactly the previous binary digit sum minus one unused positives below it. Each finite prefix excludes finitely many values, and the rank is positive. Thus the rule determines a unique sequence on positive indices. The existential sequence and position reproduce the source because unused values cannot repeat. A signed displacement less than 2e means precisely position < 2ᵉ + 2e, including negative displacement. The unused index zero is irrelevant. At e = 2 the position is 9, which fails the inequality and explains the strict cutoff. At e = 3 it is 8. OEIS already lists positions through e = 33. The replay through 24 gives no general bound.

## A357961 · finite cycles

[OEIS A357961, October 2022 conjecture](https://oeis.org/A357961) asks if every positive index belongs to a finite cycle. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a357961.lean) subtracts one from the positive Hamming weight for zero-based `Nat.nth`. The newest-first list therefore gives the same rule as above. Returning to the input after at least one iterate is equivalent to membership in a finite cycle. Index 1 is fixed. The orbit from 4 goes through 5, 6, 7 and 9 before returning. Bijectivity alone permits infinite cycles.

**Repair to the earlier permutation argument in the OEIS comments.** The displayed bound on Hamming weight by [floor log₂](https://oeis.org/A000523) fails at 3. For the induction put m = ⌊log₂ n⌋. From a(n) ≤ n + m ≤ 2n ≤ 2^(m+2) − 2, the binary expansion has at most m+1 set bits, since the all-ones value of length m+2 is excluded. Thus a(n+1) ≤ n + m + 1, which suffices. The base case is a(1) = 1.

If a least missing value persists, eventually it is the first unused positive. Any subsequent power of two would select it next. Hence a second missing value exists, and eventually both are the first two unused positives. All subsequent terms must have weight at least three. Choose k > 0 so earlier values are below 2ᵏ. In [2ᵏ, 2^(k+2)) the two leading-bit positions give (1+k) + (1+k+1) = 2k+3 permanently omitted values of weight one or two. The first 2^(k+2) distinct terms then need a maximum at least 2^(k+2) + 2k + 3, contradicting the induction bound 2^(k+2) + k + 2. This repairs a known auxiliary result. The finite-cycle and displacement claims both need more.

## A308818 · missing value

[OEIS A308818, conjecture (ii)](https://oeis.org/A308818) asks for one integer > 1 absent at every index. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a308818.lean) quantifies over all natural sequences with the specified initial values and recurrence. Both remainder indices are strictly below n for n ≥ 2, so the recursively constructed sequence exists and is unique. This recovers the source in either direction. Starting at 2 and 3 gives 5 at index 2. The noncycling question is separate.

By induction every term is ≥ 2 and only index zero gives 2. Thus for n ≥ 2 the value 4 occurs exactly when n divides both preceding values. At n = 2 only the earlier of the two is divisible. The scan through index 99,999,999 leaves the simultaneous condition unresolved for larger n. OEIS already mentions a prefix of this size in connection with cycling.

## A400171 · arithmetic derivative

[OEIS A400171, Comments](https://oeis.org/A400171) restricts to k > 1, each prime exponent below its prime, and the divisibility condition. The product rule for [A003415](https://oeis.org/A003415) expands to D = Σ vₚ(k) k/p. Complete additivity in [A276085](https://oeis.org/A276085) gives L = Σ vₚ(k) times the product of primes below p. Thus [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a400171.lean) tests exactly D = L iff k is squarefree on this domain. L is positive and L divides D, so the quotient is exact. The exclusion of 1 avoids 0/0. For 2 both functions equal 1. For 225 the values are 240 and 16 and the quotient is 15. The [A400168 result](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a400168-primorial-gap.html) uses a different logarithm. Prime powers and bounded factor searches leave both general directions to justify.

## A211384 · unit increments

[Lowell's 2020 conjecture](https://oeis.org/A211384) singles out composite indices 10 and 25. For the sequence starting at 1 and 3, the self-divisor contributes no constraint. Divisibility by all earlier divisor terms is equivalent to divisibility by their positive LCM. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a211384.lean) chooses the strictly next multiple by floor division and adding one to the quotient. Array index zero is a dummy, and 1 is excluded by the domain. The first composite index 4 gives a jump from 4 to 6. The two claimed hits are 20 to 21 and 216 to 217. The finite scan leaves the exclusion of further composite hits open.

## A307818 · restricted prime sums

[A307818, Comments](https://oeis.org/A307818) names 31637 as the proposed last zero of [A240718](https://oeis.org/A240718). [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a307818.lean) states the tail only. For k > 31637, orient an unordered representation with a smaller qualifying summand first. Its strict square bound is equivalent to the strict square-root condition because the radicand is positive. Conversely any such ordered pair counts. Direct trial division found no qualifying pair at 31637. At 31638 one pair is 29 and 63247. OEIS already reports the search below 10⁷, beyond the handoff's 10⁶. The infinite tail needs a proof.

## A380494 · prime order

[A380494, definition and Comments](https://oeis.org/A380494) asks for a permutation of positive integers with increasing primes. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a380494.lean) uses the least unused positive multiple of one plus the [decimal digit sum](https://oeis.org/A007953). There are always candidates because the divisor is positive and the excluded list finite. Reversing the list and taking zero-based position n−1 returns term n. Bijectivity on positive indices together with the pairwise comparison of primes gives both directions of the stated property.

The first term is 1 and the eleventh is 12. The last OEIS worked example shifts two indices by one. The recurrence and published data give a(19) = 28, a(20) = 11 and a(21) = 27. The Lean definition agrees with the recurrence. The finite replay does not settle prime ordering.

## A262922 · eventual affine behavior

[OEIS A262922, last conjecture in Comments](https://oeis.org/A262922) generalizes the displayed R = 2 sequence to R ≥ 4. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a262922.lean) starts a positive seed at zero, corresponding to source index one. It adds n+2+R if the previous value is coprime to n+2 and divides exactly by the gcd otherwise. With R = 4, seed 1 gives 1, 7, 14, 7. The published R = 2 sequence falls outside the target.

The source illustrates quasi-periodicity by loops without a formal definition. Lean chooses eventual affine behavior on each residue class for a common positive period. Vanishing second differences are equivalent to constant first differences along each class, and conversely. This interpretation and the choice of all positive initial values should be confirmed before a novelty claim. Unboundedness alone allows positive slopes. [Rowland's linked recurrence](https://arxiv.org/abs/0710.3217) adds a gcd and addresses a different question.

## A269304 · common orbit tails

[Haderlie's conjecture in A269304](https://oeis.org/A269304) asks whether all positive seed pairs eventually meet. [Lean](https://github.com/lefttosolve2/open-math-agents/blob/5fecc7c286ef260e0717edc650216d195be2e1da/statements/oeis-a269304.lean) uses the greatest prime factor, taking 1 for the empty factor set at input 1. The map is deterministic and strictly increasing, so one meeting implies an infinite common tail. Conversely, setting the common tail parameter to zero yields a meeting. The two offsets can differ. The [orbit from 1](https://oeis.org/A270807) reaches 3 after one step, while seed 3 starts there. At input 196 the next value is 225. The prime-input formula is already in OEIS. Finite escape tests and a bound on constant-prime runs leave changes of greatest prime factor uncontrolled.
