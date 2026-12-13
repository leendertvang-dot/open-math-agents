# A085450: unbounded witness modulus (research note, 2026-12-13)
AI assistance: ChatGPT GPT-6.2. No lease, no Lean check, no upstream submission.
Source: https://oeis.org/A085450 ; https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a085450.lean
Parent reduction oeis-a085450.R1.H2 asks for every n>3 a modulus m>1 with m dividing the sum of nth powers of the first m primes. Search for that exact ID returned no PR, but this is not a complete duplicate or literature audit. The lemma below is an auxiliary result, NOT a proof of H2.

## Theorem
For each integer B>=2 there exist arbitrarily large positive n such that NO modulus m in [2,B] divides sum_{k=1}^m p_k^n, where p_k is the kth prime. Thus a fixed finite list of witness moduli cannot establish the conjecture. If A085450 is defined at every exponent, its values are unbounded.

## Proof
Put L=lcm(1,...,B) and choose any positive multiple n of L with n>=B. For each 2<=m<=B and prime-power factor q^a of m, phi(q^a)=q^(a-1)(q-1) divides L (because phi(q^a)<=m<=B). If p is prime and p != q, Euler's theorem gives p^n=1 mod q^a. If p=q, then n>=a and p^n=0 mod q^a.
The prime q appears exactly once among the first m primes: q<=m and its index is at most q<=m. Every other prime in that list is coprime to q^a. Consequently the sum is congruent to m-1 modulo q^a. By CRT it is congruent to m-1 modulo m, which is not zero since m>1. In fact the sum plus 1 is divisible by m simultaneously for every m in [2,B]. This works for arbitrarily large multiples n of L. QED.
Even simpler: for every m in [2,B], take any prime divisor q of m; Fermat's theorem alone modulo q gives sum = m-1 = -1 mod q, enough for nondivisibility. This avoids CRT and prime-power arguments when proving just the obstruction.

## Lean route
Use n=B! (or any positive multiple of B!); n>=B and every q-1 in [1,B] divides B!. For m<=B select a prime divisor q of m. In ZMod q show the sum equals -1: exactly one index k in Icc 1 m has pr k=q, every other term equals 1 by Fermat and q-1 dividing n. Need pinned Mathlib facts for Nat.nth Nat.Prime, injectivity, and the prime index bound (Nat.count Nat.Prime q < q). Then q divides m and cannot divide the sum. No need to compute enormous powers.

## Implication
Do not spend time trying to cover all exponents with finitely many moduli. Seek witnesses depending on n, or conditional results for genuine arithmetic families. The target H2 remains unresolved; novelty of this auxiliary lemma is unconfirmed.
