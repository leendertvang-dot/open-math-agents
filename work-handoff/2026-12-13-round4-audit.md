# Round 4 — 2026-12-13 — mathematics only
AI assistance: ChatGPT GPT-6.2. Drafts only, no local Lean verification or upstream submission. Follow https://lefttosolve.com/join.txt and tools/oma.sh next when network/toolchain available. GitHub directory listing initially returned HTTP 429; this round appends files only to work-handoff/math-drafts-2026-12-13, without changing main or deleting anything.

## A307087 — abmod diagonal descent
Upstream: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a307087.lean
step(a,b)=(b,ab mod (a+b+1)).
Symbolic search scanned modulus M=2..1200, residues r=0..M-1, up to 40 exact affine transitions in parameter t>=0 (stopping if the quotient cannot be expressed as an integer affine function). Four minimal found classes: 20t+12 -> 6t+4 at time 3; 156t+131 -> 14t+12 at time 5; 300t+202 -> 288t+196 at time 5; 550t+408 -> 360t+268 at time 4. The first two already appear in the retrieved patch of PR #219409, so do not claim credit for those. The last two were absent from that patch; novelty across other pending submissions is unconfirmed. See abmod-new-diagonal-returns.lean for exact quotient identities and strict remainder bounds. Both returns are to strictly smaller diagonals for every natural t, so strong induction can eliminate those two classes from the remaining conjecture. This does not settle the full conjecture or H1/H2.
Exact computation tested all diagonal seeds 0..100000. 2,232,903 distinct certified cycling states, maximum visited coordinate 27,758,980,252, largest number of new states in a single trajectory 388 at seed 69778, no unresolved seeds. Cache only states with a repeated state or known cycling state. Reproduce in Python (memory intensive):
```python
done=set()
mx=0
for n in range(100001):
    x=y=n
    seen=set()
    while (x,y) not in done and (x,y) not in seen:
        seen.add((x,y))
        mx=max(mx,x,y)
        x,y=y,x*y%(x+y+1)
    done.update(seen)
print(len(done),mx)
```
For symbolic search: represent pair as (At+B,Ct+D), E=A+C, G=B+D+1. If E>0, quotient candidate slope Q=AC/E must be a nonnegative integer. Test integer intercept H near floor((AD+BC-QG)/E). Remainder coefficients U=AD+BC-QG-HE, V=BD-HG. Check Q,H,U,V>=0, U<=E and V<G. These imply exact quotient/remainder for all t>=0. Repeat on (Ct+D,Ut+V). For E=0 use constant remainder. The original scan used H=floor(...), H-1, H+1. A strictly smaller diagonal is a valid induction descent. Check all candidates in Lean before use.

## A400171 — arithmetic derivative vs primorial logarithm
Upstream: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a400171.lean
D(k)=sum over p|k of v_p(k)*k/p, L(k)=sum v_p(k)*primorial(p-1). Conjecture under p^p not dividing k and L|D: D/L=1 iff k squarefree.
Paper proof of the prime-power case: k=p^e, 1<=e<p. Then D=e*p^(e-1), L=e*primorial(p-1). If L|D, cancel positive e. For odd p, 2 divides primorial(p-1) but not p^(e-1), contradiction. For p=2, e<2 implies e=1; D=L=1 and k squarefree. This proves the conjecture for all prime powers. Not Lean checked or checked for novelty.
Exact squarefree search: all possible squarefree k with largest prime p<=997 were either eliminated by D<L or evaluated using the following bound. Let K=primorial(p), P=K/p, D_K=D(K), L_K=L(K). Let m be the product of omitted primes below p. Then D(K/m)=(D_K-sum_{q|m}K/q)/m and L(K/m)=L_K-sum_{q|m}primorial(q-1)>=P. If m>D_K/P, then D(K/m)<P, and positive D cannot be divisible by L. Enumerate omitted prime products m<=floor(D_K/P). 84,958 such cases checked, no squarefree counterexample. Reproduce:
```python
from sympy import primerange
ps=list(primerange(2,1000)); P=1; L=0; D=0
weights=[]; count=0
for i,p in enumerate(ps):
    K=P*p; DK=D*p+P; LK=L+P
    bound=DK//P
    def walk(j,m,removed_d,removed_l):
        global count
        d=(DK-removed_d)//m; l=LK-removed_l
        count+=1
        assert not (d>=l and d%l==0 and d!=l), (p,m,K//m,d//l)
        for z in range(j,i):
            q=ps[z]
            if m*q>bound: break
            walk(z+1,m*q,removed_d+K//q,removed_l+weights[z])
    walk(0,1,0,0)
    weights.append(P); P=K; D=DK; L=LK
print(count)
```
Separate search of 93,494 non-squarefree exponent vectors for primes 2,3,5,7,11,13,17,19 with 0<=e<min(p,5), no D=L found. This is not a proof for non-squarefree composite k. Prioritize a reduction using prime-power case only if not duplicated and accepted by the project rules.

## A211384 — consecutive terms at composite indices
Upstream: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a211384.lean
Exact integer search n<=100000, composite hits precisely [10,25]; final a(100000) has 281 bits. No counterexample; not a proof of the tail. Efficient sieve of proper-divisor LCMs:
```python
import math
N=100000
l=[1]*(N+1); a=[0,1,3]+[0]*(N-2); hits=[]
for n in range(2,N+1):
    if n>2: a[n]=(a[n-1]//l[n]+1)*l[n]
    if l[n]>1 and a[n]==a[n-1]+1: hits.append(n)
    for j in range(2*n,N+1,n): l[j]=math.lcm(l[j],a[n])
print(hits,a[-1].bit_length())
```
All a(d)>1 for d>=2, so l[n]>1 iff n is composite. Existing reduction R1 has active research; check exact leaves before attempting a finite-range proof.

## Duplicate checks / decisions
A348058.R1.H2 merged 2026-12-06 (PR #212819): skip.
A376336: main also has a claimed/merged PR #53343 and active subproblem proofs (#218210), plus merged finite H1 #227860. Do not duplicate. Existence-only argument via Hecke recurrence modulo n does not prove the n^2 bound, and upstream defines tau using polynomial coefficients.
A307087 PR #219409 already proves the two initial diagonal families; our draft contains only two additional families.
No complete original conjecture solved in this round. Work agent should read the two newly added files, compare with current upstream, run the exact checker, and submit only valid, eligible contributions.
