"""Independent finite replays, using only Python 3.10+ and integer arithmetic."""
from math import gcd, isqrt, lcm, prod
from itertools import product

ps = [n for n in range(2, 1000) if all(n % d for d in range(2, isqrt(n)+1))]
weights = {p: prod(ps[:i]) for i,p in enumerate(ps)}


def test_derivative():
    # For largest prime p and primorial K, a candidate k=K/m needs
    # D(K)/m >= D(k) >= L(k) >= K/p. Trial all integers in this range,
    # filtering by divisibility into K/p rather than a subset search.
    checked = 0
    for i,p in enumerate(ps):
        P = weights[p]
        K = p * P
        DK = sum(K // q for q in ps[:i+1])
        for m in range(1, DK // P + 1):
            if P % m:
                continue
            k = K // m
            primes = [q for q in ps[:i+1] if m % q]
            D = sum(k // q for q in primes)
            L = sum(weights[q] for q in primes)
            assert D % L or D == L, (k,D,L)
            checked += 1
    assert checked == 84958
    repeated = 0
    for es in product(*(range(min(p,5)) for p in ps[:8])):
        if max(es) < 2:
            continue
        k = prod(p**e for p,e in zip(ps,es))
        D = sum(e * (k // p) for p,e in zip(ps,es))
        L = sum(e * weights[p] for p,e in zip(ps,es))
        assert D != L, (k,D,L)
        repeated += 1
    assert repeated == 93494
    print("A400171 squarefree checked", checked, "non-squarefree checked", repeated)


def test_composites(N):
    factors = [[] for _ in range(N+1)]
    for p in range(2,N+1):
        if not factors[p]:
            for n in range(p,N+1,p):
                factors[n].append(p)
    # Every proper divisor divides some n/p. By induction the same
    # divisibilities hold among the terms, so these maximal divisors suffice.
    a = [0,1,3]
    hits = []
    for n in range(3,N+1):
        M = lcm(*(a[n//p] for p in factors[n]))
        if n <= 500:
            assert M == lcm(*(a[d] for d in range(1,n) if n%d == 0))
        a.append(a[-1] + M - a[-1] % M)
        if factors[n] != [n] and a[n] == a[n-1]+1:
            hits.append(n)
    assert hits == [10,25] and a[N].bit_length() == 281
    print("A211384 limit", N, "composite hits", hits, "final bits", a[N].bit_length())


def test_powers():
    L = 55440
    hit = bytearray(L)
    for m in range(2,101):
        phi = sum(gcd(k,m)==1 for k in range(m))
        if L % phi:
            continue
        vals = [p**7 % m for p in ps[:m]]
        initial = vals
        residues = []
        for n in range(7,7+phi):
            if sum(vals)%m == 0:
                residues.append(n%phi)
                for k in range(n%phi,L,phi):
                    hit[k] = 1
            vals = [(p*v)%m for p,v in zip(ps,vals)]
        assert vals == initial
        if residues:
            print(m,phi,sorted(residues))
    counts = sum(hit), sum(hit[1::2]), sum(hit[0::2])
    assert counts == (29636,19560,10076)
    print("A085450 total, odd, even in one period of length",L,counts)


if __name__ == "__main__":
    test_derivative()
    test_composites(100000)
    test_powers()
