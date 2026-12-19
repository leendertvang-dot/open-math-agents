"""Replay the numerical parts of A177356 and A391205. Use Python 3.10+ without -O."""
from collections import Counter
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Assertions are required")
ROOT = Path(__file__).resolve().parents[2]


def walk(n, x, limit, stop=False):
    """Only one subtraction can be needed, since x <= n at each update."""
    for k in range(1, limit + 1):
        x += x
        if x >= n + k:
            x -= n + k
        assert 0 <= x < n + k
        if stop and not x:
            return k
    if stop:
        raise ValueError((n, x, limit))
    return x


def rumor():
    cases = {(n, z): walk(n, z, 12176, True)
             for n in range(1, 55) for z in range(1, n + 1)}
    assert len(cases) == 1485 and sum(cases.values()) == 281063
    assert [(n,z) for (n,z),k in cases.items() if k==12176] == [(54,13),(54,27)]
    assert max(k for (n,z),k in cases.items() if n < 54) == 382
    assert all(walk(n, z, 54-n) in range(0,54,2) for n,z in cases if n < 54)
    assert sum(cases[54,z] for z in range(1,55)) == 36076
    proof5 = next((ROOT / "round5").glob("*.lean")).read_text(encoding="utf-8")
    chunks = proof5.split("  · interval_cases z")[1:]
    assert len(chunks) == 54
    for n,chunk in enumerate(chunks, 1):
        witnesses = re.findall(r"· exact ⟨(\d+), by decide, by decide⟩", chunk)
        assert [int(m) for m in witnesses] == [cases[n,z] for z in range(1,n+1)]
    proof8 = next((ROOT / "round8").glob("*.lean")).read_text(encoding="utf-8")
    phases = re.split(r"private theorem phase[0-4] ",proof8)[1:]
    assert len(phases) == 5
    t = 0
    seeds = set(range(55)) - {13,27}
    cost = 0
    for phase in phases:
        premise, target = phase.split(" := by",1)[0].split(" :\n",1)
        if t:
            assert {int(x) for x in re.findall(r"z = (\d+)",premise)} == seeds
        rows = [tuple(map(int,r)) for r in re.findall(r"rumorSeq 2 (\d+) z (\d+) = (\d+)", target)]
        n, k, _ = rows[0]
        assert n == 54+t and all((a,b)==(n,k) for a,b,_ in rows)
        cost += k * len(seeds)
        seeds = {walk(n,z,k) for z in seeds}
        assert seeds == {r for _,_,r in rows}
        t += k
        print("A177356 step",t,sorted(seeds))
    assert t == 338 and cost == 1594 and seeds == {0}
    checks = re.findall(r"rumorSeq 2 (\d+) (\d+) (\d+) = (\d+)",proof8)
    for row in checks:
        n,z,k,r = map(int,row)
        assert walk(n,z,k) == r, row
    assert len(checks)==102
    for name,n,z,limit in [("prefix13",54,13,338),("prefix27",54,27,338),("sharedTail",392,2,11838)]:
        part = proof8.split("private theorem "+name+" :",1)[1].split("  exact h",1)[0]
        elapsed, x = 0, z
        for i,row in enumerate(part.splitlines()[1:]):
            k = min(256,limit-elapsed)
            y = walk(n+elapsed,x,k)
            assert row.startswith(f"  have h{i} : rumorSeq 2 {n} {z} {elapsed+k} = {y} :=")
            if i:
                assert f"advance (t := {elapsed}) (v := {k}) h{i-1} (by decide : rumorSeq 2 {n+elapsed} {x} {k} = {y})" in row
            x,elapsed = y,elapsed+k
        assert elapsed == limit
    print("A177356: all 1485 first-hit witnesses, 102 equalities and 51 blocks checked")


def suffix(wide=False):
    # For each surviving low part only the newly added digit needs testing.
    # Python's integers avoid any bound on the intermediate product.
    S = [0]
    P = 1
    total = 0
    expected = ([7,22,92,469,1589,5783,6601,29484,45850,198724,1005706,3400791]
                if wide else [2,12,35,79,186,448,1011,2375,5517,12706,29201,67210])
    for d, wanted in enumerate(expected,1):
        N = P*10
        nxt = []
        for x in S:
            for r in range(x,N,P):
                if d == 1 and r not in (range(1,10) if wide else (1,3,7,9)):
                    continue
                total += 1
                residue = 1
                for _ in range(14):
                    residue = residue*r % N
                    if residue//P == 7:
                        break
                else:
                    nxt.append(r)
        P, S = N, nxt
        assert len(S) == wanted
        print("A391205",d,len(S),sorted(Counter(x%10 for x in S).items()),flush=True)
    assert wide or total == 515724
    hist = Counter()
    for x in S:
        if x < 3:
            continue
        t = 1
        for i in range(1,15):
            t *= x
            if "7" in str(t):
                hist[i] += 1
                break
        else:
            raise ValueError(x)
    expected_hist = ([2354104,948720,94531,3366,50,17,1] if wide
                     else [46100,19018,1992,73,10,16])
    assert hist == dict(enumerate(expected_hist,2))
    print("extensions",total,"first hits",sorted(hist.items()))


if __name__ == "__main__":
    rumor()
    suffix()
    if "--wide" in sys.argv:
        suffix(wide=True)
