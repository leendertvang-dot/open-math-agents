"""Verify A307087 diagonal identities and finite tails with integer arithmetic.

Python 3.10+ standard library only. Run with -X utf8, without -O.
No imported or executed handoff scripts. Input DATA is a JSON literal.
"""
import ast
from collections import Counter
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def search(limit=200_000, depth=12):
    """Find candidate affine first returns. Only certified results are used."""
    def visit(m, r, a, b, c, d, i):
        if i >= depth or a+c == 0:
            return
        # Split the parameter into the minimum number of progressions
        # making the leading quotient coefficient integral.
        k = (a+c) // gcd(a*c, a+c)
        if k*m > limit:
            return
        A, C = a*k, c*k
        q = A*C // (A+C)
        for w in range(k):
            B, D = b+a*w, d+c*w
            M, R = m*k, r+m*w
            E, G = A+C, B+D+1
            h, u = divmod(A*D+B*C-q*G, E)
            v = B*D-G*h
            if u == 0 and v < 0:
                # The actual quotient is one smaller when the constant
                # term after subtracting the affine quotient is negative.
                u, v = E, v+G
            if (C, D) != (u, v):
                yield from visit(M, R, C, D, u, v, i+1)
            elif u <= M and 0 <= v < R:
                yield M, R, i+1, u, v
    return sorted(visit(1, 0, 1, 0, 1, 0, 0))


def certify(row):
    """Derive affine expressions from t=0 and t=1, prove for all t>=0."""
    m, r, steps, slope, const = row
    A, B, C, D = m, r, m, r
    trace = []
    for i in range(steps):
        E, G = A+C, B+D+1
        H, V = divmod(B*D, G)
        q1, r1 = divmod((A+B)*(C+D), E+G)
        Q, U = q1-H, r1-V
        assert Q >= 0 and H >= 0 and 0 <= U <= E and 0 <= V < G, (row, i)
        assert (A*C, A*D+B*C, B*D) == (E*Q, E*H+G*Q+U, G*H+V), (row, i)
        trace.append([[Q, H], [U, V]])
        A, B, C, D = C, D, U, V
    assert (A, B) == (C, D) == (slope, const)
    assert slope <= m and const < r
    return trace


def original():
    tree = ast.parse((ROOT / "abmod-17-certificates.py").read_text(encoding="utf-8"))
    node = next(n for n in tree.body if isinstance(n, ast.Assign)
                and isinstance(n.targets[0], ast.Name) and n.targets[0].id == "DATA")
    data = json.loads(ast.literal_eval(node.value.args[0]))
    assert len(data) == 17 and sum(len(t) for _, _, t in data) == 102
    old = {(m, r): trace for m, r, trace in data}
    lean = (ROOT / "abmod-new-diagonal-returns.lean").read_text(encoding="utf-8")
    for m, r in [(300, 202), (550, 408)]:
        body = lean.split(f"theorem return{m} ", 1)[1].split("  change", 1)[0]
        qs = re.findall(r"transition \(q := (\d+)\*t\+(\d+)\)", body)
        zs = re.findall(r"have h\d+ : step [^\n]*? = \(\d+\*t\+\d+,(\d+)\*t\+(\d+)\) :=", body)
        assert len(qs) == len(zs)
        old[m, r] = [[list(map(int, q)), list(map(int, z))] for q, z in zip(qs, zs)]
    return old


def families():
    old = original()
    known = {(6, 3), (20, 12), (156, 131)}
    checked = {}
    for row in search():
        if row[:2] in known:
            continue
        trace = certify(row)
        key = row[:2]
        if key in old:
            assert trace == old[key]
        checked[row] = trace
    assert set(old) <= {row[:2] for row in checked}
    print("original families:", len(old), "transitions:", sum(map(len, old.values())))
    new = {row: t for row, t in checked.items() if row[:2] not in old}
    print("additional families:", len(new), "transitions:", sum(map(len, new.values())))
    for row in new:
        print(*row)
    return checked


def finite(max_seed=100_000):
    """Classify exactly the cycles reached by these seeds. No tail assumption."""
    done, peaks, digest = set(), (0, 0), sha256()
    max_value = max_tail = 0
    period = 1
    reached = Counter()
    witness = 0
    for n in range(max_seed+1):
        path = {}
        a = b = n
        fresh = 0
        while (a, b) not in path:
            path[a, b] = len(path)
            max_value = max(max_value, a, b)
            assert 0 <= a < 1 << 48 and 0 <= b < 1 << 48
            code = (a << 48) | b
            if code not in done:
                fresh += 1
                done.add(code)
            a, b = b, a*b % (a+b+1)
        if fresh > peaks[0]:
            peaks = fresh, n
        tail = path[a, b]
        cyc = list(path)[tail:]
        first = cyc.index(min(cyc))
        key = tuple(cyc[first:] + cyc[:first])
        reached[key] += 1
        digest.update(f"{n},{tail},{len(cyc)},{a},{b}\n".encode("ascii"))
        period = lcm(period, len(cyc))
        if tail > max_tail:
            max_tail, witness = tail, n
    print("seeds:", max_seed+1, "states:", len(done), "largest coordinate:", max_value)
    print("largest number of fresh states, first seed:", peaks)
    print("uniform tail, first seed, uniform period:", max_tail, witness, period)
    print("trajectory summary SHA256:", digest.hexdigest())
    print("cycles and basin counts:", len(reached))
    print("period, cycles, seeds:")
    for k in sorted(set(map(len, reached))):
        counts = [v for cycle,v in reached.items() if len(cycle)==k]
        print(k, len(counts), sum(counts))
    print("cycles:")
    for cycle, count in sorted(reached.items()):
        print(cycle, count)
    assert sum(reached.values()) == max_seed+1
    assert period > 0 and all(period % len(c) == 0 for c in reached)
    if max_seed == 100_000:
        assert (len(done), max_value, peaks) == (2_232_903, 27_758_980_252, (388, 69_778))
        assert (max_tail, witness, period, len(reached)) == (542, 66_796, 5148, 59)
        assert digest.hexdigest() == "db4369702f28390905adc664fddfec55a45a698653a2249f22a2a15a838a8963"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are active.")
    families()
    if "--finite" in sys.argv:
        finite()
