"""Replay the bounded certificate independently using a backward closure.

The input cycle table is untrusted. Check it before using the cycle states.
No external packages, no hidden input, no dependence on verify.py.
"""
import ast
from collections import Counter
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")


def step(z):
    a, b = z
    # a*b is congruent to -b*(b+1) modulo a+b+1.
    return b, (-b*(b+1)) % (a+b+1)


def pack(z):
    a, b = z
    assert 0 <= a < 2**40 and 0 <= b < 2**40
    return (a << 40) | b


data = Path(__file__).with_name("results.txt").read_text(encoding="utf-8-sig")
lines = data.split("\ncycles:\n")[1].splitlines()
labels = {}
target, got = Counter(), Counter()
period = 1
for i, line in enumerate(lines):
    states, count = line.rsplit(" ", 1)
    cycle = ast.literal_eval(states)
    target[i] = int(count)
    assert cycle and target[i] > 0
    for z, nxt in zip(cycle, cycle[1:] + cycle[:1]):
        assert step(z) == nxt and pack(z) not in labels
        labels[pack(z)] = (i, 0)
    period = lcm(period, len(cycle))

tail = -1
for n in range(100_001):
    state = n, n
    trail = []
    while pack(state) not in labels:
        assert len(trail) < 542
        trail.append(pack(state))
        state = step(state)
    i, distance = labels[pack(state)]
    for u in reversed(trail):
        distance += 1
        labels[u] = i, distance
    assert distance <= 542
    if distance > tail:
        tail, witness = distance, n
    got[i] += 1

assert got == target and len(got) == 59
assert (tail, witness, period, len(labels)) == (542, 66_796, 5148, 2_232_903)
print("Verified 100001 seeds, 59 directed cycles, tail 542 and period 5148.")
