#!/usr/bin/env python3
"""Independent finite-horizon verification for the A177356 recurrence.

This is research only, not a Lean proof or an upstream submission.
"""
H = 12230

def forward(n, z, horizon=H):
    m = n
    while z and m < horizon:
        m += 1
        z = (2 * z) % m
    return m, z

def audit_row(n):
    bad = []
    latest = 0
    count_latest = 0
    for z in range(n + 1):
        m, x = forward(n, z)
        if x:
            bad.append((z, x))
        elif m > latest:
            latest, count_latest = m, 1
        elif m == latest:
            count_latest += 1
    return bad, latest, count_latest

def main():
    for n in (54, 3071, 3072):
        bad, latest, count = audit_row(n)
        print(f"row={n} bad={bad} latest={latest} count_latest={count}")
    assert audit_row(54) == ([], H, 2)
    assert audit_row(3071) == ([], H, 1476)
    assert audit_row(3072) == ([(1037, 12070), (1079, 12070),
                               (1805, 12070), (1847, 12070)], H, 1480)
    assert (2 * ((2 * 13) % 55)) % 56 == 52
    assert (2 * ((2 * 27) % 55)) % 56 == 52

if __name__ == "__main__":
    main()
