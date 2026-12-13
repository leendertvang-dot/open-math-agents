#!/usr/bin/env python3
"""Independent witness generation for finite A177356 step.
Python integer arithmetic; verify again using Lean before submission."""
import csv
from pathlib import Path
out=Path(__file__).parent
rows=[]
for n in range(1,55):
    for z in range(1,n+1):
        x=z
        for m in range(1,12177):
            x=(2*x)%(n+m)
            if x==0:break
        else:raise AssertionError((n,z))
        rows.append((n,z,m))
assert len(rows)==1485 and max(r[2] for r in rows)==12176
assert sum(r[2] for r in rows)==281063
with (out/'rumor_witnesses.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['n','z0','first_zero']);w.writerows(rows)
# Independent arithmetic implementation: subtraction, not remainder.
for n,z,m in rows:
    x=z
    for k in range(1,m+1):
        x*=2
        while x>=n+k:x-=n+k
        assert (x==0)==(k==m)
print('1485 cases; 281063 transitions; maximum 12176; all passed')
