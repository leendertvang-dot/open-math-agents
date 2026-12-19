"""Reproduce the decimal suffix bound. Python 3, arbitrary precision."""
from collections import Counter
from array import array
import re
pair=re.compile(r'(\d)\1')
survivors=array('Q',[0])
total=0
expected=[10,50,96,482,2475,16750,32032,92215,304592,1189594,2663199]
for d in range(1,12):
    base=10**(d-1)
    m=base*10
    result=array('Q')
    counts=Counter()
    for r in survivors:
        for n in range(r,m,base):
            # At d=1 there is no pair. Otherwise the only new pair
            # consists of the leading two digits of the padded suffix.
            if d>1:
                v=1
                for k in range(16):
                    v=v*n%m
                    if (v//(base//10))%11==0:break
                else:
                    result.append(n)
                    if n>=base:
                        w=n
                        for k in range(1,17):
                            if pair.search(str(w)): counts[k]+=1;break
                            w*=n
                        else:raise ArithmeticError(n)
                continue
            result.append(n)
            if n>1:counts[next(k for k in range(1,17) if pair.search(str(n**k)))]+=1
    survivors=result
    total+=sum(counts.values())
    print(d,len(result),total,sorted(counts.items()),sorted(Counter(x%10 for x in result).items()),flush=True)
    assert len(result)==expected[d-1]
    if d==10:assert total==1474444
assert total==3871317 and counts=={2:1613044,3:704678,4:76341,5:2783,6:27}
