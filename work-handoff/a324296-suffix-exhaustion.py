# ChatGPT GPT-6.2: research draft, not Lean checked.
# A324296: for every 2 <= m < 10**10 there is a k in 1..16
# with equal adjacent decimal digits in m**k.
# Prune by suffix: a d-digit base has powers with >=d digits.
# Shorter bases are checked at their own length, not with padded zeros.
def witness(m):
    p=1
    for k in range(1,17):
        p*=m
        s=str(p)
        if any(a==b for a,b in zip(s,s[1:])): return k
    return None

def main():
    survivors=[0]
    mod=1
    total=0
    for d in range(1,11):
        M=mod*10
        new=[]
        for r in survivors:
            for i in range(10):
                x=r+i*mod
                y=1
                for k in range(1,17):
                    y=y*x%M
                    if d>1 and y//mod==(y//(mod//10))%10: break
                else: new.append(x)
        count=0
        worst=0
        for x in new:
            if x<mod or x<2: continue
            k=witness(x)
            assert k is not None, x
            worst=max(worst,k)
            count+=1
        total+=count
        print(d,len(new),count,worst,flush=True)
        survivors=new
        mod=M
    print(total)
if __name__=="__main__": main()
# Observed digit length / suffix survivors / full power checks / max k among survivors:
# 1 10 8 16
# 2 50 43 9
# 3 96 89 7
# 4 482 428 7
# 5 2475 2230 7
# 6 16750 15072 7
# 7 32032 28830 7
# 8 92215 82987 6
# 9 304592 274110 6
# 10 1189594 1070647 6
# Total full power checks 1474444. No counterexample below 10**10.
# Compare upstream PRs 176381 and 215527, check for duplicates.
# Not a proof of infinite conjecture. No lease or upstream submission.
