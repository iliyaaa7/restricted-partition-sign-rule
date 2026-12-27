"""Exhaustively check the matching and total variation formula for 1 <= b < a <= 5, 1 <= m <= 5."""
from collections import Counter, defaultdict
from itertools import product
def chains(c):
    if not c:
        yield [()]
        return
    for chain in chains(c[:-1]):
        p,d=len(chain)-1,c[-1]
        for i in range(min(p,d)+1):
            yield [x+(i,) for x in chain[:p-i+1]]+[chain[p-i]+(j,) for j in range(i+1,d+1)]
def sub(c,x):
    return tuple(u-v for u,v in zip(c,x))
N=0
for m in range(1,6):
    for a,b in product(range(1,6),repeat=2):
        if a<=b: continue
        strict=set()
        left,right=defaultdict(Counter),defaultdict(Counter)
        mismatch=Counter()
        for c in product(range(a+b+1),repeat=m):
            if sum(c)>a+b:continue
            t=sum(i*v for i,v in enumerate(c,1))
            X={x for x in product(*(range(d+1) for d in c)) if sum(x)<=a and sum(c)-sum(x)<=b}
            out=[]
            for chain in chains(c):
                for x,y in zip(chain,chain[::-1]):
                    if x not in X: continue
                    z=sub(c,x) if sum(x)<=b else sub(c,y)
                    assert all(u>=v for u,v in zip(x,sub(c,z)))
                    if x!=sub(c,z): strict.add(t)
                    out.append(z)
                    left[t][x]+=1
                    right[t][sub(c,x)]+=1
                    mismatch[t]+=int(x!=sub(c,z))
            assert len(out)==len(X) and set(out)==X
            N+=len(out)
        for t,L in left.items():
            R=right[t]
            excess=sum(n for x,n in L.items() if sum(x)>b)
            assert sum(abs(L[x]-R[x]) for x in L.keys()|R.keys())==2*mismatch[t]==2*excess
        assert strict==set(range(b+1,m*(a+b)+1))
print(N,'ordered pairs verified')
