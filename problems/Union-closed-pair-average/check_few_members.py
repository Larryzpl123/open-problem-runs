# Separate check for Result 11 (proofs.md, section 10): lists the inclusion orders of union-closed families with N members
# and tests Conjecture H in exact fractions.   python3 check_few_members.py 9
import sys,time
from fractions import Fraction as Q
# semilattice: list up[i] = bitmask of elements >= i (incl. i); element 0 = top; later ones are added as minimal elements
def canon(up):
    n=len(up);dn=[sum(1<<j for j in range(n) if up[j]>>i&1) for i in range(n)]
    c=[(bin(up[i]).count('1'),bin(dn[i]).count('1')) for i in range(n)]
    U=[[j for j in range(n) if j!=i and up[i]>>j&1] for i in range(n)];D=[[j for j in range(n) if j!=i and dn[i]>>j&1] for i in range(n)]
    def ref(c):
        k=-1
        while True:
            s=[(c[i],tuple(sorted(c[j] for j in U[i])),tuple(sorted(c[j] for j in D[i]))) for i in range(n)]
            r={v:t for t,v in enumerate(sorted(set(s)))};c=[r[v] for v in s]
            if len(r)==k:return c
            k=len(r)
    best=[None]
    def go(c):
        c=ref(c);cl={}
        for i,x in enumerate(c):cl.setdefault(x,[]).append(i)
        m=[x for x in sorted(cl) if len(cl[x])>1]
        if not m:
            o=sorted(range(n),key=lambda i:c[i]);pos={v:t for t,v in enumerate(o)}
            k=tuple(sum(1<<pos[j] for j in range(n) if up[v]>>j&1) for v in o)
            if best[0] is None or k<best[0]:best[0]=k
            return
        x=m[0];tw=[]
        for i in cl[x]:
            sig=(up[i]&~(1<<i),dn[i]&~(1<<i))
            if sig in tw:continue      # true twins: same result
            tw.append(sig);go([2*a+(1 if j==i else 0) for j,a in enumerate(c)])
    go(c);return best[0]
def ext(up):
    n=len(up)
    for W in range(1,1<<n):
        if not W&1:continue
        m=W;ok=True
        while m:
            b=m&-m;m^=b
            if up[b.bit_length()-1]&~W:ok=False;break
        if not ok:continue
        for x in range(n):
            z=W&up[x]
            if not any(z>>y&1 and up[y]&z==z for y in range(n)):ok=False;break
        if ok:yield up+[W|1<<n]
def H(up):
    n=len(up);cols=[]
    for M in range(1,n):
        s=up[M]&~(1<<M)
        if any(s>>y&1 and up[y]&s==s for y in range(n)): # one upper neighbour
            low=sum(1<<j for j in range(n) if up[j]>>M&1);cols.append((n-bin(low).count('1'),low))
    cols.sort(reverse=True);t=0
    for a in range(n):
        for b in range(a):
            t+=Q(1,next(f for f,l in cols if (l>>a^l>>b)&1))
    return n-1-t
L=[[1]];T=time.time()
for N in range(2,int(sys.argv[1])+1):
    d={}
    for u in L:
        for v in ext(u):
            k=canon(v)
            if k not in d:d[k]=v
    L=list(d.values());s=[H(u) for u in L];p=[x for x in s if x>0]
    print(N,len(L),'equal',s.count(0),'neg',sum(x<0 for x in s),'least pos',min(p) if p else None,'%.0fs'%(time.time()-T),flush=True)
