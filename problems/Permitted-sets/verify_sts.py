# Independent check, no LP and no SAT: every signing class of the plane contains a balanced trade.
import itertools,json,sys
from fractions import Fraction
import sts,sts2
def main(name):
    n,L=getattr(sts,name)(); r,certs=sts2.run2(name,n,L); P=sts.Prob(n,L); G=sts.autos(n,L)
    out=[]
    for c in certs:
        x=P.exact(sorted(c)); d=1
        for f in x:
            import math; d=d*f.denominator//math.gcd(d,f.denominator)
        out.append([[list(P.T[j]),int(f*d)] for j,f in zip(sorted(c),x)])
    json.dump({'n':n,'lines':L,'trades':out},open(name+'_trades.json','w'))
    # ---- check from the json alone
    D=json.load(open(name+'_trades.json')); n=D['n'];L=[tuple(l) for l in D['lines']]
    for tr in D['trades']:
        load={}
        for t,m in tr:
            assert m>0 and tuple(t) not in L
            for e in itertools.combinations(t,2): load[e]=load.get(e,0)+m
        for l in L: assert len({load.get(e,0) for e in itertools.combinations(l,2)})==1
    E=list(itertools.combinations(range(n),2)); I={e:i for i,e in enumerate(E)}
    # solve parity equations by gauss, gauge s_0j=0
    eq=[1<<I[0,j] for j in range(1,n)]+[sum(1<<I[e] for e in itertools.combinations(l,2)) for l in L]
    piv={}
    for v in eq:
        for p in sorted(piv,reverse=True):
            if v>>p&1: v^=piv[p]
        if v: 
            p=v.bit_length()-1
            for q in piv:
                if piv[q]>>p&1: piv[q]^=v
            piv[p]=v
    free=[i for i in range(len(E)) if i not in piv]; basis=[]
    for f in free:
        b=1<<f
        for p,v in piv.items():
            if v>>f&1: b|=1<<p
        basis.append(b)
    masks=set()
    for tr in D['trades']:
        for g in G: masks.add(frozenset(sum(1<<I[tuple(sorted((g[a],g[b])))] for a,b in itertools.combinations(t,2)) for t,m in tr))
    masks=sorted(masks,key=len); use=[0]*20; cur=0; N=1<<len(free)
    for k in range(N):
        if k: 
            low=(k&-k).bit_length()-1; cur^=basis[low]
        for M in masks:
            if all((cur&t).bit_count()%2==0 for t in M): use[len(M)]+=1;break
        else: raise SystemExit('UNCOVERED')
    print(name,'classes',N,'all contain a balanced trade; first-trade sizes',{i:u for i,u in enumerate(use) if u})
for x in sys.argv[1:]: main(x)
