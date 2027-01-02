"""Exact checks for proofs.md. Members are bit masks.  python3 check.py"""
from fractions import Fraction as Q
from itertools import combinations
import random
def cnt(F,i): return sum(x>>i&1 for x in F)
def L(F,n):
    f=[cnt(F,i) for i in range(n)]
    return sum((Q(1,max(f[i] for i in range(n) if (x^y)>>i&1)) for x,y in combinations(F,2)),Q(0))
def first_pairs(F,order):
    """for each i: pairs of F whose first separating point in 'order' is i"""
    out=dict.fromkeys(order,0)
    for x,y in combinations(F,2):
        for i in order:
            if (x^y)>>i&1: out[i]+=1; break
    return out
def downsets(n,rel):   # rel: pairs (a,b), a below b
    return [x for x in range(1<<n) if all(not(x>>b&1) or x>>a&1 for a,b in rel)]
def posets(n):         # natural labellings, transitively closed
    P=list(combinations(range(n),2))
    for m in range(1<<len(P)):
        r={p for k,p in enumerate(P) if m>>k&1}
        if all((a,d) in r for a,b in r for c,d in r if b==c): yield r
def check(n,rel):
    F=downsets(n,rel); N=len(F); assert L(F,n)<=N-1
    for c in range(n):
        if any(b==c for a,b in rel): continue
        G=[x for x in F if x>>c&1]; K=[x for x in F if not x>>c&1]
        assert {x|1<<c for x in K}<=set(G)
        od=sorted((i for i in range(n) if i!=c),key=lambda i:-cnt(G,i))
        PG,PK=first_pairs(G,od),first_pairs(K,od)
        for i in od:
            g,k=cnt(G,i),cnt(K,i)
            assert PK[i]*g<=PG[i]*k if k else PK[i]==0       # claim (c)
        assert L(F,n)<=len(K)+L(G,n)                          # step (d)
    return 1
def excess(F,n):       # left side minus right side of Conjecture L
    f=[cnt(F,i) for i in range(n)]; V=max(F); N=len(F)
    return sum(max(f[i] for i in range(n) if f[i] and not x>>i&1) for x in F if x!=V)-N*(N-1)//2
def closure(gens):
    F={0}
    for g in gens: F|={g|x for x in F}
    return sorted(F)
def fast_L(F,n):        # left side of H, by splitting classes along the order of decreasing frequency
    f=[cnt(F,i) for i in range(n)]; tot=Q(0); classes=[F]
    for i in sorted(range(n),key=lambda i:-f[i]):
        new=[]; pairs=0
        for c in classes:
            a=[x for x in c if x>>i&1]; b=[x for x in c if not x>>i&1]; pairs+=len(a)*len(b)
            new+=[y for y in (a,b) if len(y)>1]
        classes=new
        if pairs: tot+=Q(pairs,f[i])
    return tot
def sixty():           # points (b,C), C a 3-subset of the six positions without b; generators: one position i,
    P=[(b,C) for b in range(6) for C in combinations([x for x in range(6) if x!=b],3)]  # (b,C) present if i in C, free if i=b
    base=[sum(1<<k for k,(b,C) in enumerate(P) if i in C) for i in range(6)]
    gens=base+[base[b]|1<<k for k,(b,C) in enumerate(P)]
    F=set(gens); todo=list(F)
    while todo:
        x=todo.pop()
        for g in gens:
            if x|g not in F: F.add(x|g); todo.append(x|g)
    return sorted(F),len(P)
if __name__=="__main__":
    for n in range(1,6): print("posets on",n,"points, natural labellings:",sum(check(n,r) for r in posets(n)))
    random.seed(1); t=0
    for _ in range(60):
        n=random.choice([6,7]); r={p for p in combinations(range(n),2) if random.random()<random.choice([.15,.3,.5])}
        while True:
            e={(a,d) for a,b in r for c,d in r if b==c}-r
            if not e: break
            r|=e
        t+=check(n,r)
    print("random posets on 6, 7 points:",t)
    # product rule
    def rnd(n):
        S={0} if random.random()<.5 else set()
        for _ in range(random.randint(2,4)):
            g=random.randrange(1,1<<n); S|={g}|{g|s for s in S}
        return sorted(S)
    for _ in range(300):
        A,B=rnd(3),rnd(3); P=[a|b<<3 for a in A for b in B]
        assert L(P,6)<=len(B)*L(A,3)+L(B,3)
    print("product rule: 300 pairs of families")
    F=closure([2911,1967,3679,3503,3423,2991,1887,3759,80,160]); f=[cnt(F,i) for i in range(12)]; c=f.index(max(f))
    Fc=[x for x in F if x>>c&1]; print("example:",len(F),"members, e(F) =",excess(F,12),", e(F_c) =",excess(Fc,12))
    assert len(F)==19 and all(a|b in F for a in F for b in F) and (excess(F,12),excess(Fc,12))==(57,59)
    assert fast_L(F,12)==L(F,12)
    F,n=sixty(); G=[x for x in F if x&1]; left,right=fast_L(F,n),len(F)-len(G)+fast_L(G,n)
    print("60 points:",len(F),"members, H:",round(float(left),1),"<=",len(F)-1,", one step:",round(float(left),1),">",round(float(right),1))
    assert len(F)==10125 and len({cnt(F,i) for i in range(n)})==1 and right<left<=len(F)-1
