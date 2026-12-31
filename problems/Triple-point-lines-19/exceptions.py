"""Step 4. The STS(19) without an independent set of 8 points: found among the systems invariant under Z19:Z3 (x -> x+1, x -> 7x);
by Colbourn et al. (2010) there are exactly two.  Shows that neither is realizable in characteristic 0.   python exceptions.py"""
import itertools,pynauty
from flint import fmpz_poly
from classify import plans
from lib import *
def orb(b): return frozenset(tuple(sorted((m*x+a)%19 for x in b)) for m in (1,7,11) for a in range(19))
O=[o for o in {orb(b) for b in itertools.combinations(range(19),3)} if len(o)*3==len({p for b in o for p in itertools.combinations(b,2)})]
cl={}
for k in (1,2,3):
    for c in itertools.combinations(O,k):
        B=sorted(frozenset().union(*c))
        if len(B)==57 and len({p for b in B for p in itertools.combinations(b,2)})==171:
            g=pynauty.Graph(76,adjacency_dict={19+i:list(b) for i,b in enumerate(B)},vertex_coloring=[set(range(19)),set(range(19,76))])
            cl.setdefault(pynauty.certificate(g),(B,round(pynauty.autgrp(g)[1])))
def independent8(B):
    bs=[sum(1<<x for x in b) for b in B]
    return any(all(sum(1<<x for x in S)&b!=b for b in bs) for S in itertools.combinations(range(19),8))
def decide(B):
    p,fr,st=plans(19,B,2); V=[None]*19; par=[t,s]; cons=[]
    for q,e in zip(fr,[(ONE,ZERO,ZERO),(ZERO,ONE,ZERO),(ZERO,ZERO,ONE),(ONE,ONE,ONE)]): V[q]=e
    for q,bb in st:
        if len(bb)==0: V[q]=(par.pop(),par.pop(),ONE)
        elif len(bb)==1: x,y=bb[0]; u=par.pop(); V[q]=tuple(u*V[x][i]+V[y][i] for i in range(3))
        else:
            V[q]=norm(cross(cross(V[bb[0][0]],V[bb[0][1]]),cross(V[bb[1][0]],V[bb[1][1]])))
            if V[q] is None: return 'two different block lines are forced to coincide: not realizable'
            cons+=[dot(cross(V[x],V[y]),V[q]) for x,y in bb[2:]]
    bad={}
    for T in itertools.combinations(range(19),3):
        if T not in set(B):
            d=dot(cross(V[T[0]],V[T[1]]),V[T[2]])
            if d==0: return f'the non-block {T} is forced to be collinear: not realizable'
            bad.update(facs(d))
    cons=[c for c in cons if c!=0]; good=[g for k,g in facs(cons[0]).items() if k not in bad]
    for f in good:   # f = A(s) t + B(s); substitute t = -B/A in all other conditions
        assert max(e[1] for e,_ in f.terms())==1
        mon=lambda c,e: fmpz_poly([0]*e+[int(c)]); A=Bp=fmpz_poly([0])
        for (a,b),c in f.terms():
            if b: A+=mon(c,a)
            else: Bp+=mon(c,a)
        assert A.gcd(Bp).degree()==0
        def sub(g):
            D=max(e[1] for e,_ in g.terms()); o=fmpz_poly([0])
            for (a,b),c in g.terms(): o+=mon(c,a)*(-Bp)**b*A**(D-b)
            return o
        G=fmpz_poly([0])
        for c in cons[1:]: G=G.gcd(sub(c))
        roots=[q for q,_ in G.factor()[1]]; degenerate={str(q) for b in bad.values() for q,_ in sub(b).factor()[1]}|{str(q) for q,_ in A.factor()[1]}
        if any(str(q) not in degenerate for q in roots): return 'REALIZABLE?'
        assert len(good)==1; return f'conditions meet only at the roots of {roots}, where three non-block points become collinear: not realizable'
    return 'first condition has only degenerate factors: not realizable'
for B,a in cl.values(): print('|Aut| =',a,'; independent 8-set:',independent8(B),';',decide(B))
