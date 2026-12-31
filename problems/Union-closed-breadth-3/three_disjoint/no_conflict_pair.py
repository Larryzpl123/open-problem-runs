"""Lemma 2 in three_disjoint.md, exact: for every size vector, SAT problem 'a system of contents without a conflict pair that defeats every weight in a finite list'.
UNSAT for all ten sizes proves the lemma.  Weights on C_j in units of 1/8: every point >= 2, sum 8; list: 2 on each point and the rest on one point, or uniform rest split on two points."""
import itertools
from pysat.solvers import Cadical153
def weights(k):
    r=8-2*k;out=set()
    for i in range(k):
        for l in range(i,k):
            p=[2]*k;p[i]+=r//2;p[l]+=r-r//2;out.add(tuple(p))
    return sorted(out)
def go(n):
    full=[(1<<k)-1 for k in n];ty=[x for x in itertools.product(*[range(f+1) for f in full]) if sum(v>0 for v in x)>=2]
    ok=lambda x,y: all(a|b in(a,b) for a,b in zip(x,y)) or sum((a|b)==f for a,b,f in zip(x,y,full))>=2
    conf=lambda x,y: all(x) and all(y) and all(a&b==0 for a,b in zip(x,y)) and any((a|b)!=f for a,b,f in zip(x,y,full))
    s=Cadical153();nw=0
    for i,j in itertools.combinations(range(len(ty)),2):
        if not ok(ty[i],ty[j]) or conf(ty[i],ty[j]): s.add_clause([-i-1,-j-1])
    for p in itertools.product(*[weights(k) for k in n]):
        nw+=1;s.add_clause([i+1 for i,x in enumerate(ty) if sum(p[j][q] for j in range(3) for q in range(n[j]) if x[j]>>q&1)<(12 if all(x) else 8)])
    r=s.solve();print(n,'contents',len(ty),'weights',nw,'counterexample' if r else 'none (UNSAT)',flush=True)
    if r: print([ty[v-1] for v in s.get_model() if v>0])
for n in itertools.combinations_with_replacement((1,2,3),3): go(n[::-1])
