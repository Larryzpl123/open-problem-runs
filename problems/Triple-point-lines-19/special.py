"""Step 3. The 13 classes without a construction plan on at most 2 parameters.   python special.py"""
import pickle,itertools
from classify import plans
from search import setup,Comp,search,degs,facs2
from lib import *
def fano(B): return any(sum(set(b)<=set(S) for b in B)==7 for S in itertools.combinations(range(11),7))
def hesse(B): return any(sum(set(b)<=set(S) for b in B)==12 for S in itertools.combinations(range(11),9))
def without(B,x): return [tuple(y-(y>x) for y in b) for b in B if x not in b]
for i,(B,pl) in enumerate(pickle.load(open('classes.pkl','rb'))):
    if pl is not None: continue
    if fano(B): print(i,'contains a Fano plane: not realizable in characteristic 0'); continue
    if hesse(B): print(i,'contains AG(2,3), i.e. the STS(19) has a sub-STS(9): see hesse.py'); continue
    x=next(x for x in range(11) if sum(x in b for b in B)==1); B2=without(B,x); q=setup(10,B2,plans(10,B2,2))
    if q=='dead' or (q[0]!='zerodim' and not q[1]): print(i,'10 of its points are already not realizable'); continue
    assert q[0]=='zerodim'; _,V,fs,bad=q
    # two curves meeting in finitely many points: list the points outside the degenerate locus
    sols=[]
    for f in fs[0].values():
        for h in fs[1].values():
            S=Comp.__new__(Comp); S.V,S.f,S.bad,S.pt,S.tr=V,f,bad,{},{}; from collections import Counter; S.stat=Counter()
            d=degs(f); S.ev=0 if d[0]>0 and (d[1]==0 or d[0]<=d[1]) else 1
            S.RB=[(b,facs2(b) if degs(b)[S.ev]==0 else facs2(f.resultant(b,('s','t')[S.ev]))) for b in bad.values()]
            R=h if degs(h)[S.ev]==0 else f.resultant(h,('s','t')[S.ev])
            F=S.fib(R,h)
            for k in F: sols.append((f,h,[g for kk,g in facs(R).items() if kk==k][0]))
    g=t*t+4*t-1; print(i,'rest rigid at',[(str(a),str(b),str(c)) for a,b,c in sols])
    assert len(fs)==2 and sols
    # every solution has t^2+4t-1=0 and s=-1 or s=-t ; put the last point back with a new parameter
    done=0
    for sub in (C.constant(-1),-t):
        if any(c.compose(sub,t,ctx=C)%g!=0 for c in (sols[0][0],sols[0][1])): continue
        assert all(c==g for _,_,c in sols); done+=1
        U=[norm(tuple(c.compose(sub,t,ctx=C) for c in v)) for v in V]; y,z=[w for b in B if x in b for w in b if w!=x]
        U.insert(x,None); W=U[:]; W[x]=tuple(s*U[y][k]+U[z][k] for k in range(3)); bad2={}
        for T in itertools.combinations(range(11),3):
            d=dot(cross(W[T[0]],W[T[1]]),W[T[2]])
            if T in set(B): assert d%g==0
            else: assert d%g!=0; bad2.update(facs(d))
        S=Comp(B,W,g,bad2,2); out=[]; search(S,out); print('   sqrt(5) family: extensions to an STS(19):',len(out),dict(S.stat))
    assert done==1 and len(sols)==1
