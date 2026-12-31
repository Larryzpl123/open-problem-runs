# STS realizability by permitted sets: reduced form.
# Unknown signs s_ij in GF(2). A triple is balanced if s_ij+s_jk+s_ik=0. Lines must be balanced.
# STS is realizable iff for some s there is z on edges with z(L)=0 on lines, z(T)<0 on every balanced non-line.
# Farkas: not realizable for s iff some nonneg nonzero mu on balanced non-lines has edge load constant on each line.
import sys,itertools,random,time
import numpy as np, highspy
from fractions import Fraction
from pysat.solvers import Solver
def fano(): return 7,[tuple(sorted(((i)%7,(i+1)%7,(i+3)%7))) for i in range(7)]
def ag23():
    P=[(a,b) for a in range(3) for b in range(3)];I={p:i for i,p in enumerate(P)}
    L=set()
    for p,q in itertools.combinations(P,2):
        r=tuple((-p[k]-q[k])%3 for k in (0,1)); L.add(tuple(sorted((I[p],I[q],I[r]))))
    return 9,sorted(L)
def cyc13(): return 13,sorted({tuple(sorted(((i+a)%13 for a in B))) for i in range(13) for B in ((0,1,4),(0,2,7))})
def pasches(n,L):
    third={}
    for l in L:
        for a,b,c in itertools.permutations(l): third[a,b]=c
    S=set()
    for l1,l2 in itertools.combinations(L,2):
        m=set(l1)&set(l2)
        if len(m)!=1: continue
        a,=m; b,c=[x for x in l1 if x!=a]; d,e=[x for x in l2 if x!=a]
        for (p,q) in ((d,e),(e,d)):
            if third[b,p]==third[c,q]: S.add(frozenset(map(frozenset,(l1,l2,(b,p,third[b,p]),(c,q,third[c,q])))))
    return S
def noncyc13():
    n,L=cyc13(); P=min(pasches(n,L),key=lambda s:sorted(map(sorted,s)))
    P=[set(x) for x in P]; pts=set().union(*P); L=[l for l in L if set(l) not in P]
    # switch pasch: complement each line within the 6 points
    L+= [tuple(sorted(pts-p)) for p in P]
    return n,sorted(L)
def check_sts(n,L):
    c={}
    for l in L:
        for e in itertools.combinations(sorted(l),2): c[e]=c.get(e,0)+1
    assert len(c)==n*(n-1)//2 and set(c.values())=={1}
class Prob:
    def __init__(s,n,L):
        check_sts(n,L); s.n=n;s.L=L;s.E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}
        Ls=set(L); s.T=[t for t in itertools.combinations(range(n),3) if t not in Ls]
        s.te=[[s.E[a,b],s.E[a,c],s.E[b,c]] for a,b,c in s.T]; s.le=[[s.E[a,b],s.E[a,c],s.E[b,c]] for a,b,c in L]
        # rows: for each line, load(e1)-load(e2)=0, load(e1)-load(e3)=0
        s.row={}
        for i,(a,b,c) in enumerate(s.le):
            s.row[a]=[(2*i,1),(2*i+1,1)]; s.row[b]=[(2*i,-1)]; s.row[c]=[(2*i+1,-1)]
        s.m=2*len(L)
        s.A=np.zeros((s.m+1,len(s.T)))
        for j,t in enumerate(s.te):
            for e in t:
                for r,v in s.row[e]: s.A[r,j]+=v
            s.A[s.m,j]=1
        h=highspy.Highs(); h.setOptionValue('output_flag',False); s.h=h
        import scipy.sparse as sp
        C=sp.csc_matrix(s.A); lp=highspy.HighsLp(); lp.num_col_=len(s.T); lp.num_row_=s.m+1
        lp.col_cost_=np.zeros(len(s.T)); lp.col_lower_=np.zeros(len(s.T)); lp.col_upper_=np.full(len(s.T),highspy.kHighsInf)
        b=np.zeros(s.m+1);b[-1]=1; lp.row_lower_=b;lp.row_upper_=b
        lp.a_matrix_.format_=highspy.MatrixFormat.kColwise
        lp.a_matrix_.start_=C.indptr;lp.a_matrix_.index_=C.indices;lp.a_matrix_.value_=C.data
        h.passModel(lp); s.idx=np.arange(len(s.T),dtype=np.int32)
    def trade(s,bal,cost):
        """trade supported on balanced triples (bool array); None if LP infeasible"""
        N=len(s.T); ub=np.where(bal,highspy.kHighsInf,0.0)
        s.h.changeColsBounds(N,s.idx,np.zeros(N),ub); s.h.changeColsCost(N,s.idx,cost)
        s.h.run(); st=s.h.getModelStatus()
        if st!=highspy.HighsModelStatus.kOptimal: return None
        x=np.array(s.h.getSolution().col_value); return np.nonzero(x>1e-9)[0]
    def exact(s,sup):
        """exact check: positive rational mu with support inside sup; returns integer dict or None"""
        k=len(sup); M=[[Fraction(int(s.A[r,j])) for j in sup]+[Fraction(int(r==s.m))] for r in range(s.m+1)]
        piv=[];r=0
        for c in range(k):
            p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
            if p is None: return None
            M[r],M[p]=M[p],M[r]; q=M[r][c]; M[r]=[v/q for v in M[r]]
            for i in range(len(M)):
                if i!=r and M[i][c]!=0:
                    f=M[i][c]; M[i]=[u-f*v for u,v in zip(M[i],M[r])]
            piv.append(c); r+=1
        if any(M[i][k]!=0 for i in range(r,len(M))): return None
        x=[M[i][k] for i in range(k)]
        return x if all(v>0 for v in x) else None
def autos(n,L):
    third={}
    for l in L:
        for a,b,c in itertools.permutations(l): third[a,b]=c
    gens=[];cur=[];res=[]
    def closure(m):
        m=dict(m);ch=True
        while ch:
            ch=False
            for a,b in list(itertools.combinations(m,2)):
                c=third[a,b];d=third.get((m[a],m[b]))
                if d is None: return None
                if c in m:
                    if m[c]!=d: return None
                else: m[c]=d;ch=True
        return m if len(set(m.values()))==len(m) else None
    def rec(m):
        if len(m)==n: res.append([m[i] for i in range(n)]);return
        a=next(i for i in range(n) if i not in m)
        for b in range(n):
            if b in m.values(): continue
            q=closure({**m,a:b})
            if q: rec(q)
    rec({}); return res
def run(name,n,L,maxit=10**9,tl=1e9):
    P=Prob(n,L); t0=time.time(); G=autos(n,L); print(name,'aut',len(G),'nonlines',len(P.T),flush=True)
    s=Solver('cadical153'); nE=len(P.E); ev=lambda e:e+1; tv=lambda j:nE+1+j
    TI={t:j for j,t in enumerate(P.T)}
    for i in range(1,n): s.add_clause([-ev(P.E[0,i])])   # switching gauge
    for l in P.le:
        a,b,c=map(ev,l)
        for c0 in ([-a,b,c],[a,-b,c],[a,b,-c],[-a,-b,-c]): s.add_clause(c0)
    for j,t in enumerate(P.te):    # tv true = balanced
        a,b,c=map(ev,t);u=tv(j)
        for x,y,z in itertools.product((0,1),repeat=3):
            u1=(x+y+z)%2==0
            s.add_clause([-a if x else a,-b if y else b,-c if z else c,u if u1 else -u])
    seen=set();it=0;certs=[]
    rng=np.random.default_rng(1)
    while s.solve():
        it+=1; m=s.get_model(); bal=np.array([m[tv(j)-1]>0 for j in range(len(P.T))])
        for rep in range(4):
            best=P.trade(bal,rng.random(len(P.T)))
            if best is None:
                print('FEASIBLE signs (float): possible realization',it); return ('SAT',[m[e] for e in range(nE)])
            x=P.exact(best)
            if x is None: print('exact fail',len(best)); continue
            key=frozenset(best.tolist())
            if key in seen: continue
            certs.append(key)
            for g in G:
                k2=frozenset(TI[tuple(sorted(g[v] for v in P.T[j]))] for j in key)
                if k2 not in seen: seen.add(k2); s.add_clause([-tv(j) for j in k2])
        if it%200==0: print(it,'clauses',len(seen),'last size',len(best),'t',round(time.time()-t0),flush=True)
        if time.time()-t0>tl: print('timeout');return ('TO',None)
    print(name,'UNSAT: not realizable. iterations',it,'orbits',len(certs),'clauses',len(seen),'sizes',sorted({len(c) for c in certs}),'t',round(time.time()-t0,1)); return ('UNSAT',certs)
if __name__=='__main__':
    tl=float(sys.argv[2]) if len(sys.argv)>2 else 1e9
    run(sys.argv[1],*globals()[sys.argv[1]](),tl=tl)
