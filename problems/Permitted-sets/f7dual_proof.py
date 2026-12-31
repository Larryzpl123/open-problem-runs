"""Dual Fano matroid F7* is not the independence complex of the permitted sets of any symmetric matrix.
Exact linear arithmetic (z3). See f7dual_proof.md for the derivation of every constraint.
usage: f7dual_proof.py 61 | 52 K (K = index of the orbit of the negative set) | control
The builders take the list of lines, so that a list with one line removed (F7-, whose dual IS realizable) is a positive control."""
import sys,itertools,time,math
from z3 import *
FANO=[tuple(sorted((i%7,(i+1)%7,(i+3)%7))) for i in range(7)]
T3=list(itertools.combinations(range(7),3)); E=list(itertools.combinations(range(7),2))
ed=lambda i,j:(min(i,j),max(i,j))
def line_of(L): return {(a,b):l for l in L for a,b in itertools.permutations(l,2)}
def fresh(cache,k):
    if k not in cache: cache[k]=Bool('b_'+'_'.join(map(str,k)).replace(' ',''))
    return cache[k]
def case61(s,L):
    c={e:Real('c%d%d'%e) for e in E}; line=line_of(L); B={}
    NL=[t for t in T3 if t not in L]; v={}
    for t in NL:
        for x in t:
            a,b=[y for y in t if y!=x]
            v[t,x]=fresh(B,('g',line[a,b],x)) if (a,b) in line else fresh(B,('v',t,x))
    for l in L:
        for t in NL:
            out=[x for x in t if x not in l]; s.add(Or([v[t,x]==fresh(B,('g',l,x)) for x in out]))
    for e in E: s.add(c[e]<1,c[e]>-1)
    for t in T3:
        a,b,d=c[t[0],t[1]],c[t[0],t[2]],c[t[1],t[2]]
        if t in L: s.add([f<1 for f in (a+b+d,a-b-d,b-a-d,d-a-b)])
        else: s.add(Sum([If(v[t,i]==v[t,j],c[i,j],-c[i,j]) for i,j in itertools.combinations(t,2)])>1)
    return c
def case52(s,L,neg):
    v={e:Real('x%d%d'%e) for e in E}; g={e:Bool('s%d%d'%e) for e in E}; same=lambda e:(e[0] in neg)==(e[1] in neg)
    for e in E:
        if same(e): s.add(v[e]>0)
    for t in T3:
        N=[i for i in t if i in neg];Q=[i for i in t if i not in neg]
        if len(N) in (0,3):
            e=[ed(t[0],t[1]),ed(t[0],t[2]),ed(t[1],t[2])];x,y,z=[v[k] for k in e]
            odd=Xor(Xor(g[e[0]],g[e[1]]),g[e[2]]); tri=And(x<y+z,y<x+z,z<x+y);vio=Or(x>y+z,y>x+z,z>x+y)
            pos,ng=(And(Not(odd),tri),Or(odd,vio)) if not N else (Or(Not(odd),vio),And(odd,tri))
        else:
            pr,o=(Q,N[0]) if len(N)==1 else (N,Q[0]); p,q=pr;D=v[ed(p,q)];S=g[ed(p,q)];x,y=v[ed(p,o)],v[ed(q,o)]
            m,pl=x-y,x+y
            if len(N)==1: w=If(S,pl,m);pos=And(D>w,D>-w);ng=Or(D<w,D<-w)
            else: w=If(S,m,pl);pos=Or(D<w,D<-w);ng=And(D>w,D>-w)
        s.add(ng if t in L else pos)
    S=lambda a,b:Not(g[ed(a,b)]); X=lambda a,b:v[ed(a,b)]
    def cprime(e,i,j):
        ni,nj=i in neg,j in neg
        if not ni and not nj: return S(i,j)
        if ni and nj:
            pr=S(e,i)==S(e,j); return If(pr==S(i,j),S(i,j),If(X(i,j)>X(e,i)+X(e,j),S(i,j),pr))
        if ni: i,j=j,i
        t=S(e,j);w=If(t,X(i,e)+X(i,j),X(i,e)-X(i,j)); return If(t,w>0,w<0)
    B={}
    for e in neg:
        P=[tuple(x for x in l if x!=e) for l in L if e in l]; mate={x:p for p in P for x in p}
        sg={}
        for x,y in itertools.combinations([i for i in range(7) if i!=e],2):
            if tuple(sorted((e,x,y))) in L: continue
            hx=fresh(B,('h',e,mate[y],x)) if y in mate else fresh(B,('w',e,x,y,x))
            hy=fresh(B,('h',e,mate[x],y)) if x in mate else fresh(B,('w',e,x,y,y))
            s.add(cprime(e,x,y)==(hx!=hy)); sg[x,y]=(hx,hy)
        for p in P:
            for (x,y),(hx,hy) in sg.items():
                s.add(Or([h==fresh(B,('h',e,p,z)) for z,h in((x,hx),(y,hy)) if z not in p]))
    return v,g
def orbits():
    third={(a,b):c for l in FANO for a,b,c in itertools.permutations(l)}
    G=[p for p in itertools.permutations(range(7)) if all(tuple(sorted(p[i] for i in l)) in FANO for l in FANO)]
    assert len(G)==168; seen=set();R=[]
    for k in range(8):
        for N in itertools.combinations(range(7),k):
            if N not in seen: R.append(N);seen|={tuple(sorted(p[i] for i in N)) for p in G}
    return R
def control(T=40):
    """actual realizations of the dual of F7- must satisfy the constraints built from its 6 lines"""
    import numpy as np,slp,mat,collections
    L6=FANO[1:]; n,r,CH=mat.mats()['F7minusdual'];F,N=slp.setup(n,r,CH);rng=np.random.default_rng(5);cnt=collections.Counter();t0=time.time()
    while time.time()-t0<T:
        m,A=slp.slp(n,F,N,rng,sc=rng.choice([.3,.6,1,1.5]),it=25)
        if m<1e-4: cnt['no realization']+=1;continue
        w=np.linalg.eigvalsh(A);sig=(int((w>0).sum()),int((w<0).sum())); C=np.linalg.inv(A)
        d=np.sqrt(abs(np.diag(C)));C=C/np.outer(d,d);s=Solver();rv=lambda x:RealVal(repr(float(x)) if abs(x)>1e-12 else '0')
        rv=lambda x:RealVal('%.12f'%x)
        if sig==(6,1):
            c=case61(s,L6)
            for e in E: s.add(c[e]==rv(math.acos(C[e])/(math.pi/2)-1))
        elif sig==(5,2):
            neg={i for i in range(7) if C[i,i]<0};v,g=case52(s,L6,neg)
            for e in E:
                if (e[0] in neg)==(e[1] in neg): s.add(v[e]==rv(math.acosh(abs(C[e]))),g[e]==bool(C[e]<0))
                else: s.add(v[e]==rv(math.asinh(C[e])))
        else: cnt[sig]+=1;continue
        cnt[sig,str(s.check())]+=1
    print('control on F7- dual:',dict(cnt))
if __name__=='__main__':
    a=sys.argv[1];t=time.time()
    if a=='control': control()
    else:
        s=Solver()
        if a=='61': case61(s,FANO);nm='signature (6,1)'
        else: N=orbits()[int(sys.argv[2])];case52(s,FANO,set(N));nm='signature (5,2), C_ii<0 for i in %s'%(N,)
        print(nm,s.check(),'%.1fs'%(time.time()-t))
