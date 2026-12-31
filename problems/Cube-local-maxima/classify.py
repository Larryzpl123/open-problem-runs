#!/usr/bin/env python3
"""Is there a quadratic on {0,1}^n with T points that beat every other point within Hamming distance r?
  python3 classify.py n T r
Some facet contains k >= T/2 of the points. All realisable k-sets in the (n-1)-cube are classified up to
symmetry, and each class is extended by T-k points of the opposite facet, with exhaustive backtracking.
Realisable sets are confirmed with integer coefficients, refusals with an exact rational Farkas vector.
Needs numpy, scipy, pynauty."""
import itertools,sys,time,numpy as np
from fractions import Fraction
from math import lcm
from scipy.optimize import linprog
from pynauty import Graph,certificate
from multiprocessing import Pool
n0,T0,r0=map(int,sys.argv[1:4])
def setup(n):
    N=1<<n; FL=[sum(1<<i for i in c) for k in range(1,r0+1) for c in itertools.combinations(range(n),k)]
    mons=[1<<i for i in range(n)]+[(1<<i)|(1<<j) for i in range(n) for j in range(i)]
    chi=np.array([[1-2*(bin(S&x).count('1')&1) for S in mons] for x in range(N)],dtype=int)
    return N,FL,[np.array([chi[x]-chi[x^m] for m in FL]) for x in range(N)]
def nullvec(A):   # A: k x p integer rows; find rational y with y^T A=0, unique up to scale; exact elimination
    k,p=A.shape; M=[[Fraction(int(A[i,j])) for i in range(k)] for j in range(p)]
    piv=[];r=0
    for c in range(k):
        q=next((i for i in range(r,p) if M[i][c]!=0),None)
        if q is None: continue
        M[r],M[q]=M[q],M[r]; d=M[r][c]; M[r]=[v/d for v in M[r]]
        for i in range(p):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==p: break
    free=[c for c in range(k) if c not in piv]
    if len(free)!=1: return None
    y=[Fraction(0)]*k; y[free[0]]=Fraction(1)
    for i,c in enumerate(piv): y[c]=-M[i][free[0]]
    return y
stats={'inf':0,'cert':0}
def feasible(S,R):
    A=np.vstack([R[x] for x in S])
    q=linprog(np.zeros(A.shape[1]),A_ub=-A,b_ub=-np.ones(len(A)),bounds=(None,None),method='highs')
    if q.status==0:
        c=np.round(q.x*5040*4).astype(int)      # exact integer check of a rounded solution
        if (A@c>0).all(): return True
        c=np.round(q.x*10**7).astype(object)
        if all(sum(int(a)*int(b) for a,b in zip(row,c))>0 for row in A): return True
        raise RuntimeError('rounding')
    m=len(A)
    for t in range(20):
        w=np.random.random(m)
        f=linprog(w,A_eq=np.vstack([A.T,np.ones(m)]),b_eq=np.r_[np.zeros(A.shape[1]),1],bounds=(0,None),method='highs-ds')
        if f.status!=0: raise RuntimeError('status %d'%f.status)
        sup=np.nonzero(f.x>1e-9)[0]; y=nullvec(A[sup])
        if y is not None and all(v>0 for v in y): return False
    raise RuntimeError('no exact certificate')
def canon(S,n):
    # vertices: points, and for each coordinate two value-nodes joined by an edge
    s=len(S); adj={}
    for a,x in enumerate(S): adj[a]=[s+2*i+((x>>i)&1) for i in range(n)]
    for i in range(n): adj[s+2*i]=[s+2*i+1]
    return certificate(Graph(s+2*n,adjacency_dict=adj,vertex_coloring=[set(range(s)),set(range(s,s+2*n))]))
def ext(arg):
    S,n=arg; N,FL,R=G[n]; near=set(S)|{x^m for x in S for m in FL}
    out={}
    for x in range(N):
        if x in near: continue
        T=S+(x,); k=canon(T,n)
        if k in out: continue
        out[k]=T if feasible(T,R) else None
    return [(k,v) for k,v in out.items() if v]
G={n0-1:setup(n0-1),n0:setup(n0)}
def level(prev,n,pool):
    new={}
    for L in pool.imap_unordered(ext,[(S,n) for S in prev],chunksize=4):
        for k,T in L: new.setdefault(k,T)
    return list(new.values())
def finish(base):
    N,FL,R=G[n0]
    if not feasible(base,R): raise RuntimeError('a realisable set must stay realisable')
    d=lambda x,y: bin(x^y).count('1')
    cand=[x for x in range(N//2,N) if all(d(x,y)>r0 for y in base)]
    cand=[x for x in cand if feasible(base+(x,),R)]
    nodes=[0]
    def rec(S,C):
        nodes[0]+=1
        if len(S)>=T0: return S
        for i,x in enumerate(C):
            if len(S)+len(C)-i<T0: return None
            T=S+(x,); far=[y for y in C[i+1:] if d(x,y)>r0]; D=[]
            for k,y in enumerate(far):            # keep y only if T+y is still realisable
                if len(T)+len(D)+len(far)-k<T0: break
                if feasible(T+(y,),R): D.append(y)
            if len(T)+len(D)>=T0:
                r=rec(T,D)
                if r: return r
        return None
    r=rec(base,cand); return r,nodes[0]
if __name__=='__main__':
    t0=time.time(); found=None
    with Pool() as pool:
        cur=[(0,)]; s=1; todo=[]
        while cur:
            if 2*s>=T0: todo+=cur
            cur=level(cur,n0-1,pool); s+=1
            print('dimension',n0-1,'size',s,'classes',len(cur),flush=True)
        tot=0
        for r,k in pool.imap_unordered(finish,todo,chunksize=1):
            tot+=k
            if r: found=r; break
    print('n',n0,'r',r0,'T',T0,'| start classes',len(todo),'| nodes',tot,'|',('FOUND '+str(found)) if found else 'none exists','| %.0fs'%(time.time()-t0),flush=True)
