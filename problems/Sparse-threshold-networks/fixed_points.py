# max # fixed points of threshold networks (asymmetric weights allowed) with given graph; LTF for <=8 inputs <=> no 2-summability
import sys, itertools, math, subprocess, time
import networkx as nx
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
def val(G,lo=None,hi=None):
    """largest number of fixed points; returns (value, exact?)"""
    n=G.number_of_nodes(); nb=[sorted(G.neighbors(v)) for v in range(n)]
    N=1<<n; s=lambda x:x+1; top=N; t={}
    C=[]
    for v in range(n):
        for a in range(1<<len(nb[v])): top+=1; t[v,a]=top
        k=len(nb[v]); sums={}
        for a in range(1<<k):
            for b in range(a+1,1<<k):
                key=tuple(((a>>i)&1)+((b>>i)&1) for i in range(k)); sums.setdefault(key,[]).append((a,b))
        for L in sums.values():
            for (a,b),(c,d) in itertools.permutations(L,2):
                C.append([-t[v,a],-t[v,b],t[v,c],t[v,d]])
    for x in range(N):
        for v in range(n):
            a=sum(((x>>u)&1)<<i for i,u in enumerate(nb[v]))
            C.append([-s(x), t[v,a] if (x>>v)&1 else -t[v,a]])
    C.append([s(0)])
    tot=ITotalizer(lits=[-s(x) for x in range(N)],ubound=N,top_id=top)
    sat=Cadical153(bootstrap_with=C+tot.cnf.clauses)
    k=lo or 1
    # is k reachable? then climb
    best=0
    while True:
        if k>N: return best,k-1
        sat.add_clause([-tot.rhs[N-k]])
        if not sat.solve(): return best,k-1
        m=sat.get_model(); best=sum(m[x]>0 for x in range(N)); k=best+1
if __name__=='__main__':
    for n in range(2,6):
        t0=time.time(); print('K',n,val(nx.complete_graph(n)),math.comb(n,n//2),'%.1fs'%(time.time()-t0),flush=True)
    for n,d in ((4,3),(6,3),(8,3)):
        out=subprocess.run(['nauty-geng','-cq',f'-d{d}',f'-D{d}',str(n)],capture_output=True,text=True).stdout.split()
        for g in out:
            G=nx.from_graph6_bytes(g.encode()); t0=time.time()
            print(n,g,'tri',sum(nx.triangles(G).values())//3,val(G),'6^(n/4)=%.2f'%6**(n/4),'%.1fs'%(time.time()-t0),flush=True)
