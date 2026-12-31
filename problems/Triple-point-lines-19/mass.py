"""independent mass check of the classification: number of labelled PTS(11,13) with every point on >=1 block,
(a) from the class list by orbit-stabiliser, (b) by a vertex-elimination DP that never sees the list"""
import pickle,pynauty,itertools,math,time
from collections import Counter
P=[B for B,_ in pickle.load(open('classes.pkl','rb'))]
print(type(P[0]),len(P)); a=0; t=time.time(); certs=set()
for B in P:
    B=[tuple(b) for b in B]; assert len(B)==13 and len({x for b in B for x in b})==11 and len({p for b in B for p in itertools.combinations(sorted(b),2)})==39
    g=pynauty.Graph(24,adjacency_dict={11+i:list(b) for i,b in enumerate(B)},vertex_coloring=[set(range(11)),set(range(11,24))])
    au=pynauty.autgrp(g); o=round(au[1]*10**au[2]); assert math.factorial(11)%o==0; a+=math.factorial(11)//o; certs.add(pynauty.certificate(g))
print('a',a,len(certs),round(time.time()-t,1),flush=True)
def can(k,E,T):
    T=set(T); col=[c for c in (T,set(range(k))-T) if c]; adj={i:[] for i in range(k)}
    for x,y in E: adj[x].append(y)
    g=pynauty.Graph(k,adjacency_dict=adj,vertex_coloring=col); l=pynauty.canon_label(g); pos={v:i for i,v in enumerate(l)}
    return frozenset(tuple(sorted((pos[x],pos[y]))) for x,y in E),len(T)
def matchings(vs,E):
    if not vs: yield (); return
    v=vs[0]; yield from matchings(vs[1:],E)
    for u in vs[1:]:
        if (v,u) not in E:
            for m in matchings([x for x in vs[1:] if x!=u],E): yield ((v,u),)+m
S={(11,frozenset(),0,0):1}
# state: k points left, used edges among them, touched points = labels 0..T-1, blocks so far
for k in range(11,0,-1):
    N=Counter()
    for (_,E,T,b),w in S.items():
        v=k-1; nb=[u for u in range(k-1) if (u,v) not in E]; base={e for e in E if v not in e}
        for m in matchings(nb,E):
            if b+len(m)>13 or (not m and v>=T): continue
            tt={x for x in range(min(T,k-1))}|{x for e in m for x in e}
            E2,T2=can(k-1,base|set(m),tt) if k>1 else (frozenset(),0); N[(k-1,E2,T2,b+len(m))]+=w
    S=N; print(k-1,len(S),round(time.time()-t,1),flush=True)
print('b',sum(w for (k,E,T,b),w in S.items() if b==13))
