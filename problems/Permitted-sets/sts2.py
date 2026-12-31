# CEGAR with small trades (reweighted LP) and optional invariance under a subgroup
import sys,time,itertools,random
from sts import *
def orbit_group(gen,n):
    G={tuple(range(n))};fr=list(G)
    while fr:
        nf=[]
        for g in fr:
            for h in gen:
                k=tuple(h[g[i]] for i in range(n))
                if k not in G: G.add(k);nf.append(k)
        fr=nf
    return G
def run2(name,n,L,H=None,tl=1e9,seed=1,maxbal=False,quiet=False):
    P=Prob(n,L);t0=time.time();G=autos(n,L) if n<=19 else [list(range(n))]
    if H: G=[g for g in G if all(tuple(g[h[g.index(i)]] for i in range(n)) in H for h in H)]
    s=Solver('cadical153');nE=len(P.E);ev=lambda e:e+1;tv=lambda j:nE+1+j;TI={t:j for j,t in enumerate(P.T)}
    for i in range(1,n): s.add_clause([-ev(P.E[0,i])])
    for l in P.le:
        a,b,c=map(ev,l)
        for c0 in ([-a,b,c],[a,-b,c],[a,b,-c],[-a,-b,-c]): s.add_clause(c0)
    for j,t in enumerate(P.te):
        a,b,c=map(ev,t);u=tv(j)
        for x,y,z in itertools.product((0,1),repeat=3):
            s.add_clause([-a if x else a,-b if y else b,-c if z else c,u if (x+y+z)%2==0 else -u])
    if H:
        for h in H:
            for j,t in enumerate(P.T):
                k=TI[tuple(sorted(h[v] for v in t))]
                if k>j: s.add_clause([-tv(j),tv(k)]);s.add_clause([tv(j),-tv(k)])
    if maxbal:
        for l in L:
            for x in range(n):
                if x in l: continue
                J=[tv(TI[tuple(sorted((x,)+p))]) for p in itertools.combinations(l,2)]
                for a,b in itertools.combinations(J,2): s.add_clause([-a,-b])
    seen=set();certs=[];it=0;rng=np.random.default_rng(seed);sz=[]
    while s.solve():
        it+=1;m=s.get_model();bal=np.array([m[tv(j)-1]>0 for j in range(len(P.T))])
        got=0
        for rep in range(3):
            w=rng.random(len(P.T))+.2; best=None
            for k in range(8):
                x=P.trade(bal,w)
                if x is None: break
                if best is None or len(x)<len(best): best=x
                v=np.array(P.h.getSolution().col_value); w=1/(v+0.003)*(1+.3*rng.random(len(v))); w/=w.max()
            if best is None:
                print(name,'FEASIBLE?',it,'nbal',bal.sum()); return 'SAT',[int(m[e]>0) for e in range(nE)]
            if P.exact(best) is None: continue
            got=1;key=frozenset(best.tolist());sz.append(len(key))
            if key in seen: continue
            certs.append(key)
            for g in G:
                k2=frozenset(TI[tuple(sorted(g[v] for v in P.T[j]))] for j in key)
                if k2 not in seen: seen.add(k2);s.add_clause([-tv(j) for j in k2])
        if not got: print('no exact cert, abort');return 'ERR',None
        if it%100==0 and not quiet: print(name,it,'clauses',len(seen),'mean size',np.mean(sz[-100:]),'t',round(time.time()-t0),flush=True)
        if time.time()-t0>tl: print(name,'timeout',it);return 'TO',None
    print(name,'UNSAT it',it,'orbits',len(certs),'clauses',len(seen),'t',round(time.time()-t0,1),flush=True);return 'UNSAT',certs
if __name__=='__main__':
    nm=sys.argv[1];tl=float(sys.argv[2]);mode=sys.argv[3] if len(sys.argv)>3 else ''
    n,L=globals()[nm]()
    if mode=='max': run2(nm+' max',n,L,maxbal=True,tl=tl)
    elif mode=='sub':
        A=autos(n,L);done=set()
        for g in A:
            H=frozenset(orbit_group([g],n))
            if len(H)<2 or H in done: continue
            for a in A:
                ai=[a.index(i) for i in range(n)]; done.add(frozenset(tuple(a[h[ai[i]]] for i in range(n)) for h in H))
            run2(f'{nm} inv order {len(H)}',n,L,H=H,tl=tl)
    else: run2(nm,n,L,tl=tl)
