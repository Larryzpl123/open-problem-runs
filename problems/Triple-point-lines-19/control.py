"""Control for missed solutions: compare the exact pair equations of random classes with brute force over the field with 1009 elements.
python control.py [seed]"""
import pickle,sys,itertools,time,random
import search as E
from collections import Counter
L=pickle.load(open('classes.pkl','rb')); p=1009
ids=[i for i in range(len(L)) if L[i][1]]; random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1); random.shuffle(ids); t0=time.time(); st=Counter()
ev=lambda g,x: sum(int(c)*pow(x[0],e[0],p)*pow(x[1],e[1],p) for e,c in g.terms())%p
cr=lambda a,b:((a[1]*b[2]-a[2]*b[1])%p,(a[2]*b[0]-a[0]*b[2])%p,(a[0]*b[1]-a[1]*b[0])%p); dt=lambda a,b:sum(x*y for x,y in zip(a,b))%p
for i in ids:
    if time.time()-t0>35: break
    B,pl=L[i]; r=E.setup(11,B,pl)
    if isinstance(r,str) or r[0]=='zerodim': st[str(r)[:7]]+=1; continue
    V,co,bad,np_=r; st['classes']+=1; BS=set(map(tuple,B))
    for f in co:
        S=E.Comp(B,V,f,bad,np_)
        if S.dim!=1: continue
        used=[any(d[k] for g in [x for v in V for x in v]+([f] if f is not None else []) for d in [E.degs(g)]) for k in (0,1)]
        pts=[(a,b) for a in (range(p) if used[0] else [0]) for b in (range(p) if used[1] else [0])]
        if f is not None:
            # points of the curve: solve by substituting (small p)
            out=[]
            for b in range(p):
                P=E.nmod_poly([0],p); o={}
                for e,c in f.terms(): o[e[0]]=(o.get(e[0],0)+int(c)*pow(b,e[1],p))%p
                P=E.nmod_poly([o.get(j,0) for j in range(max(o)+1)],p)
                if P==0: out+=[(a,b) for a in range(p)]
                else: out+=[(int(-g[0]/g[1]),b) for g,_ in P.factor()[1] if g.degree()==1]
            pts=out
        for x in random.sample(pts,min(len(pts),40)):
            W=[tuple(ev(c,x) for c in v) for v in V]
            if any(dt(cr(W[a],W[b]),W[c])==0 for a,b,c in itertools.combinations(range(11),3) if (a,b,c) not in BS): st['deg']+=1; continue
            assert all(dt(cr(W[a],W[b]),W[c])==0 for a,b,c in B); st['params']+=1
            ln=[cr(W[a],W[b]) for a,b in S.L]; idx={c[0]:j for j,c in enumerate(S.C)}
            C=[]
            for a,b in itertools.combinations(range(16),2):
                if set(S.L[a])&set(S.L[b]): continue
                v=cr(ln[a],ln[b])
                if any(dt(ln[k],v)==0 for k in range(16) if k not in(a,b)) or any(dt(cr(W[g],W[h]),v)==0 for g,h in itertools.combinations(range(11),2) if (g,h) not in(S.L[a],S.L[b])): continue
                C.append((1<<a|1<<b,v))
            for m,v in C:
                if m not in idx: st['MISSING_CAND']+=1
            C=random.sample(C,min(len(C),14))
            for (m,v),(m2,v2) in itertools.combinations(C,2):
                if m&m2: continue
                d=cr(v,v2)
                for w in range(11):
                    a,b=S.C[idx[m]],S.C[idx[m2]]
                    if (a[1]|b[1])>>w&1: continue
                    if dt(d,W[w])==0:
                        st['hits']+=1; R=S.con(idx[m],idx[m2],w)
                        if R is None: st['auto']+=1; continue
                        ok=False
                        for k in R:
                            ph=k if not isinstance(k,tuple) else None
                            pol=sum((c*E.s**e[0]*E.t**e[1] for e,c in (k if isinstance(k,tuple) else ())),E.ZERO)
                            if ev(pol,x)==0: ok=True
                        st['ok' if ok else 'MISSED']+=1
                        if not ok: print('MISSED',i,m,m2,w,x,list(R)[:2])
print(dict(st))
