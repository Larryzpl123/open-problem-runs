"""Independent second implementation, classes whose realization space is a curve f(s,t)=0: random linear change of coordinates
mod a 61-bit prime, then every condition is replaced by its norm (resultant with f), a polynomial in t.
python check_curve.py 0 1"""
import pickle,itertools,sys,time,random
from multiprocessing import Pool
from flint import nmod_poly,nmod_mpoly_ctx,Ordering
import search as M
p=2305843009213693951; R=nmod_mpoly_ctx.get(('s','t'),p,Ordering.lex); rs,rt=R.gens(); random.seed(5); c1,c2=random.randrange(2,p),random.randrange(2,p)
Sx,Tx=rs,rt+c1*rs     # old s = new s, old t = new t + c1*new s
def X(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def D(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def conv(x):
    o=R.constant(0)
    for e,c in x.terms(): o+=R.constant(int(c)%p)*Sx**e[0]*Tx**e[1]
    return o
def strip(g,b):
    while True:
        h=g.gcd(b)
        if h.degree()<=0: return g
        g=g//h
def job(a):
    i,(B,pl)=a; r=M.setup(11,B,pl)
    if isinstance(r,str) or not r[1]: return [(i,'dead/empty',0,0)]
    out=[]
    for f in r[1]:
        if f is None: out.append((i,'surface',0,0)); continue
        F=conv(f); V=[[conv(x) for x in v] for v in r[0]]
        def norm(g):
            q=F.resultant(g,'s') if g.degrees()[0]>0 else g
            o=[0]*(max([e[1] for e,_ in q.terms()] or [0])+1)
            for e,c in q.terms(): o[e[1]]=int(c)
            return nmod_poly(o,p)
        out.append(rat(i,B,V,F,norm))
    return out
one=nmod_poly([1],p); zero=0
def prim(v): return v
def rat(i,B,V,F,norm):
    S=set(map(tuple,B)); bad=one
    for x,y,z in itertools.combinations(range(11),3):
        if (x,y,z) not in S:
            d=norm(D(X(V[x],V[y]),V[z])%F)
            if d==0: return i,'dead',0,0
            bad=bad*(d//d.gcd(bad)) if d.degree()>0 else bad
    cov={q for b in B for q in itertools.combinations(b,2)}; E=[e for e in itertools.combinations(range(11),2) if e not in cov]
    C=[]
    for (m,e),(n,f) in itertools.combinations(enumerate(E),2):
        if set(e)&set(f): continue
        v=prim(X(X(V[e[0]],V[e[1]]),X(V[f[0]],V[f[1]])))
        if any(D(X(V[a],V[b]),v)%F==0 for a,b in itertools.combinations(range(11),2) if (a,b) not in (e,f)): continue
        C.append((m,n,set(e+f),v))
    memo={}; nodes=[0]*9; surv=0
    def rel(a,b,w):
        k=(a,b,w)
        if k not in memo:
            g=D(X(C[a][3],C[b][3]),V[w])%F; memo[k]=None if g==0 else strip(norm(g),bad)
        return memo[k]
    # order: always cover the smallest uncovered edge (a different branching from the main program)
    def go(ch,g,used,us):
        nonlocal surv
        nodes[len(ch)]+=1
        if len(ch)==8: surv+=1; return
        e=next(x for x in range(16) if x not in used)
        for c in range(len(C)):
            if C[c][0]!=e or C[c][1] in used: continue
            def lab(j,g,mine,new):
                if j==len(ch): go(ch+[c],g,used|{C[c][0],C[c][1]},new+[mine]); return
                for w in range(11):
                    if w in C[c][2] or w in mine or w in us[j]: continue
                    r=rel(ch[j],c,w); h=g if r is None else (r if g is None else g.gcd(r))
                    if h is not None and h.degree()<=0: continue
                    lab(j+1,h,mine|{w},new+[us[j]|{w}])
            lab(0,g,C[c][2],[])
    go([],None,frozenset(),[]); return i,'curve',surv,max(k for k in range(9) if nodes[k])
if __name__=='__main__':
    L=[(i,x) for i,x in enumerate(pickle.load(open('classes.pkl','rb'))) if x[1] and x[1][0]==2]; L=L[int(sys.argv[1])::int(sys.argv[2])]
    from collections import Counter; c=Counter(); s=0; t0=time.time(); m=Counter()
    with Pool(2) as Q:
        for i,k,v,d in itertools.chain.from_iterable(Q.imap_unordered(job,L)):
            c[k]+=1; m[d]+=1
            if v: s+=1; print('SURV',i,v)
    print(len(L),dict(c),'survivors',s,'depth',dict(m),round(time.time()-t0,1))
