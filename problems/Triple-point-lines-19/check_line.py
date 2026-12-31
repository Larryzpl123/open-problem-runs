"""Independent second implementation, classes with one parameter: own coordinates in F_p[t], no factorisation, no resultants.
If nothing survives mod p, nothing survives in characteristic 0, unless p divides one of finitely many numbers.
python check_line.py 1000000007 0 1"""
import pickle,itertools,sys,time
from multiprocessing import Pool
from flint import nmod_poly
p=int(sys.argv[1]); P=lambda *c: nmod_poly(list(c),p); one,zero,T=P(1),P(0),P(0,1)
def X(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def D(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def prim(v):
    g=v[0].gcd(v[1]).gcd(v[2]); return [x//g for x in v] if g.degree()>0 else v
def strip(g,b):          # remove from g all roots of b
    while True:
        h=g.gcd(b)
        if h.degree()<=0: return g
        g=g//h
def job(a):
    i,(B,(np_,fr,st))=a; V=[None]*11
    for q,e in zip(fr,([one,zero,zero],[zero,one,zero],[zero,zero,one],[one,one,one])): V[q]=e
    cons=[]
    for q,bb in st:
        L=[X(V[x],V[y]) for x,y in bb]
        if len(L)==1: V[q]=[T*a+b for a,b in zip(V[bb[0][0]],V[bb[0][1]])]
        else:
            v=X(L[0],L[1])
            if all(c==0 for c in v): return i,'dead',0,0
            V[q]=prim(v); cons+=[D(l,V[q]) for l in L[2:]]
    S=set(map(tuple,B)); bad=one
    for x,y,z in itertools.combinations(range(11),3):
        if (x,y,z) not in S:
            d=D(X(V[x],V[y]),V[z])
            if d==0: return i,'dead',0,0
            bad=bad*(d//d.gcd(bad)) if d.degree()>0 else bad
    assert all(c==0 for c in cons)
    cov={q for b in B for q in itertools.combinations(b,2)}; E=[e for e in itertools.combinations(range(11),2) if e not in cov]
    C=[]
    for (m,e),(n,f) in itertools.combinations(enumerate(E),2):
        if set(e)&set(f): continue
        v=prim(X(X(V[e[0]],V[e[1]]),X(V[f[0]],V[f[1]])))
        if any(D(X(V[a],V[b]),v)==0 for a,b in itertools.combinations(range(11),2) if (a,b) not in (e,f)): continue
        C.append((m,n,set(e+f),v))
    memo={}; nodes=[0]*9; surv=0
    def rel(a,b,w):
        k=(a,b,w)
        if k not in memo:
            g=D(X(C[a][3],C[b][3]),V[w]); memo[k]=None if g==0 else strip(g,bad)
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
    L=[(i,x) for i,x in enumerate(pickle.load(open('classes.pkl','rb'))) if x[1] and x[1][0]==1]; L=L[int(sys.argv[2])::int(sys.argv[3])]
    from collections import Counter; c=Counter(); s=0; t0=time.time(); m=Counter()
    with Pool(2) as Q:
        for i,k,v,d in Q.imap_unordered(job,L):
            c[k]+=1; m[d]+=1
            if v: s+=1; print('SURV',i,v)
    print(len(L),dict(c),'survivors',s,'depth',dict(m),round(time.time()-t0,1))
