"""p = 7: (1) L(7;i,j) = 0 for i+j = 16; (2) V = 0 in L(7;6,6).  See proof.md, Theorem 4.
usage: python3 p7.py STORE_DIR SEED      (about 11 minutes on 2 cores, about 0.8 GB of disk in STORE_DIR)"""
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import factorial
from engine import *
p=7
@lru_cache(None)
def E(seg):  # coefficient of x_1...x_r in prod_{i=1..p} exp(sum_l i^{e_l} x_l)
    r=len(seg); d=[Fr(0)]*(r+1); d[0]=Fr(1)
    for i in range(1,p+1):
        n=d[:]
        for a in range(r):
            m=1
            for b in range(a+1,r+1): m*=i**seg[b-1]; n[b]+=d[a]*Fr(m,factorial(b-a))
        d=n
    return d[r]
@lru_cache(None)
def C(e):  # coefficient of x_1...x_q in the logarithm of the same product
    q=len(e); dp=[Fr(int(b==0)) for b in range(q+1)]; tot=Fr(0)
    for j in range(1,q+1):
        dp=[sum((dp[a]*E(e[a:b]) for a in range(b) if dp[a]),Fr(0)) for b in range(q+1)]; tot+=Fr((-1)**(j-1),j)*dp[q]
    return tot
S=lambda m: sum(Fr(i)**m for i in range(1,p+1))
kappa=S(2*p-2)/S(p-1)
def modp(x):
    if x.denominator%p==0: raise ValueError('coefficient of V is not p-integral')
    return x.numerator*pow(x.denominator,-1,p)%p
def words(k,i,j):
    """words of k letters, bidegree (i,j), whose first letter is the chosen letter x of their content (first letter with multiplicity m != 0 mod p).
    A multihomogeneous Lie polynomial f equals (1/m) * sum over words w starting with x of f_w [w left-normed]."""
    let=[(a,b) for a in range(p-1) for b in range(p-1-a) if a<=i and b<=j]; out=[]; pre=[]
    def go(ri,rj,left):
        if left==0:
            if ri==0 and rj==0:
                c=Counter(pre); x=min(z for z in c if c[z]%p)
                if pre[0]==x: out.append((tuple(pre),pow(c[x],-1,p)))
            return
        for a,b in let:
            if a<=ri and b<=rj: pre.append((a,b)); go(ri-a,rj-b,left-1); pre.pop()
    go(i,j,k); return out
def evaluate(e,W,co,k,i,j):
    """rows of co (one coefficient per word of W) -> vectors in L(k;i,j)"""
    e.top=None; I=lambda n: np.eye(n,dtype=f32)
    # suffix recursion: collect, for every suffix, the combination of prefixes
    idx={}; rows=len(co); P2={}
    for t,(w,_) in enumerate(W): P2.setdefault(w[:3],[]).append(t)
    pv={}
    for w3 in P2:
        x=np.ones((1,1),f32); a,b=w3[0]
        for m,(s,t) in enumerate(w3[1:],1):
            x=e.ld(x,m,a,b,(s,t)) if x is not None else None; a+=s;b+=t
        pv[w3]=(x,a,b)
    acc={}
    for w3,l in P2.items():
        x,a,b=pv[w3]
        if x is None: continue
        for t in l:
            suf=W[t][0][3:]; q=acc.get(suf)
            if q is None: q=acc[suf]=[np.zeros((rows,x.shape[1]),f32),a,b]
            q[0]+=np.outer(co[:,t],x[0])
    m=3
    while m<k:
        nx={}
        for suf,(X,a,b) in acc.items():
            md(X,e.pf); s,t=suf[0]; Y=e.ld(X,m,a,b,(s,t))
            if Y is None: continue
            q=nx.get(suf[1:])
            if q is None: nx[suf[1:]]=[Y,a+s,b+t]
            else: q[0]+=Y
        acc=nx; m+=1
    R=acc[()][0]; md(R,e.pf); return R
if __name__=='__main__':
    e=Eng(p,16,sys.argv[1],seed=int(sys.argv[2]),nt=os.cpu_count())
    for k in range(2,8): e.level(k,16)
    for k in range(2,8): print(f"L({k};i,j) = 0 for all i+j = 16:",all(e.d(k,i,16-i)==0 for i in range(17)))
    tot=2; o=[]
    for w in range(1,9): tot+=sum(n for (k,i,j),n in e.dim.items() if k+i+j==w); o.append(tot)
    print('group orders 7^n for classes 1..8 predicted from the dimensions, n =',*o)
    W=words(7,6,6); fi=[pow(factorial(x),-1,p) for x in range(p)]; rg=np.random.default_rng(1); V=[];cont=[]
    for w,inv in W:
        s=tuple(x for x,_ in w); t=tuple(y for _,y in w); d=inv
        for x in s+t: d=d*fi[x]%p
        V.append(modp(C(tuple(a+b for a,b in w))-kappa*C(t))*d%p); cont.append(tuple(sorted(w)))
    ids={c:n for n,c in enumerate(sorted(set(cont)))}; cid=np.array([ids[c] for c in cont]); V=np.array(V,f32)
    rows=[V]+[V*rg.integers(0,p,len(ids))[cid]%p for _ in range(50)]+[V*(cid==rg.integers(0,len(ids))) for _ in range(50)]
    nz=evaluate(e,W,np.array(rows,f32),7,6,6).any(axis=1)
    print(f"L(7;6,6): dimension at most {e.d(7,6,6)}; V: {len(W)} words, {int((V!=0).sum())} nonzero coefficients, {len(ids)} letter contents")
    print("V = 0 in L(7;6,6):",not nz[0])
    print(f"controls: V with random weights on the letter contents nonzero {int(nz[1:51].sum())}/50, single letter contents nonzero {int(nz[51:].sum())}/50")
