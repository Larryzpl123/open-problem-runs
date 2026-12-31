"""Builds, for a given large n, the weights and the eigenvector coordinates used in the proof,
following the proof step by step, and checks everything with exact integers.

State: signed coordinates are kept as nonnegative triples (value, u, d) with multiplicities;
value = t*u + d where u is the coordinate of the perfect unit vector and d the coordinate of
the refined integer offset.  Rows are Fractions."""
import sys, random
from fractions import Fraction as F
from math import isqrt, gcd
from collections import Counter

ZERO=(0,F(0),F(0))
def neg(r): return (-r[0],-r[1],-r[2])
def norm(r):
    for x in r:
        if x>0: return r
        if x<0: return neg(r)
    return r
class St:
    def __init__(s,rows): s.m=Counter(); [s.add(r,k) for r,k in rows]
    def add(s,r,k=1):
        if k: s.m[norm(r)]+=k
    def take(s,r,k=1):
        r=norm(r)
        if r==ZERO: return
        assert s.m[r]>=k,("missing",r); s.m[r]-=k
        if s.m[r]==0: del s.m[r]
def refine(st,a,b,j):
    """(a,b) -> (a-c, b+c, c x (2^(j+1)-2)), c=(a-b)/2^j; a,b already taken out of st.
    Returns the two rows; the copies of c go to st."""
    assert (a[0]-b[0])%2**j==0 and a[0]!=b[0]
    c=((a[0]-b[0])>>j,(a[1]-b[1])/2**j,(a[2]-b[2])/2**j)
    st.add(c,2**(j+1)-2)
    return tuple(x-y for x,y in zip(a,c)),tuple(x+y for x,y in zip(b,c))
def halve(st,a):           # even a -> 4 copies of a/2, added to st
    x,y=refine(st,a,ZERO,1); st.add(x); st.add(y)
def to_odd(st,r,k=1):      # splits k copies of r down to its odd part, returns that row
    while r[0]%2==0:
        st.take(r,k); h=tuple(F(x)/2 if i else x//2 for i,x in enumerate(r)); st.add(h,4*k); r=h; k*=4
    return r
def odd(x): return x>>((x&-x).bit_length()-1)

def all_ones_pool(rows,need,t):
    """Tries the smallest partner first, then random partners."""
    for seed in range(20):
        st=ones_attempt(rows,need,random.Random(seed) if seed else None)
        if st: return st
    raise RuntimeError("no ones")
def ones_attempt(rows,need,rng):
    """From rows (list of (row,mult), odd gcd 1) refine to value 1, on classes.
    Values only matter; to keep the state small we stop as soon as `need` ones exist."""
    st=St(rows); 
    for _ in range(3000):
        ones=sum(k for r,k in st.m.items() if r[0]==1)
        if ones>=need: return st
        r=min((r for r in st.m if r[0]>1),key=lambda r:r[0]); k=st.m[r]
        if r[0]%2==0: st.take(r,k); st.add((r[0]//2,r[1]/2,r[2]/2),4*k); continue
        others=[x for x in st.m if x[0]%2 and x[0]!=r[0]]
        if not others:
            e=min((x for x in st.m if x[0]%2==0 and x[0]>0),key=lambda x:x[0]); k=st.m[e]; st.take(e,k); st.add((e[0]//2,e[1]/2,e[2]/2),4*k); continue
        b=rng.choice(others) if rng and rng.random()<.5 else min(others,key=lambda x:(gcd(x[0],r[0])>1,x[0])); lim=st.m[b]; k=min(k,lim if lim<3 else lim//2 if b[0]==1 else lim-1)
        k=max(1,k); a=r; st.take(a,k); st.take(b,k)
        if a[0]<b[0]: a,b=b,a
        st.add(tuple((x+y)/2 if i else (x+y)//2 for i,(x,y) in enumerate(zip(a,b))),2*k)
        st.add(tuple((x-y)/2 if i else (x-y)//2 for i,(x,y) in enumerate(zip(a,b))),2*k)
    return None
def take_one(st):
    r=next(r for r in st.m if r[0]==1); st.take(r); return r
def weight(st,Q,a):
    """Wang, Lemma 4.1: Q=[row,row] two coordinates of the same value q (taken out of st), and ones in st.
    Returns a row of value a, 0<=a<=q/2 (taken out)."""
    q=Q[0][0]; assert Q[0][0]==Q[1][0] and 0<=a<=q/2
    if a==0: return ZERO
    if a==1: [st.add(r) for r in Q]; return take_one(st)
    keep,sp=Q
    if q%2==0: x,y=refine(st,sp,ZERO,1); c=(q//2,sp[1]/2,sp[2]/2); st.take(c,2); us=[x,y]; vs=[c,c]
    else:
        one=take_one(st); x,y=refine(st,sp,one,1); c=((q-1)//2,(sp[1]-one[1])/2,(sp[2]-one[2])/2); st.take(c,2); vs=[x,y]; us=[c,c]
    pool=[ZERO,us[0],keep]; c=min(pool,key=lambda r:abs(2*a-r[0])); b=abs(2*a-c[0])
    for r in (us[0],keep):
        if r is not c: st.add(r)
    st.add(us[1])
    B=weight(st,vs,b) if b else ZERO
    if not b: [st.add(r) for r in vs]
    if c==ZERO or c[0]==0: 
        x,y=refine(st,B,ZERO,1); st.add(y); return x
    if b==0:
        x,y=refine(st,c,ZERO,1); st.add(y); return x
    if B[0]==c[0]:
        assert c[0]==a; st.add(B); return c
    x,y=refine(st,c,B,1)
    if x[0]==a: st.add(y); return x
    cc=tuple((p-r)/2 if i else (p-r)//2 for i,(p,r) in enumerate(zip(c,B))); cc=norm(cc); assert cc[0]==a,(a,cc)
    st.take(cc); st.add(x); st.add(y); return cc
def signed_weight(st,Q,a):
    return weight(st,Q,a) if a>=0 else neg(weight(st,Q,-a))

def supply(st,H,rclass,levels):
    """H: row taken out of st, rclass: None if H even, otherwise an odd row of st with 2 copies.
    Returns (pool state with many ones, list of equal pairs)."""
    if H[0]%2==0:
        a=(H[0]//2,H[1]/2,H[2]/2); rest=[(a,2)]
    else:
        r=rclass; st.take(r); x,y=refine(st,H,r,1); a=x; b=tuple((p-q)/2 if i else (p-q)//2 for i,(p,q) in enumerate(zip(H,r))); assert x==y; rest=[]
    rows=list(st.m.items()); st.m.clear()
    pool=all_ones_pool(rows+rest,(4**(levels+1)+2)*(2*a[0].bit_length()+10),None)
    A=[a,a]
    for _ in range(levels):
        B=[]
        for r in A:
            if r[0]%2==0: B+= [(r[0]//2,r[1]/2,r[2]/2)]*4
            else:
                one=take_one(pool); p=tuple((x+y)/2 if i else (x+y)//2 for i,(x,y) in enumerate(zip(r,one))); m=tuple((x-y)/2 if i else (x-y)//2 for i,(x,y) in enumerate(zip(r,one))); B+=[p,p,m,m]
        A=B
    return pool,[(A[2*i],A[2*i+1]) for i in range(len(A)//2)]

def steer(pool,pairs,Y,Z,T,J,Jf,L):
    """Moves Y (or Z) to the exact value T by refinements."""
    if T in (Y[0],Z[0]):
        if T==Z[0]: Y,Z=Z,Y
        pool.add(Z); [pool.add(r) for p in pairs for r in p]; return Y
    if abs(T-Y[0])>abs(T-Z[0]): Y,Z=Z,Y
    pairs=sorted(pairs,key=lambda p:p[0][0]); big=pairs.pop()
    def move(P,b,J):     # P -> P-(P-b)/2^J
        x,y=refine(pool,P,b,J); pool.add(y); return x
    for step in range(200):
        aim=T+F(Y[0],2**Jf)           # after the last correction the value should be T
        if abs(aim-Y[0])*2**Jf*4<=big[0][0]: break
        x=2*F(aim-Y[0])/(Z[0]-Y[0])   # want gap factor 1-x
        if x<=0: break
        k=1
        while F(1,2**k)>x: k+=1
        j=k+1
        kap=(Z[0]-Y[0])%2**j
        if kap:
            b=Y[0]+2**J*kap; M=2**(J+j); b=(b+M//2)%M-M//2
            Q=pairs.pop(); 
            Y=move(Y,signed_weight(pool,Q,b),J)
        Y,Z=refine(pool,Y,Z,j)
    kap=T-Y[0]
    if kap:
        b=Y[0]+2**Jf*kap; assert abs(b)<=big[0][0]//2,("final",b/big[0][0])
        Y=move(Y,signed_weight(pool,big,b),Jf)
    else: [pool.add(r) for r in big]
    pool.add(Z); [pool.add(r) for p in pairs for r in p]; assert Y[0]==T; return Y

def build(n,J=16,Jf=8,L=0,levels=2):
    half=F(1,2)
    def odd_split(t):  # vector (t-o, o x N)
        o=odd(t); u=F(o,t); return o,(t-o,1-u,F(0)),(o,u,F(0)),(4*t-o*1)//o
    def tmplA(t,n):
        o=odd(t); i2=t//o  # t=i2*o
        big=(t-o,1-F(1,i2),F(0)); sm=(o,F(1,i2),F(0)); N=2*i2-1; one=(1,F(0),F(1))
        st=St([(sm,N)]); x,y=refine(st,big,one,1); Hp=x; Hm=tuple((p-q)/2 if i else (p-q)//2 for i,(p,q) in enumerate(zip(big,one))); st.take(Hm,2)
        base=t*t+1; cnt={'p':2,'m':2}; ch=[]
        if (n-t*t)%2==0: T=(n-base-1)//2; Y,Z=neg(Hp),Hm; left=[Hp,Hm]
        else:
            if n>=base: X=Hm; left=[Hp]
            else: X=neg(Hp); left=[Hm]
            T=(n-base-2)//2-X[0]; Y,Z=neg(Hp),Hm; ch=[X]
        H=left.pop(0); [st.add(r) for r in left]
        return st,H,(None if H[0]%2==0 else sm),Y,Z,T,ch,base,1
    t=2*((isqrt(n)+1)//2)
    best=None
    for t in (t-2,t,t+2):
        q=t//2; o=odd(t)
        if (n-t)%2==1:
            if abs(n-t*t-1)<=2*(t-o) and abs(n-t*t-1)<=t: best=('A',)+tmplA(t,n)+(t,)
            elif t*t+t+1<=n<=t*t+3*t+3:
                a,b=(q,half,F(0)),(q+1,half,F(1)); T=(n-(t*t+2*t+2)-1)//2
                H,R=(a,b) if q%2==0 else (b,a)
                best=('B',St([(R,1)]),H,None,neg(b),a,T,[],t*t+2*t+2,2,t)
        else:
            if abs(n-t*t-1)<=t-o: best=('A',)+tmplA(t,n)+(t,)
            else:
                for e in (1,-1):
                    base=t*t+e*t+1; T=(n-base-1)//2; a=(q,half,F(0)); A=(q+e,half,F(e))
                    if q%2:
                        h=((q+e)//2,F(1,4),F(e,2)); Y,Z=(neg(h),a) if e==1 else (h,neg(a))
                        if min(Y[0],Z[0])<=T<=max(Y[0],Z[0]) :
                            st=St([(h,3),(a,1)]); r=to_odd(st,h,1); best=('C',st,a,r,Y,Z,T,[],base,1,t)
                    else:
                        st=St([(a,1)]); r=to_odd(st,a,1); s=1 if (q+e-r[0])%4==0 else -1; st.take(r); rr=r if s==1 else neg(r)
                        Y0,y=refine(st,A,rr,2); st.add(y); Y,Z=(neg(Y0),a) if e==1 else (Y0,neg(a))
                        if min(Y[0],Z[0])<=T<=max(Y[0],Z[0]): best=('D',st,a,None,Y,Z,T,[],base,1,t)
        if best: break
    assert best,n
    name,st,H,rc,Y,Z,T,ch,base,k0,t=best
    assert min(Y[0],Z[0])<=T<=max(Y[0],Z[0])
    if T not in (Y[0],Z[0]) and min(abs(T-Y[0]),abs(T-Z[0]))*100<abs(Z[0]-Y[0]): return None   # near an end: section 6, edges.py
    pool,pairs=supply(st,H,rc,levels)
    R=steer(pool,pairs,Y,Z,T,J,Jf,L)
    rows=[(r,k,0) for r,k in pool.m.items()]+[(R,1,1)]+[(r,1,1) for r in ch]
    # exact checks
    assert sum(k*r[1]**2 for r,k,_ in rows)==1, "unit vector"
    assert all(r[0]==t*r[1]+r[2] for r,k,_ in rows)
    den=1
    for r,k,_ in rows:
        dd=r[1].denominator; assert dd&(dd-1)==0
    assert sum(k*(r[0]+c)**2 for r,k,c in rows)==n
    g=0
    for r,k,c in rows: g=gcd(g,r[0]+c)
    assert g and g&(g-1)==0
    m=sum(k*(r[0]+c)*r[1] for r,k,c in rows)
    return name,n-m*m,(m-t)
def loss_ok(n,d2):  # sqrt n (sqrt n - m) with m^2=n-d2, float is enough for display
    m=float(n-d2)**.5; s=float(n)**.5; return s*float(d2)/(s+m)
if __name__=="__main__":
    e=int(sys.argv[1]); cnt=int(sys.argv[2]); random.seed(1); w={}; near=0
    for _ in range(cnt):
        n=random.randrange(10**e,2*10**e) 
        res=build(n)
        if res is None: near+=1; continue
        name,d2,rho=res; key=(name,n%2); w.setdefault(key,[]).append((float(d2),float(rho)))
    for k,v in sorted(w.items()): print(k,len(v),"max d2",max(v))
    print("near an end of a range, left to edges.py:",near)
