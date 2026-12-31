"""Exact check of the edge cases of section 6 (6.1a, 6.1b, 6.2) for large random t."""
import random, sys
from fractions import Fraction as F
from math import gcd
from construct import *
half=F(1,2)
def finish(n,t,pool,ch):
    rows=[(r,k,0) for r,k in pool.m.items()]+[(r,1,1) for r in ch]
    assert sum(k*r[1]**2 for r,k,_ in rows)==1
    assert all(r[0]==t*r[1]+r[2] for r,k,_ in rows)
    assert all((lambda d:d&(d-1)==0)(r[1].denominator) for r,k,_ in rows)
    assert sum(k*(r[0]+c)**2 for r,k,c in rows)==n
    g=0
    for r,k,c in rows: g=gcd(g,r[0]+c)
    assert g and g&(g-1)==0
    m=sum(k*(r[0]+c)*r[1] for r,k,c in rows); return float(n-m*m)
def startA(t):
    o=odd(t); i2=t//o; big=(t-o,1-F(1,i2),F(0)); sm=(o,F(1,i2),F(0)); one=(1,F(0),F(1))
    st=St([(sm,2*i2-1)]); hp,_=refine(st,big,one,1); hm=(hp[0]-1,hp[1],hp[2]-1); st.take(hm,2); return st,hp,hm,sm
def two(st,H,rc,x1,x2,K,J):
    pool,pairs=supply(st,H,rc,2); pairs.sort(key=lambda p:p[0][0]); v=x1[0]; assert x2[0]==-v-1
    M=2**J; b1=(v+M//2)%M-M//2; k1=(v-b1)//M; b2=M*K-1-b1; big=pairs.pop(); sm=pairs.pop()
    B2=signed_weight(pool,big,b2); B1=signed_weight(pool,sm,b1)
    a,y=refine(pool,x1,B1,J); pool.add(y); b,y=refine(pool,x2,B2,J); pool.add(y)
    [pool.add(r) for p in pairs for r in p]; assert a[0]+b[0]==K-1; return pool,[a,b]
def outward(t,T,J,which):
    st,hp,hm,sm=startA(t); q=sm; assert t//2==q[0]
    st.take(q); left=[hp,hm] if which==1 else [hp]; H=left.pop(); [st.add(r) for r in left]
    pool,pairs=supply(st,H,None if H[0]%2==0 else q,2); pairs.sort(key=lambda p:p[0][0])
    Y=hm; J0=16; kap=(q[0]-Y[0])%2**J
    if kap:
        M=2**(J0+J); b=(Y[0]+2**J0*kap+M//2)%M-M//2; B=signed_weight(pool,pairs.pop(0),b)
        # b is prescribed modulo 2^(J0+J), kappa = (b-Y)/2^J0
        Y,y=refine(pool,Y,B,J0); pool.add(y)
    Y,y=refine(pool,Y,q,J); pool.add(y)
    R=steer(pool,pairs,Y,neg(hp),T,16,8,0); return pool,([R] if which==1 else [hm,R]),hm
random.seed(3); e=int(sys.argv[1]); worst={}
for _ in range(40):
    t=2*random.randrange(10**e,3*10**e); q=t//2; J=8
    K=random.randrange(-t//2**J//400,t//2**J//400)
    st,hp,hm,sm=startA(t); st.add(hp)
    if hm[0]%2==0: st2,H=st,hm
    else: st2,H=st,hm
    pool,ch=two(st2,H,None if H[0]%2==0 else sm,hm,neg(hp),K,J); d=finish(t*t+1+2*K,t,pool,ch); worst['6.1a']=max(worst.get('6.1a',0),d)
    a,b=(q,half,F(0)),(q+1,half,F(1)); H,R=(a,b) if q%2==0 else (b,a)
    pool,ch=two(St([(R,1)]),H,None,a,neg(b),K,J); d=finish((t+1)**2+1+2*K,t,pool,ch); worst['6.1b']=max(worst.get('6.1b',0),d)
    if q%2:
        for wh in (1,2):
            h=(q-1)//2; T=h+random.randrange(-h//600,h//600); pool,ch,hm=outward(t,T,6,wh)
            n=t*t+2+2*T if wh==1 else t*t+3+2*hm[0]+2*T
            d=finish(n,t,pool,ch); worst['6.2 A%d'%wh]=max(worst.get('6.2 A%d'%wh,0),d)
print(e,worst)
