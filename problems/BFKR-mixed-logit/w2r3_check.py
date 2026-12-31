"""Finite computation behind Theorem 11: W_{2^r+3} is irreducible over Q for every r >= 3.

Step A (enumeration). If W_n = F*G with deg G = e in {1,2,3}, G irreducible, then y = 1/s over the roots of G
are totally real algebraic integers >= 4 (W_n(0) = 1, real roots s in (0,1/4]), with v_q(y) <= 2/(q-1)
for every prime q (Theorem 4(a)). Hence N = prod y is 2^a 3^b 5^c 7^d with a <= 2e, b <= e, c <= e/2, d <= e/3,
and y_i = 4 + u_i with u_i >= 0. We list every monic integer y-polynomial of degree e with these properties.
Step B (exclusion). For each irreducible candidate G~ we find a prime p and a root y0 of G~ mod p such that
W_{2^r+3}(1/y0) != 0 mod p for all r outside {1, 2}. P_n = D^n x with D = x(1-x)d/dx, and D is
F_p[x^p]-linear, so D is a p x p matrix M over F_p[X], X = x^p. We evaluate at theta, a root of
t^2 - t + 1/y0, and follow A_r = M^(2^r) until A_r repeats, which gives every r.
"""
import numpy as np
from fractions import Fraction as F
import sympy as sp
from sympy import primerange

def v(a,p):
    if a==0: return 10**6
    c=0
    while a%p==0: a//=p; c+=1
    return c
def rootvals(coefs,p):
    pts=[(i,v(c,p)) for i,c in enumerate(coefs) if c!=0]
    h=[]
    for q in pts:
        while len(h)>=2 and (h[-1][1]-h[-2][1])*(q[0]-h[-2][0])>=(q[1]-h[-2][1])*(h[-1][0]-h[-2][0]): h.pop()
        h.append(q)
    out=[]
    for i in range(len(h)-1):
        out+=[F(h[i][1]-h[i+1][1],h[i+1][0]-h[i][0])]*(h[i+1][0]-h[i][0])
    return out
def okq(c):
    return all(max(rootvals(c,q))<=b for q,b in ((2,F(2)),(3,F(1)),(5,F(1,2)),(7,F(1,3))))

def candidates():
    out=[[-4,1],[-6,1],[-12,1]]   # e=1: y in {4,6,12}
    for e in (2,3):
        Ns=sorted({2**a*3**b*5**c*7**d for a in range(2*e+1) for b in range(e+1)
                   for c in range(e//2+1) for d in range(e//3+1)})
        for N in [N for N in Ns if N>=4**e]:
            R=N-4**e
            if e==2:
                for Tp in range(R//4+1):
                    T=Tp+8
                    if T*T-4*N>=0 and okq([N,-T,1]): out.append([N,-T,1])
            else:
                for Tp in range(R//16+1):
                    T=Tp+12; rem=R-16*Tp
                    S=np.arange(rem//4+1,dtype=np.int64)+8*T-48
                    A,B,C=-T,S,-N
                    disc=18*A*B*C-4*A**3*C+A*A*B*B-4*B**3-27*C*C
                    for s_ in S[disc>=0]:
                        c=[-N,int(s_),-T,1]
                        if okq(c): out.append(c)
    y=sp.symbols('y')
    return [c for c in out if sp.Poly(sum(ci*y**i for i,ci in enumerate(c)),y).is_irreducible]

def rmul(a,b,s0,p): return ((a[0]*b[0]-s0*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0]+a[1]*b[1])%p)
def zero_rs(p,y0):
    s0=pow(y0,-1,p)
    tp=[(1,0)]
    for _ in range(p): tp.append(rmul(tp[-1],(0,1),s0,p))
    X=tp[p]
    M0=np.zeros((p,p),dtype=np.int64); M1=np.zeros((p,p),dtype=np.int64)
    for i in range(p):
        M0[i,i]=i%p
        if i+1<p: M0[i+1,i]=(-i)%p
        else: M0[0,i]=(-i*X[0])%p; M1[0,i]=(-i*X[1])%p
    def mm(A,B):
        return ((A[0]@B[0]-s0*(A[1]@B[1]))%p, (A[0]@B[1]+A[1]@B[0]+A[1]@B[1])%p)
    M=(M0,M1); M3=mm(mm(M,M),M); A=M; seen={}; zs=[]; r=0
    while True:
        key=(A[0].tobytes(),A[1].tobytes())
        if key in seen: return zs, seen[key], r
        seen[key]=r
        B=mm(A,M3); val=(0,0)
        for i in range(p):
            t=rmul((int(B[0][i,1]),int(B[1][i,1])),tp[i],s0,p); val=((val[0]+t[0])%p,(val[1]+t[1])%p)
        if val==(0,0): zs.append(r)
        A=mm(A,A); r+=1

if __name__=='__main__':
    C=candidates(); print('irreducible candidates:',len(C))
    bad=[]
    for c in C:
        if c==[-4,1]: print(c,'s=1/4: W_n(1/4) != 0 for odd n (t=-1 is not a root of A_n)'); continue
        if c==[-12,1]: print(c,'s=1/12: w=2/3 has v_2(w)=1, not a w-unit root (Prop 8); also handled below'); 
        y=sp.symbols('y'); disc=sp.discriminant(sum(ci*y**i for i,ci in enumerate(c)),y) if len(c)>2 else 1
        hit=None
        for p in primerange(7,200):
            if disc%p==0: continue
            for y0 in range(1,p):
                if sum(ci*pow(y0,i,p) for i,ci in enumerate(c))%p or (4*pow(y0,-1,p))%p==1: continue
                zs,st,en=zero_rs(p,y0)
                if all(z in (1,2) and z<st for z in zs): hit=(p,y0,zs,st,en); break  # a zero inside the cycle would repeat
            if hit: break
        if hit: print(c,'excluded for r not in {1,2}: p=%d y0=%d zeros at r=%s (all before the cycle), cycle [%d,%d)'%hit)
        else: bad.append(c); print(c,'NOT EXCLUDED')
    print('unexcluded:',bad)
