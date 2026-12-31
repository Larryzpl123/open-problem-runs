"""Checks for Theorem 4(e) (one excitatory neuron, non-real pair with positive real part).
q = 1: exact rational arithmetic. q >= 2: mpmath with 2600 digits, so not an exact check."""
from fractions import Fraction as Fr
import sympy as sp

def exact_q1(m, s, o):
    s, o = Fr(s), Fr(o); lam = s*s + o*o; c = 2*m*s; t = (m-1)*s; be = 2*(s+o)
    while True:
        x, y = m*be - o, m*be + o; S = lam - 2*s*c - t*t + x*y; Q = t*S - c*lam; f = t/(2*x)
        if S > 0 and x*f < Q/S < y/f: break
        be *= 2
    B1 = (S*y/f - Q)/(y/f - x*f); B2 = S - B1; n = 2*m+1
    H = [[Fr(0)]*n for _ in range(n)]
    for i in range(m):
        H[0][1+i] = -B1/m; H[0][1+m+i] = -B2/f/m; H[1+i][0] = Fr(1); H[1+m+i][0] = f
        for j in range(m):
            H[1+i][1+j] = H[1+m+i][1+m+j] = -s*(i != j)
            H[1+i][1+m+j] = o*(i == j) - be; H[1+m+i][1+j] = -o*(i == j) - be
    assert all(H[i][i] == 0 for i in range(n))
    assert all((H[i][j] > 0) if j == 0 else (H[i][j] < 0) for i in range(n) for j in range(n) if i != j)
    M = sp.Matrix(n, n, lambda i, j: sp.Rational(H[i][j].numerator, H[i][j].denominator)); I = sp.eye(n)
    q = lambda v: sp.Rational(v.numerator, v.denominator)
    P = (M - q(s)*I)**2 + q(o)**2*I
    assert (M + q(c)*I)*P == sp.zeros(n, n) and (M + q(c)*I).rank() == n-1
    print("exact", (m, 1), "sigma", s, "omega", o, "ok")

for a in ((2,1,"1/10"), (2,1,5), (3,1,1), (5,1,20), (6,"3/10",2)): exact_q1(*a)

from mpmath import mp,mpf,matrix,eye,sqrt,lu_solve
import sys
mp.dps=2600
def Jmat(p1,p4,ep):
    # blocks A on {1,2}: [[-p1,x],[-y,p1]], B on {3,4}: [[p4,-x'],[y',-p4]]
    A=matrix([[-p1,1+p1*p1],[-1,p1]]);B=matrix([[p4,-1],[1+p4*p4,-p4]])
    # W A + B W=0, first column (-ep,-ep): W A e1=-p1 w1 - w2 = -B w1
    w1=matrix([-ep,-ep]);w2=B*w1-p1*w1;W=matrix([[w1[0],w2[0]],[w1[1],w2[1]]])
    # Y: need [A']Y-type: upper block V with A1 V+V B1=0 ; build by conjugation T=[I,Y;0,I], V=Y B-(A+Y W)Y
    # choose V first for lower-free case: V=YB-AY, second row (-ep,-ep); solve for Y linear
    M=mp.zeros(4,4);idx=[(0,0),(0,1),(1,0),(1,1)]
    # lower conj uses Z with Z A-B Z=W ; Z=-W A/2*... since W A=-B W : Z=-(W*A)/2 gives ZA-BZ = W/2+W/2
    Z=-(W*A)/2
    # V with A V+V B=0, second row (v,v): (AV)_2=-y V1+p V2 = -(V2 B) -> V1=(V2 B+p1 V2)/1
    v2=matrix([[-ep,-ep]]);v1=v2*B+p1*v2;V=matrix([[v1[0],v1[1]],[v2[0],v2[1]]]);Y=(A*V)/2
    J=mp.zeros(4,4)
    for i in range(2):
        for j in range(2):J[i,j]=A[i,j];J[2+i,2+j]=B[i,j]
    S=eye(4);T=eye(4)
    for i in range(2):
        for j in range(2):S[2+i,j]=Z[i,j];T[i,2+j]=Y[i,j]
    Si=2*eye(4)-S;Ti=2*eye(4)-T
    return T*S*J*Si*Ti
def base(m,q,sig,om,beta2=None):
    sig,om=mpf(sig),mpf(om);c=2*m*sig/q;assert c>2*sig and q>=2
    s=q-1;m1=m-1;b2=sig/10 if beta2 is None else beta2;D=c-2*sig
    big=max(1,c,om,1/sig,1/D,1/om,sig)
    o=mpf(10)**6*big**6*m*m;h2=(m1-1)*b2
    ep=mpf(10)**-3/big**3
    t=mpf(10)**-6/big**4/s;u=[t/(10**10*big**8*o**2)];b=[10**6*big**4*o**2/(t*u[0])]
    while len(u)<s:u.append(u[-1]*t/(100*big));b.append(b[-1]*10**4*big**2/t**2)
    k=[t/x for x in b];G=mpf(1);Rr=10**6*sum(x*y for x,y in zip(u,b))*big**8/ep*m*q*o
    xi=1/(Rr**2*max(b)*10**20*o**2)*min(u);mu=xi**2
    z=(1+xi/2)*mu+sum((1-x/2)*t for x in u)
    gU=1/(1+sum(x*y for x,y in zip(u,b)))**2;K44=o*gU-h2
    p1=sig/om;p4=sig/om
    for _ in range(12):
        J=Jmat(p1,p4,ep);p1+= (J[0,0]-(-z-sig)/om);p4+=(J[3,3]-(K44-sig)/om)
    for _ in range(1200):
        J=Jmat(p1,p4,ep);e1=J[0,0]-(-z-sig)/om;e4=J[3,3]-(K44-sig)/om;p1+=e1;p4+=e4
        if abs(e1)+abs(e4)<mpf(10)**-2550:break
    K0=sig*eye(4)+om*J
    for j in range(4):
        if j!=1:K0[1,j]*=Rr;K0[j,1]/=Rr
    M=K0[1,1];cB=c-o*gU
    B=(M+sum(x*(2*y+t)/2 for x,y in zip(u,b)))/xi-mu/2
    P=[[1+xi/2,-xi/2,xi-(mu+cB)/B,-o/B]]+[[1-x/2,x/2,-(x-kk),mpf(0)] for x,kk in zip(u,k)]
    h=[[mu,2*B+mu,B,B*gU]]+[[t,2*y+t,(c+y*x+t)/(x-kk),G] for x,y,kk in zip(u,b,k)]
    E=lambda i:[mpf(int(i==j)) for j in range(4)]
    X=[E(0),E(1)]+P+[E(3),E(2)]
    top=[[c*(a==j)+K0[a,j]+sum(pt[a]*hh[j] for pt,hh in zip(P,h)) for j in range(4)] for a in range(4)]
    Yy=[top[0],top[1]]+[[-w for w in hh] for hh in h]+[top[3],top[2]]
    n=len(X);H=matrix(n,n)
    for i in range(n):
        for j in range(n):H[i,j]=sum(a*bb for a,bb in zip(X[i],Yy[j]))-(c if i==j else 0)
    return H,b2,c
def full(m,q,sig,om):
    H,b2,c=base(m,q,sig,om);n0=H.rows;U=n0-2;T=n0-1;m1=m-1;sig=mpf(sig);b1=2*sig-b2;P=sig**2+mpf(om)**2-b1*b2
    x=-H[T,U];y=-H[U,T] # both positive; need x>(m1-1)|al|, y>P/|al|... 
    ok=x*y>m1*abs(P)*4 and x>0 and y>0
    al=sqrt(abs(P)*x/y) if P>0 else mpf(0)
    a12=-al;a21=P/al
    idx=list(range(n0-2))+[U]*m1+[T]*m1;N=len(idx);F=matrix(N,N);cp=[0]*(n0-2)+list(range(m1))*2
    for i in range(N):
        for j in range(N):
            I,Jj=idx[i],idx[j];v=H[I,Jj]
            if Jj>=n0-2:v=v/m1
            if I>=n0-2 and Jj>=n0-2:
                L={(T,T):b1,(U,U):b2,(T,U):-a12,(U,T):-a21}[(I,Jj)]
                v+=L*((1 if cp[i]==cp[j] else 0)-mpf(1)/m1)
            F[i,j]=v
    return H,F,c,ok
for a in ((3,2,1,1),(4,3,1,5),(5,2,1,"0.2"),(5,4,1,2),(6,5,"0.5",3)):
    H,F,c,ok=full(*a);n=F.rows;assert ok and n==2*a[0]+a[1]
    assert all((F[i,j]>0) if j==0 else (F[i,j]<0) for i in range(n) for j in range(n) if i!=j)
    dg=max(abs(F[i,i]) for i in range(n));s,o=mpf(a[2]),mpf(a[3]);Q=(F-s*eye(n))**2+o*o*eye(n);R=(F+c*eye(n))*Q
    res=max(abs(x) for x in R);assert dg<mpf(10)**-1000 and res<mpf(10)**-1000
    print("2600 digits",a[:2],"sigma",a[2],"omega",a[3],"diagonal",mp.nstr(dg,3),"residual",mp.nstr(res,3))
