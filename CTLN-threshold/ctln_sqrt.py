#!/usr/bin/env python3
"""Networks behind q*(n) >= c sqrt(n)  (see sqrt_lower_bound.pdf).

Builds the CTLN of the proof for given even m, rho^2 and K, and checks
  (ii) all roots of F have real part > -1/c       (Routh's criterion, exact),
  (i)  (I+cN)v=1 has a positive solution          (exact rationals),
  and, as an independent test of the algebra, that F agrees with walk counts
  obtained by multiplying the all-ones vector by the whole non-edge matrix N.
Then the ratio q=c-1 is attained by a network on n neurons.

Usage:  python3 ctln_sqrt.py            table of examples (about 1 minute)
        python3 ctln_sqrt.py --full     also writes out n x n matrices (needs numpy)
Everything except --full uses only the standard library and no floating point
for the checks.  Parameters are far smaller than those in the proof, so (i) and
(ii) are tested directly and not deduced from the proof's inequalities.
"""
import sys, time
from fractions import Fraction as Fr
from math import comb, floor, ceil
from collections import defaultdict
def luc(d,j):                      # number of j-matchings of cycle C_d ; coefficient of x^{d-2j} in Lucas L_d
    if j==0: return 1
    if 2*j>d or d==0: return 0
    return d*comb(d-j,j)//(d-j)
class Net:                         # one graded net; levels 1..I ; nominal G[1..I]
    def __init__(s,G,dl,qmin,name):
        s.G=G; I=len(G)-1; s.I=I; s.b=[0]*(I+1); s.E=[0]*(I+1); s.S=[0]*(I+1); s.name=name
        for l in range(1,I+1):
            g=G[l]
            if l>1:
                bb=0
                while 2**(bb+1)<=Fr(g)/qmin and (bb+1<=s.b[l-1] or 2**(bb+1-s.b[l-1])<=s.E[l-1]+1): bb+=1
                s.b[l]=bb
            q=Fr(g)/2**s.b[l]; s.E[l]=max(0,floor(q*(1-dl))-2); s.S[l]=ceil(q*(1+dl))-s.E[l]-2
        # nodes: ('n',l,t,copy,side) on nodes ; ('s',l,idx) switch ; ('r',l)
def build(m,rho2,K,dl=Fr(1,8),qmin=8,se=Fr(1),so=Fr(1)):
    h=m//2
    G=[1]+[rho2**l*luc(m,l) for l in range(1,h+1)]; O=[1]+[rho2**l*luc(m-1,l) for l in range(1,h)]
    ev,od=Net([se*g for g in G],dl,qmin,'e'),Net([so*g for g in O],dl,qmin,'o'); ev.G0=G; od.G0=O
    nodes=[];idx={}
    def new(key): idx[key]=len(nodes); nodes.append(key); return idx[key]
    par=[]                         # list of parent specs; on nodes fixed; switch: groups
    onp={}
    for N in (ev,od):
        for l in range(1,N.I+1):
            for side in 'XY':
                for t in range(N.b[l]): new((N.name,l,t,0,side))
                for c in range(N.E[l]+1): new((N.name,l,N.b[l],c,side))
            for c in range(N.S[l]): new((N.name,l,'s',c))
            if l>1: new((N.name,l,'r'))
    def group(N,l,t,side):         # parents (at level l) producing multiplicity 2^t
        if t<=N.b[l]: return [idx[(N.name,l,t,0,side)]]
        return [idx[(N.name,l,N.b[l],c,side)] for c in range(2**(t-N.b[l]))]
    def rgroup(N,l,t,side):        # disjoint groups for digits
        if t<N.b[l]: return [idx[(N.name,l,t,0,side)]]
        k=t-N.b[l]; return [idx[(N.name,l,N.b[l],c,side)] for c in range(2**k-1,2**(k+1)-1)]
    Qs=2**ev.b[2] if ev.I>1 else ev.E[1]+1
    return dict(m=m,rho2=rho2,K=K,ev=ev,od=od,nodes=nodes,idx=idx,group=group,rgroup=rgroup,Qs=Qs,h=h)
def wire(B,digits):
    """digits: dict (net,l)->(sigma,r) ; returns S,D (children lists), H"""
    n=len(B['nodes']); S=[[] for _ in range(n)]; D=[[] for _ in range(n)]; H=[]; idx=B['idx']; Qs=B['Qs']
    ev,od=B['ev'],B['od']; cnt=0
    for N in (ev,od):
        for l in range(1,N.I+1):
            sig,r=digits[(N.name,l)]
            on=[(k,s) for s in 'XY' for k in [(N.name,l,t,0,s) for t in range(N.b[l])]+[(N.name,l,N.b[l],c,s) for c in range(N.E[l]+1)]]
            sw=[(N.name,l,'s',c) for c in range(N.S[l])]
            if l==1:
                if N is ev:
                    for k,s in on:
                        if s=='X': H.append(idx[k])
                    for c,k in enumerate(sw):
                        if c<sig: H.append(idx[k])
                else:
                    cn={'X':0,'Y':0}; tot=0
                    def D_par(side,j): return idx[('e',1,0,j%Qs,side)]
                    j=0
                    for k,s in on:                      # mirrored index
                        D[D_par(s,k[3])].append(idx[k])
                    for c,k in enumerate(sw): D[D_par('X' if c<sig else 'Y',N.E[1]+1+c)].append(idx[k])
            else:
                for k,s in on:
                    for p in B['group'](N,l-1,k[2],s): S[p].append(idx[k])
                for c,k in enumerate(sw):
                    for p in B['group'](N,l-1,N.b[l],'X' if c<sig else 'Y'): S[p].append(idx[k])
                k=idx[(N.name,l,'r')]
                for t in range(N.b[l]):
                    for p in B['rgroup'](N,l-1,t,'X' if (r>>t)&1 else 'Y'): S[p].append(k)
    return S,D,H
def order(B): # process children first: odd net from last level, then even net from last level
    ks=B['nodes']; return sorted(range(len(ks)),key=lambda i:(ks[i][0]=='e',-ks[i][1]))
def walks(B,S,D):
    m=B['m']; nu=[None]*len(S)
    for v in order(B):
        a=[0]*(m+2); a[0]=1
        for c in S[v]:
            x=nu[c]
            for k in range(m):
                if x[k]: a[k+2]+=x[k]
        for c in D[v]:
            x=nu[c]
            for k in range(m+1):
                if x[k]: a[k+1]+=x[k]
        nu[v]=a
    return nu
def Wcoef(B,S,D,nu):
    # W=-E0+E0*sum (lam+s_v) phi_v ; returns dict j-> coefficient of lam^{-j}
    m=B['m']; s=[0]*len(S)
    for v in range(len(S)):
        for c in S[v]: s[c]+=1
    A=[0]*(m+3);C=[0]*(m+3)
    for v in range(len(S)):
        for k,x in enumerate(nu[v]):
            if x: A[k]+=x; C[k]+=s[v]*x
    w=defaultdict(int)
    for e in (0,1,2):
        w[-e]-=1
        for k in range(m+2):
            w[k+1-e]+=A[k]; w[k+2-e]+=C[k]
    return w
def solve(m,rho2,K,**kw):
    B=build(m,rho2,K,**kw); ev,od=B['ev'],B['od']; h=B['h']
    dg={(N.name,l):(0,0) for N in (ev,od) for l in range(1,N.I+1)}
    S,D,H=wire(B,dg); nu=walks(B,S,D); w=Wcoef(B,S,D,nu)
    NA=len(B['nodes']); NB=NA; n=1+K+NA+NB; K1=K+NB+1
    assert all(w[j]==0 for j in w if j>m-1), [j for j in w if w[j]]
    u=[Fr(0)]*(m+2)
    for j in range(m-1,0,-1): u[j]=(w[j]-u[j+1])/Fr(K1)
    T0=K1+w[0]-u[1]
    # x_i = al_i+be_i*a
    al=[Fr(0)]*(m+1);be=[Fr(0)]*(m+1)
    for i in range(m-2,-1,-1):
        t0,t1=(ev.G0[i//2+1],0) if i%2==0 else (0,od.G0[(i-1)//2+1])
        al[i]=(n*t0-al[i+1])/Fr(K1); be[i]=(n*t1-be[i+1])/Fr(K1)
    a=(T0+al[0])/(n-be[0]); x=[al[i]+be[i]*a for i in range(m)]
    f=[];worst=0
    for i in range(m-1):
        z=x[i]-u[i+1]; fi=floor(z+Fr(1,2)); eta=fi-z; f.append(fi)
        for p in range(0,(m-2-i)//2+1):
            if i+2*p<=m-2: x[i+2*p]+=eta*rho2**p*(luc(m-2-i,p) if p else 1)
    # digits
    for N,off in ((ev,0),(od,1)):
        for l in range(1,N.I+1):
            v=f[2*(l-1)+off]; b=N.b[l]; base=2**(b+1)-1+N.E[l]*2**b if l>1 or b else N.E[l]+1
            rem=v-base
            if l==1:
                if not 0<=rem<=N.S[l]: return dict(ok=False,why=(N.name,l,'window',v,base,N.S[l]),n=n,a=float(a),f=f)
                dg[(N.name,l)]=(rem,0)
            else:
                sig=min(rem>>b,N.S[l]); r=rem-(sig<<b)
                if rem<0 or r>=2**b: return dict(ok=False,why=(N.name,l,'window',v,base,N.S[l]),n=n,a=float(a),f=f)
                dg[(N.name,l)]=(sig,r)
    S,D,H=wire(B,dg); nu=walks(B,S,D); w2=Wcoef(B,S,D,nu)
    assert {j:v for j,v in w.items() if v}=={j:v for j,v in w2.items() if v}, 'core counts not digit-invariant'
    ff=[sum(nu[v][i] for v in H) for i in range(m-1)]; assert ff==f, 'hub counts mismatch'
    # F coefficients: lam^{1}, lam^0, lam^{-1-i}
    x=[f[i]+u[i+1] for i in range(m-1)]+[0]
    F=[Fr(n),T0+x[0]]+[K1*x[i]+x[i+1] for i in range(m-1)]
    assert all(c.denominator==1 for c in F); F=[int(c) for c in F]
    return dict(ok=True,n=n,K=K,NA=NA,a=float(a),F=F,B=B,S=S,D=D,H=H,nu=nu,m=m,core=NA+NB+1,Lcore=sum(map(len,S))+sum(map(len,D))+len(H))
def direct_T(R,J):   # T_j = 1^T N^j 1, multiplying by the whole matrix N (clones kept as one class)
    S,D,H,K=R['S'],R['D'],R['H'],R['K']; N=len(S); yh=1;yc=1;yA=[1]*N;yB=[1]*N;T=[R['n']]
    for _ in range(J):
        nh=sum(yA[v] for v in H); nc=yh
        nB=[yh+sum(yA[c] for c in S[v]) for v in range(N)]; nA=[yB[v]+sum(yA[c] for c in D[v]) for v in range(N)]
        yh,yc,yA,yB=nh,nc,nA,nB; T.append(yh+K*yc+sum(yA)+sum(yB))
    return T
def positivity(R,c):
    S,D,H=R['S'],R['D'],R['H']; g=[None]*len(S); GS=[0]*len(S)
    for v in order(R['B']):
        GS[v]=sum(g[k] for k in S[v]); g[v]=1+c*c*GS[v]-c*sum(g[k] for k in D[v])
    if min(g)<=0: return False,'g'
    GH=sum(g[v] for v in H); xx=(1-1/c+1/c**2)/(c*GH+1/c**2); a=(1-xx)/c; v0=(1-a)/c
    vB=[a-c*xx*t for t in GS]
    return (xx>0 and a>0 and v0>0 and min(vB)>0 and v0==1-c*xx*GH), (float(min(vB)*c),)

def adapt(m,rho2,K,its=12,**kw):
    se=so=Fr(1)
    for _ in range(its):
        R=solve(m,rho2,K,se=se,so=so,**kw)
        if R['ok']: R['se'],R['so']=float(se),float(so); return R
        f=R['f']; se=(se+Fr(f[0],rho2*m))/2; so=(so+Fr(f[1],rho2*(m-1)))/2
    return R

def routh_stable(co): # low->high, exact: all roots Re<0 ?
    a=[Fr(x) for x in co[::-1]]; 
    if a[0]<0: a=[-x for x in a]
    r0=a[0::2]; r1=a[1::2]
    while r1:
        if r1[0]<=0: return False
        f=r0[0]/r1[0]; n=[r0[i+1]-f*(r1[i+1] if i+1<len(r1) else 0) for i in range(len(r0)-1)]
        r0,r1=r1,n
        while r1 and r1[-1]==0 and len(r1)>len(r0): r1.pop()
        if not r1: break
    return True

def stable_at(F,c):  # exact: all roots of F have real part > -1/c
    a=[Fr(x) for x in F[::-1]]; s=1/Fr(c); n=len(a)
    for i in range(n):
        for j in range(n-2,i-1,-1): a[j]+=a[j+1]*(-s)
    return routh_stable([x*(-1)**i for i,x in enumerate(a)])
def independent_check(R):
    m=R['m']; J=m+6; T=direct_T(R,J); f=[sum(R['nu'][v][i] for v in R['H']) for i in range(m-1)]
    FF=[T[j]-sum(f[i]*T[j-3-i] for i in range(min(m-1,max(0,j-2)))) for j in range(J+1)]
    return FF==R['F']+[0]*(J+1-len(R['F']))
def best_q(R,step=Fr(1,20)):  # largest multiple of `step` below the first failure (bisection, exact tests)
    lo,hi=0,int(R['m']/step)
    while hi-lo>1:
        mid=(lo+hi)//2
        if stable_at(R['F'],1+mid*step): lo=mid
        else: hi=mid
    return lo*step
def full_matrix(R):
    import numpy as np
    S,D,H,K=R['S'],R['D'],R['H'],R['K']; A=len(S); n=1+K+2*A; N=np.zeros((n,n))
    for v in H: N[0,1+v]=1
    for v in range(A):
        N[1+v,1+A+v]=1; N[1+A+v,0]=1
        for x in D[v]: N[1+v,1+x]=1
        for x in S[v]: N[1+A+v,1+x]=1
    N[1+2*A:,0]=1; return N
def main():
    print("  m rho^2      K        n   core/m^2      q   q/sqrt(n)  stable positive walk-check")
    for m,rho2,C in ((8,3,60),(12,3,100),(20,3,300),(32,3,100),(48,3,100),(12,4,300),(20,4,300),(32,4,300),(48,4,300),(64,4,300)):
        R=adapt(m,rho2,C*m*m)
        if not R['ok']: print(m,rho2,C,'digits out of range',R['why']); continue
        q=best_q(R); c=q+1; n=R['n']
        print(f"{m:3d} {rho2:4d} {R['K']:8d} {n:8d} {R['core']/m/m:9.2f} {float(q):8.2f} {float(q)/n**.5:10.4f}  {stable_at(R['F'],c)!s:>6} {positivity(R,c)[0]!s:>8} {independent_check(R)!s:>8}",flush=True)
    if '--full' in sys.argv:
        import numpy as np
        for m,rho2,K in ((6,3,1200),(8,3,2600)):
            R=adapt(m,rho2,K,qmin=6); q=best_q(R,Fr(1,100)); N=full_matrix(R); n=len(N)
            for p in (float(q)-.03,float(q)+.04):
                e=2e-6; d=p*e/(1-e); W=np.where(N==1,-1-d,-1+e); np.fill_diagonal(W,0); A=np.eye(n)-W
                x=np.linalg.solve(A,np.ones(n))
                print(f"full matrix n={n}, exact threshold ~{float(q):.2f}, q={p:.2f}: min Re(eig)/eps={np.linalg.eigvals(A).real.min()/e:+.4f}, min x={x.min():.1e}")
if __name__=='__main__': main()
