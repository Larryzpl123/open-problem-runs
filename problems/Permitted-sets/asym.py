# nonsymmetric Fano: find integer A (diag Q) whose stable principal submatrices are exactly the independent sets of F7
import numpy as np,itertools
from fractions import Fraction as Fr
n=7;L=[tuple(sorted((i%7,(i+1)%7,(i+3)%7))) for i in range(7)];S3=np.array(list(itertools.combinations(range(7),3)));S4=np.array(list(itertools.combinations(range(7),4)))
sg3=np.array([-1. if tuple(s) in L else 1. for s in S3])
def det(M):
    M=[[Fr(int(x)) for x in r] for r in M];d=Fr(1);k=len(M)
    for a in range(k):
        p=next((i for i in range(a,k) if M[i][a]!=0),None)
        if p is None:return Fr(0)
        if p!=a:M[a],M[p]=M[p],M[a];d=-d
        d*=M[a][a]
        for i in range(a+1,k):
            f=M[i][a]/M[a][a]
            for j in range(a,k):M[i][j]-=f*M[a][j]
    return d
def stable(B,s):  # all eigenvalues in Re>0, exact Hurwitz test
    k=len(s);e=[Fr(1)]+[sum(det([[B[i][j] for j in t] for i in t]) for t in itertools.combinations(s,m)) for m in range(1,k+1)]
    if any(x<=0 for x in e): return False
    c=lambda i:e[i] if 0<=i<=k else 0
    H=[[c(2*(j+1)-(i+1)) for j in range(k)] for i in range(k)]
    def dd(M):
        M=[r[:] for r in M];d=Fr(1);m=len(M)
        for a in range(m):
            p=next((i for i in range(a,m) if M[i][a]!=0),None)
            if p is None:return Fr(0)
            if p!=a:M[a],M[p]=M[p],M[a];d=-d
            d*=M[a][a]
            for i in range(a+1,m):
                f=M[i][a]/M[a][a]
                for j in range(a,m):M[i][j]-=f*M[a][j]
        return d
    return all(dd([r[:m] for r in H[:m]])>0 for m in range(1,k+1))
def exact(B):
    Ls=set(L)
    for k in range(1,8):
        for s in itertools.combinations(range(7),k):
            want=k<=2 or(k==3 and s not in Ls)
            if stable(B,s)!=want:return False
    return True
def dets(A,S):
    sub=A[:,S[:,:,None],S[:,None,:]];d=np.linalg.det(sub);inv=np.linalg.inv(sub+1e-9*np.eye(S.shape[1]));return d,d[...,None,None]*np.swapaxes(inv,-1,-2)
if __name__=='__main__':
    rng=np.random.default_rng(0);b=256;P=np.array(list(itertools.combinations(range(7),2)))
    for R in range(20):
        A=rng.normal(size=(b,7,7))*.7;A[:,range(7),range(7)]=1;m=v=0*A
        for it in range(3000):
            G=0*A;ok=np.ones(b,bool)
            for S,s,mg in((S3,sg3,.06),(S4,-np.ones(35),.06),(P,np.ones(21),.06)):
                d,g=dets(A,S);l=s*d;h=np.clip(mg-l,0,1);ok&=(l>mg/2).all(1);np.add.at(G,(slice(None),S[:,:,None],S[:,None,:]),(h*s)[...,None,None]*g)
            for i in np.nonzero(ok)[0][:3]:
                for Q in(10,20,50,200,1000):
                    B=np.rint(A[i]*Q).astype(int)
                    if exact(B): print('asymmetric Fano, denominator',Q,B.tolist(),'max entry',abs(B).max()/Q);raise SystemExit
            m=.9*m+.1*G;v=.99*v+.01*G*G;A=A+.02*m/(np.sqrt(v)+1e-6);A[:,range(7),range(7)]=1;A=np.clip(A,-3,3)
        print('round',R,'ok',ok.sum(),flush=True)
