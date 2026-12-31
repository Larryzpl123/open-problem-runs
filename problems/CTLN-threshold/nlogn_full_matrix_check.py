"""Builds the full 0/1 matrix N of nlogn_bound.md (e = 0) for small k and checks it in floating point.
Usage: python3 nlogn_full_matrix_check.py 9      (n = 5136, under a minute; k = 10 takes a few minutes). Needs numpy."""
import numpy as np, sys
def build(k,H):
    M=2**(k+1); l=M//H; assert l*H==M and l>=2
    idx={}; n=M
    for i in range(k):
        for tr in (0,1):
            for cp in (0,1):
                for j in range(M>>(i+1)): idx[i,tr,cp,j]=n; n+=1
    p0=list(range(n,n+16)); n+=16; p1=list(range(n,n+8)); n+=8
    N=np.zeros((n,n))
    for v in range(M):
        for i in range(k):
            for tr in (0,1):
                j=((v+tr)%M)>>(i+1)
                for cp in (0,1): N[idx[i,tr,cp,j],v]=1; N[v,idx[i,tr,cp,j^1]]=1
        for x in range(0,M,l): N[v,x+1 if x==v else x]=1
        N[v,p0[:2]]=1
    b=[[a for (i2,*_),a in idx.items() if i2==i] for i in range(k)]
    for i in range(k): N[np.ix_(b[i],p1)]=1
    for p in p0: N[p,b[0][:M//4]]=1
    for p in p1:
        N[p,:M]=1; N[p,b[0][:M//4+2]]=1
        for i in range(1,k): N[p,b[i][:2]]=1
    assert np.diag(N).sum()==0
    return N
if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    M = 2**(k+1); H = 1
    while 2*H <= 8*(k-1): H *= 2
    N = build(k, H); n = len(N); l = M//H; t = 3*M/(64*(k-1))
    assert set(np.unique(N)) <= {0., 1.} and n == 5*M+16
    x = np.linalg.solve(N+np.eye(n)/t, np.ones(n))
    A = N-N.mean(0); A -= A.mean(1, keepdims=True)      # N compressed to the sum-zero space (plus one eigenvalue 0)
    e = np.linalg.eigvals(A).real.min()
    print('n', n, 't', t, 'min x', x.min(), 'lowest Re', e, 'bound from the proof of Part 1', -2*2**.5*((1+2**.5)**(2/(2*l-1))-1), '-1/t', -1/t)
    print('positive:', x.min() > 0, ' stable:', e > -1/t)
