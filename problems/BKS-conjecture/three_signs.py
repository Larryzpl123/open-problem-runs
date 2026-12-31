# Usage: python3 three_signs.py 0.7
# Branch and bound for Proposition 3 of few_large_weights.md. Double precision with slack 1e-10. Needs numpy and scipy.
# interval branch and bound: k=3 signs + Gaussian.  values B>=C>=|D|, A=B+C+D (units of r).
import numpy as np,sys
from scipy.special import erf
g0=np.sqrt(2/np.pi); astar=float(sys.argv[1]); INF=7.; E=1e-10
F=lambda u: np.where(u>=INF,1.,erf(np.minimum(u,INF)/2**.5))
def Gr(lo,hi): # range of G on [lo,hi]
    m=np.where((lo<=0)&(hi>=0),0,np.minimum(abs(lo),abs(hi))); M=np.maximum(abs(lo),abs(hi))
    return np.where(M>=INF,0,g0*np.exp(-M*M/2)), g0*np.exp(-m*m/2)
def sq(lo,hi): return np.where((lo<=0)&(hi>=0),0,np.minimum(lo*lo,hi*hi))
# D in [-INF,INF]; INF as endpoint means infinity
lo=np.array([[0.,0.,-INF]]); hi=np.array([[INF]*3]); lo[0]=[0,0,-INF]
tot=0; mn=9
for depth in range(80):
    # discard empty
    k=(hi[:,0]>=lo[:,1])&(hi[:,1]>=lo[:,2])&(hi[:,1]>=-hi[:,2])
    # a1=(B+C)/2 <= astar covered by lemma
    k&=(hi[:,0]+hi[:,1]>=2*astar)
    lo,hi=lo[k],hi[k]
    if len(lo)==0: break
    tot+=len(lo)
    Al=np.maximum(lo.sum(1),lo[:,0]); Ah=np.where((hi>=INF).any(1),INF,np.minimum(hi.sum(1),INF))
    # C+D>=0 so A>=B
    fl=np.stack([F(Al),F(lo[:,0]),F(lo[:,1]),np.sign(lo[:,2])*F(abs(lo[:,2]))],1)-E
    fh=np.stack([F(Ah),F(hi[:,0]),F(hi[:,1]),np.sign(hi[:,2])*F(abs(hi[:,2]))],1)+E
    G=[Gr(Al,Ah)]+[Gr(lo[:,i],hi[:,i]) for i in range(3)]
    gl=sum(g[0] for g in G)-E
    # c1=(A+B+C-D)/4, c2=(A+B-C+D)/4, c3=(A-B+C+D)/4
    S=np.array([[1,1,1,-1],[1,1,-1,1],[1,-1,1,1]])
    W=np.maximum(gl,0)**2/16
    for s in S:
        W=W+sq(np.where(s>0,fl,-fh).sum(1)/4,np.where(s>0,fh,-fl).sum(1)/4)
    bad=W<=2/np.pi+1e-6
    lo,hi=lo[bad],hi[bad]
    if len(lo)==0: break
    # split widest in F-scale
    sF=lambda u: np.sign(u)*F(abs(u))
    w=sF(hi)-sF(lo)+.02*(hi-lo); j=w.argmax(1); i=np.arange(len(lo)); mid=(lo[i,j]+hi[i,j])/2
    hi1=hi.copy(); hi1[i,j]=mid; lo2=lo.copy(); lo2[i,j]=mid
    lo=np.concatenate([lo,lo2]); hi=np.concatenate([hi1,hi])
    if len(lo)>4e6: print('too many',depth,len(lo),lo[:3],hi[:3]); break
print('depth',depth,'boxes',tot,'left',len(lo))
