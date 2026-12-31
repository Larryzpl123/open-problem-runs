# numeric search (batched) for symmetric realization of a matroid given minimal nonfaces and facets; exact integer check
import numpy as np, itertools, sys
from fractions import Fraction
def pd(B,s):
    M=[[Fraction(int(B[i][j])) for j in s] for i in s];k=len(s)
    for a in range(k):
        if M[a][a]<=0: return False
        for i in range(a+1,k):
            f=M[i][a]/M[a][a]
            for j in range(a,k): M[i][j]-=f*M[a][j]
    return True
def mats():
    d={}
    F=[(i%7,(i+1)%7,(i+3)%7) for i in range(7)]
    d['F7']=(7,3,[tuple(sorted(l)) for l in F]); d['F7minus']=(7,3,d['F7'][2][1:])
    co=[tuple(x for x in range(7) if x not in l) for l in F]
    d['F7dual']=(7,4,co); d['F7minusdual']=(7,4,co[1:])
    d['AG32']=(8,4,[s for s in itertools.combinations(range(8),4) if s[0]^s[1]^s[2]^s[3]==0])
    A=d['AG32'][2]; d['AG32relaxed']=(8,4,A[1:])
    d['Vamos']=(8,4,[(0,1,2,3),(0,1,4,5),(0,1,6,7),(2,3,4,5),(2,3,6,7)])
    # P8 ternary: [I | A]; compute rank over F3 ; T8 ternary: [I | J-I]
    def tern(cols):
        def det3(M):
            r=round(np.linalg.det(np.array(M,float))); return r%3
        n=len(cols);return [s for s in itertools.combinations(range(n),4) if det3([cols[i] for i in s])==0]
    I=[list(r) for r in np.eye(4,dtype=int)]
    d['P8']=(8,4,tern(I+[[0,1,1,2],[1,0,1,1],[1,1,0,1],[2,1,1,0]]))
    d['T8']=(8,4,tern(I+[[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]]))
    # MacLane 8_3 = AG(2,3) minus a point; Pappus/nonPappus/nonDesargues
    pts=[(a,b) for a in range(3) for b in range(3)][1:]
    d['MacLane']=(8,3,[s for s in itertools.combinations(range(8),3) if all(sum(pts[i][k] for i in s)%3==0 for k in(0,1))])
    pap=[(0,1,2),(3,4,5),(0,4,6),(1,3,6),(0,5,7),(2,3,7),(1,5,8),(2,4,8),(6,7,8)]
    d['nonPappus']=(9,3,[tuple(sorted(l)) for l in pap[:-1]]); d['Pappus']=(9,3,pap)
    return d
def search(n,r,CH,batch=256,its=4000,rounds=6,seed=0,sym=True):
    CHs=set(CH); F=[s for s in itertools.combinations(range(n),r) if s not in CHs]
    N=[s for s in CH]+[s for s in itertools.combinations(range(n),r+1) if not any(set(c)<=set(s) for c in CH)]
    rng=np.random.default_rng(seed); g=[]
    byl={}
    for s in F: byl.setdefault((len(s),1),[]).append(s)
    for s in N: byl.setdefault((len(s),-1),[]).append(s)
    bestv=-9
    for R in range(rounds):
        A=rng.normal(size=(batch,n,n))*.5; A=(A+A.transpose(0,2,1))/2; A[:,range(n),range(n)]=1
        m=np.zeros_like(A);v=np.zeros_like(A);d=.01
        for it in range(its):
            G=np.zeros_like(A);marg=np.full(batch,9.)
            for (k,sg),S in byl.items():
                S=np.array(S); sub=A[:,S[:,:,None],S[:,None,:]]
                w,V=np.linalg.eigh(sub); l=sg*w[...,0]; marg=np.minimum(marg,l.min(1))
                h=np.maximum(0,d-l); vv=V[...,0]; g=sg*h[...,None,None]*vv[...,:,None]*vv[...,None,:]
                np.add.at(G,(slice(None),S[:,:,None],S[:,None,:]),g)
            ok=np.nonzero(marg>d/3)[0]; bestv=max(bestv,marg.max())
            for b in ok[:5]:
                for Q in (20,60,200,1000,5000):
                    B=np.rint(A[b]*Q).astype(int)
                    if all(pd(B,s) for s in F) and not any(pd(B,s) for s in N): return Q,B
            m=.9*m+.1*G; v=.99*v+.01*G*G; A+=.02/(1+it*3/its)*m/(np.sqrt(v)+1e-7*0+1e-6)
            A[:,range(n),range(n)]=1
    return None,bestv
if __name__=='__main__':
    D=mats()
    for k in (sys.argv[1:] or D):
        n,r,CH=D[k]; q,B=search(n,r,CH); print(k,'n',n,'rank',r,'#dep',len(CH),'->',('REALIZED /%d'%q) if q else 'not found, best margin %.5f'%B,flush=True)
        if q: print(B.tolist())
