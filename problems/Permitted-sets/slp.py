import sys,numpy as np,itertools,time
from scipy.optimize import linprog
import mat
def setup(n,r,CH):
    C=set(CH);F=[s for s in itertools.combinations(range(n),r) if s not in C]
    N=list(CH)+[s for s in itertools.combinations(range(n),r+1) if not any(set(c)<=set(s) for c in CH)]
    return F,N
def slp(n,F,N,rng,A=None,it=150,sc=.5):
    E=list(itertools.combinations(range(n),2));I={e:i for i,e in enumerate(E)}
    if A is None: A=np.eye(n); 
    for e in E:
        if sc: A[e]=A[e[::-1]]=np.tanh(sc*rng.normal())
    G=[(np.array([s for s in S if len(s)==k]),sg) for S,sg in((F,1),(N,-1)) for k in sorted({len(s) for s in S})]
    def ev(A,grad):
        v=[];J=[]
        for S,sg in G:
            w,V=np.linalg.eigh(A[S[:,:,None],S[:,None,:]]);v.append(sg*w[:,0])
            if grad:
                u=np.zeros((len(S),n));np.put_along_axis(u,S,V[:,:,0],1);J.append(sg*2*np.stack([u[:,a]*u[:,b] for a,b in E],1))
        return np.concatenate(v),(np.concatenate(J) if grad else None)
    tr=.2;cur=ev(A,0)[0].min()
    for k in range(it):
        v,J=ev(A,1);act=v<cur+3*tr
        a=np.array([A[e] for e in E])
        R=linprog(np.r_[np.zeros(len(E)),-1],A_ub=np.c_[-J[act],np.ones(act.sum())],b_ub=v[act],bounds=[(max(-tr,-1.5-x),min(tr,1.5-x)) for x in a]+[(None,None)],method='highs')
        if R.status: break
        B=A.copy()
        for e,d in zip(E,R.x): B[e]+=d;B[e[::-1]]+=d
        nw=ev(B,0)[0].min()
        if nw>cur+1e-12: 
            if nw-cur>.3*(R.x[-1]-cur): tr=min(tr*1.7,.5)
            A,cur=B,nw
        else: tr*=.3
        if tr<1e-7 or R.x[-1]-cur<1e-9: break
    return cur,A
if __name__=='__main__':
    nm=sys.argv[1];T=float(sys.argv[2]);n,r,CH=mat.mats()[nm];F,N=setup(n,r,CH);rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
    t=time.time();res=[];k=0;best=(-9,None)
    while time.time()-t<T:
        c,A=slp(n,F,N,rng,sc=rng.choice([.3,.6,1,1.5]));w=np.linalg.eigvalsh(A);res.append((round(c,5),int((w>1e-6).sum()),int((w<-1e-6).sum())));k+=1
        if c>best[0]: best=(c,A)
        if c>1e-4: print(nm,'POSITIVE margin',c,'after',k,A.round(4).tolist());break
    import collections;print(nm,k,'starts; best',best[0],collections.Counter(sorted(res,reverse=True)[:200]).most_common(8),flush=True)
