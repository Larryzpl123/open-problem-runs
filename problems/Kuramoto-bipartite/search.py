"""Branch and bound for the middle region of proof.md (section 4b).
usage: python search.py t0 t1 [seconds per block and pass]     (repeat until "unfinished 0"; needs numpy, highspy and ./check.so)

A box is a range of (A, Re B, Im B, Re R, Im R).  For each box a linear program looks for 17 multipliers v such that Phi > 0 on the whole box:
  v[0:2], v[2:4], v[4:6]  moments A, B, R          v[6:11], v[11:15]  force balance of x (1, cos x, sin x, cos 2x, sin 2x) and of y (cos y, ..., sin 2y)
  v[15:17] = c            |Sigma|^2/2 >= Re(Sigma conj c) - |c|^2/2
The program is solved through its dual by column generation.  A box is accepted only if checkleaf (check.cpp) certifies it."""
import os;os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,sys,time,itertools,ctypes,pickle
from multiprocessing import Pool
import highspy
HERE=os.path.dirname(os.path.abspath(__file__));LIB=ctypes.CDLL(HERE+'/check.so');INF=highspy.kHighsInf
SPLIT=np.array([1.5,1.5,1.5,.7,.7]);BD=60;N=22;CK=np.linspace(-1.2,1.2,49);K=len(CK)

# ---- region -------------------------------------------------------------------------------------------------------------------------
_ph=np.linspace(0,np.pi/2,100001);_s=np.sin(_ph)**2;_ks=np.linspace(.6,1.3,71);_r=np.linspace(0,1,4001)
_tau=np.array([(np.sin(2*_ph)*(k-.5+_s)-_s*(3-2*_s)).max() for k in _ks])+3e-8          # second derivative < 40
_env=(_ks[:,None]*_r-_tau[:,None]).max(0)
def rstar(t):
    """r in [rstar,1) is excluded by section 3 when max(|A|,|B|) <= t"""
    F=(_env-_r*_r)/2-t*(1-_r);return _r[(F<=1e-6)&(_r<.999)].max()+.001
_RS=np.array([rstar(t) for t in np.linspace(0,.26,261)])
def cut(lo,hi):
    m=lambda i:0 if lo[i]<=0<=hi[i] else min(abs(lo[i]),abs(hi[i]))
    return np.hypot(m(1),m(2))>hi[0] or np.hypot(m(3),m(4))>=_RS[int(np.ceil(hi[0]*1000-1e-9))]
def blocks(t0,t1):
    RM=rstar(t1);w=np.array([t1-t0,t1/4,t1/4,RM/4,RM/4])
    for i,(a,b,c,d) in enumerate(itertools.product(range(8),range(4),range(8),range(8))):
        lo=np.array([t0,-t1+a*w[1],b*w[2],-RM+c*w[3],-RM+d*w[4]]);yield i,lo,lo+w
def halves(lo,hi):
    k=int(np.argmax((hi-lo)*SPLIT));m=(lo[k]+hi[k])/2;h=hi.copy();h[k]=m;l=lo.copy();l[k]=m;return (lo,h),(l,hi)
def certified(lo,hi,v):
    r=np.r_[lo,hi,v].astype(float);return bool(LIB.checkleaf(r.ctypes.data_as(ctypes.POINTER(ctypes.c_double))))

# ---- the two trigonometric polynomials ------------------------------------------------------------------------------------------------
def feats(X,Y):
    e=np.exp(1j*X);f=np.exp(1j*Y);c=np.cos(X-Y);h=(e*e-f*f)/2;z=(e*e+f*f)/2;o=np.ones_like(X)
    m=np.array([e.real,e.imag,f.real,f.imag,h.real,h.imag]+[0*o]*9+[-z.real,-z.imag])
    F=np.array([o,e.real,e.imag,(e*e).real,(e*e).imag]);G=np.array([f.real,f.imag,(f*f).real,(f*f).imag])
    return m,F,G,.25*(1-c)*(2+c),np.sin(X-Y),e,f
def values(v,FT,W):
    """bound at the points, for coupled and for unpaired mass, at every vertex W: arrays (points, 8)"""
    m,F,G,k,s,e,f=FT;fx=v[6:11]@F;gy=v[11:15]@G;l=v@m;t=np.array([-4*f.imag*gy,4*e.imag*fx,-4*e.real*fx]).T@W
    return (k-l-s*(fx+gy))[:,None]+t,(.5-l)[:,None]+t
def lprows(X,Y,typ,W):
    m,F,G,k,s,e,f=feats(X,Y);M=[];rh=[]
    for a,b,c in W.T:
        tx=4*(e*(b-1j*c)).imag;ty=-4*a*f.imag;sp=np.where(typ==0,s,0);q=m.copy();q[6:11]=F*(sp-tx);q[11:15]=G*(sp-ty)
        q[:4]-=np.array([a,0,b,c])[:,None];M.append(q);rh.append(np.where(typ==0,k,.5)+a*b)
    M=np.hstack(M).T;n=len(M);return np.hstack([M,np.ones((n,2)),-np.ones((n,2)),np.ones((n,1))]),np.concatenate(rh)
def grid(n):
    t=2*np.pi*np.arange(n)/n;return [a.ravel() for a in np.meshgrid(t,t,indexing='ij')]
X0,Y0=grid(60);F0=feats(X0,Y0);SX,SY=grid(12);SA,SB=[z.ravel() for z in np.meshgrid(np.linspace(-1,1,5),np.linspace(-1,1,5))];_b={}
def band(t):
    k=round(np.log(t)*4)
    if k not in _b:
        M,D=np.meshgrid(2*np.pi*np.arange(120)/120,np.exp(k/4)*np.linspace(-8,8,97),indexing='ij');_b[k]=(M,D,feats((M+D/2).ravel(),(M-D/2).ravel()))
    return _b[k]
def lowest(v,W,lo,hi):
    """smallest certified slack (estimate) and the refined local minima, used as new columns"""
    Rm=sum(min(v[4+i]*x-.5*x*x for x in(lo[3+i],hi[3+i])) for i in(0,1))-(v[15]**2+v[16]**2)/2
    need=-(v[0]*W[0]+v[2]*W[1]+v[3]*W[2]+W[0]*W[1]+Rm);P=[]
    def refine(X,Y,typ,hm,hd):
        m=(X+Y)/2;d=X-Y
        for _ in range(5):
            M=m[:,None]+hm*SA;D=d[:,None]+hd*SB;val=(values(v,feats((M+D/2).ravel(),(M-D/2).ravel()),W)[typ]-need).min(1).reshape(M.shape)
            j=val.argmin(1);k=np.arange(len(m));m=M[k,j];d=D[k,j];hm/=2.5;hd/=2.5
        P.append((m+d/2,m-d/2,np.full(len(m),float(typ)),val.min(1)))
    A0=values(v,F0,W)
    for typ in(0,1):
        a=(A0[typ]-need).min(1).reshape(60,60);lm=np.ones_like(a,bool)
        for ax in(0,1):
            for s in(1,-1):lm&=a<=np.roll(a,s,ax)
        i=np.flatnonzero(lm.ravel());i=i[np.argsort(a.ravel()[i])[:8]];refine(X0[i],Y0[i],typ,np.pi/30,np.pi/30)
    if lo[0]<.16:
        M,D,FT=band(lo[0]);a=(values(v,FT,W)[0]-need).min(1).reshape(M.shape);lm=(a<=np.roll(a,1,0))&(a<=np.roll(a,-1,0))
        lm[:,1:]&=a[:,1:]<=a[:,:-1];lm[:,:-1]&=a[:,:-1]<=a[:,1:]
        i=np.flatnonzero(lm.ravel());i=i[np.argsort(a.ravel()[i])[:16]];refine((M+D/2).ravel()[i],(M-D/2).ravel()[i],0,np.pi/60,D[0,1]-D[0,0])
    X,Y,T,V=map(np.concatenate,zip(*P));return V.min(),X,Y,T

# ---- linear program: maximise the slack over all points and all 8 vertices ----------------------------------------------------------------
class LP:
    def __init__(s,lo,hi):
        h=s.h=highspy.Highs()
        for k,x in dict(output_flag=False,threads=1,presolve='off',simplex_strategy=4,primal_feasibility_tolerance=1e-10,dual_feasibility_tolerance=1e-10).items():h.setOptionValue(k,x)
        for i in range(N):h.addRow(float(i==N-1),float(i==N-1),0,np.array([],dtype=np.int32),np.array([],dtype=float))
        E=np.zeros((35,N));E[range(17),range(17)]=1;E[range(17,34),range(17)]=-1;E[34,-1]=1;s.add(E,np.r_[np.full(34,BD),.02])
        for c in CK:s.tangent(c,c)
        R=np.zeros((4,N));rr=np.zeros(4)
        for i in(0,1):
            for j,x in enumerate((lo[3+i],hi[3+i])):R[2*i+j,19+i]=1;R[2*i+j,4+i]=-x;rr[2*i+j]=-x*x/2
        s.add(R,rr)
    def tangent(s,a,b):
        T=np.zeros((2,N));T[0,15]=a;T[1,16]=b;T[0,17]=T[1,18]=-1;s.add(T,np.array([a*a/2,b*b/2]))
    def add(s,M,rh):
        n=len(M);s.h.addCols(n,rh,np.zeros(n),np.full(n,INF),n*N,np.arange(0,n*N,N,dtype=np.int32),np.tile(np.arange(N,dtype=np.int32),n),M.ravel())
    def solve(s):
        s.h.run()
        return np.array(s.h.getSolution().row_dual) if s.h.getModelStatus()==highspy.HighsModelStatus.kOptimal else None
LAST=[None]
def solvebox(lo,hi,start=None,rounds=60):
    W=np.array([(a,b,c) for a in(lo[0],hi[0]) for b in(lo[1],hi[1]) for c in(lo[2],hi[2])]).T;lp=LP(lo,hi);best=None;g0=-9
    add=lambda x,y,t:lp.add(*lprows(x,y,t,W));add(np.r_[SX,SX[::2]],np.r_[SY,SY[::2]],np.r_[0*SX,0*SX[::2]+1])
    for v in(start,LAST[0]):
        if v is not None:
            g,x,y,t=lowest(v,W,lo,hi);add(x,y,t);lp.tangent(v[15],v[16])
            if g>g0:best,g0=v,g
            if g>1e-9 and certified(lo,hi,v):return True,v
    for it in range(rounds):
        x=lp.solve()
        if x is None or x[-1]<=1e-9:return False,best
        v=x[:17];q=v if best is None else best+(1. if it%4==3 else .5)*(v-best);g,X,Y,T=lowest(q,W,lo,hi)
        if g>g0:
            best,g0=q,g
            if g>1e-9 and (x[-1]<4*g or it%3==0) and certified(lo,hi,q):LAST[0]=q;return True,q
        add(X,Y,T);lp.tangent(q[15],q[16]);lp.tangent(v[15],v[16])
    return False,best

def job(a):
    i,lo,hi,fn,TL=a
    if os.path.exists(fn):r=pickle.load(open(fn,'rb'))
    else:r=dict(open=[(lo,hi,None)],leaf=[],n=0)
    t=time.time()
    while r['open'] and time.time()-t<TL:
        lo,hi,v=r['open'].pop()
        if cut(lo,hi):continue
        r['n']+=1;ok,v=solvebox(lo,hi,v)
        if ok:r['leaf'].append(np.r_[lo,hi,v])
        else:r['open']+=[(l,h,v) for l,h in halves(lo,hi)]
    pickle.dump(r,open(fn+'.tmp','wb'));os.replace(fn+'.tmp',fn);return len(r['leaf']),len(r['open'])>0,r['n']
if __name__=="__main__":
    t0,t1=float(sys.argv[1]),float(sys.argv[2]);TL=float(sys.argv[3]) if len(sys.argv)>3 else 60;tag=f'{t0}_{t1}';os.makedirs('work',exist_ok=True);t=time.time()
    J=[(i,lo,hi,f'work/{tag}_{i}.pkl',TL) for i,lo,hi in blocks(t0,t1) if not cut(lo,hi)];J=[J[k] for k in np.random.default_rng(0).permutation(len(J))]
    with Pool(int(os.environ.get('PROCS',os.cpu_count()))) as P:R=np.array(list(P.imap_unordered(job,J)))
    if not R[:,1].any():
        L=[x for j in sorted(J,key=lambda j:j[0]) for x in pickle.load(open(j[3],'rb'))['leaf']];np.array(L).tofile(f'boxes_{tag}.bin')
    print(tag,'blocks',len(J),'boxes tried',R[:,2].sum(),'certified',R[:,0].sum(),'unfinished',R[:,1].sum(),'seconds',round(time.time()-t))
