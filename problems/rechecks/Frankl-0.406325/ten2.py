import sys;sys.argv=['x','99','100'];src=open('osec.py').read().split("strips=[]")[0];exec(src)
def look(fn):
    X=iter(open(fn));r=lambda:np.array([int(t) for t in next(X).split()],dtype=float)
    n,m,pp,qq=map(int,r());r();D=np.array([r() for _ in range(m)])
    L,f,w=D[:,:4]*S,D[:,4:8]*T,D[:,8:]*T
    A,B=np.triu_indices(m);out=[]
    pick=rng.choice(len(A),min(3000,len(A)),replace=False);A,B=A[pick],B[pick]
    C=.5*(L[A][:,U[:,0]]+L[B][:,U[:,1]])+Bc*f[A][:,U[:,0]]*f[B][:,U[:,1]]+Bc*np.log(1+w[A][:,U[:,0]]*w[B][:,U[:,1]])
    best=np.full(len(A),9.);arg=np.zeros((len(A),10))
    for st in range(12):
        q=rng.dirichlet(np.ones(10)*rng.choice([.1,.3,1]),len(A))+1e-12
        for it in range(1500):
            P=np.clip(q@ev.T,1e-300,1-1e-15);g=.25*np.log((1-P)/P)@ev-C;e=-g/Bc;e-=e.max(1,keepdims=True);q=np.exp(e);q/=q.sum(1,keepdims=True)
        P=np.clip(q@ev.T,0,1);v=.25*h(P).sum(1)+Bc*xl(q).sum(1)-(q*C).sum(1);k=v<best;best[k]=v[k];arg[k]=q[k]
    o=np.argsort(best)[:3];print(os.path.basename(fn),best[o],'quantiles',np.quantile(best,[.01,.5]));print(arg[o[0]].round(4))
for i in (0,3,9,20,31):look(files[i])
import re
st=[]
import glob
for fn in sorted(glob.glob('out/osec*.txt')):
    st+=json.loads(open(fn).read().split('STRIPS')[1].split(' ',2)[2])
print(len(st))
for k,(lo,hi,*_) in enumerate(W):
    e=lo
    for a in sorted(x for x in st if x[0]==k):
        assert abs(a[1]-e)<1e-8,(k,e,a);e=a[2]
    assert abs(e-hi)<1e-8;print(k,'covered',lo,hi)
