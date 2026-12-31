# Own floating-point check of section 6: corner test (O) and local minima of the ten-symbol inequality (6.1)
import numpy as np,json,sys,glob,os,time
np.seterr(all='ignore')
R0='cert/research/work/E1-open-exploration/next/ordinary/';doc=json.load(open(R0+'o406325.json'))
S=1e-11;T=1e-8;s=.593675;p=1-s;c=.07435;Bc=.775;al=.18;ga=.267;zs=.45;L2=np.log(2)
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
def h(x):return -xl(x)-xl(1-np.asarray(x,float))
def G(q):return np.where(q<zs,-np.log(1-zs)*(1-q)-np.log(zs)*q-h(q),0.)
tok=iter(open(R0+'../posterior/proof406325-W.dat').read().split());W=[]
for _ in range(int(next(tok))):
    nm=next(tok);lo,hi,dw,z,n=[int(next(tok)) for _ in range(5)]
    W.append((lo*S,hi*S,dw*S,np.array([int(next(tok)) for _ in range(n)])*S,np.array([int(next(tok)) for _ in range(n)])*S))
files=sorted(glob.glob(R0+'o406325/*.dat'));me,nw=int(sys.argv[1]),int(sys.argv[2]);rng=np.random.default_rng(me)
U=np.array([(0,0)]+[(a,b) for a in(1,2,3) for b in(1,2,3)]);ev=np.zeros((4,10))
for t,(j,k) in enumerate([(1,1),(1,2),(2,1),(2,2)]):
    ev[t,0]=1;ev[t,1+(j-1)*3+k-1]=1
def ten(D):
    m=len(D);L,f,w=D[:,:4]*S,D[:,4:8]*T,D[:,8:]*T
    a,b=-min(0,w.min()),max(0,w.max());assert a*b<1
    A,B=np.triu_indices(m);best=9
    for lo in range(0,len(A),20000):
        i,k=A[lo:lo+20000],B[lo:lo+20000]
        C=.5*(L[i][:,U[:,0]]+L[k][:,U[:,1]])+Bc*f[i][:,U[:,0]]*f[k][:,U[:,1]]+Bc*np.log(1+w[i][:,U[:,0]]*w[k][:,U[:,1]])
        for st in range(5):
            q=rng.dirichlet(np.ones(10)*[1,.3,1,1,1][st],len(i)) if st else np.full((len(i),10),.1)
            for it in range(150):
                P=np.clip(q@ev.T,1e-300,1-1e-15);g=.25*np.log((1-P)/P)@ev-C
                e=-g/Bc;e-=e.max(1,keepdims=True);q=np.exp(e);q/=q.sum(1,keepdims=True)
            P=np.clip(q@ev.T,0,1);v=.25*h(P).sum(1)+Bc*xl(q).sum(1)-(q*C).sum(1);best=min(best,v.min())
    return best
strips=[];nc=0
for fi,fn in enumerate(files):
    if fi%nw!=me:continue
    X=iter(open(fn));r=lambda:np.array([int(t) for t in next(X).split()],dtype=float)
    n,m,pp,qq=map(int,r());x=r()*S;D=np.array([r() for _ in range(m)]);E=np.array([r() for _ in range(pp)])
    Rs=r().astype(int);Us=r().astype(int);aux=open(fn[:-3]+'aux')
    base=os.path.basename(fn);rho=doc['refresh'][base]*S
    dev=np.abs(E[Us][:,8:]-rho*D[Rs][:,8:]).max()
    iu=[(a,b) for a in range(n-1) for b in range(a,n-1)];iu=np.array(iu);assert len(iu)==len(Rs)
    LL=((1-al)*D[Rs][:,:4]+al*E[Us][:,:4])*S;mg=9
    for _ in range(qq):
        k,lo,hi,rr=r();k=int(k);lo*=S;hi*=S;g=r()*S;a=r()*S;d=r()*S;ax=np.array([float(t) for t in next(aux).split()]);C0=ax[3:]*S
        assert abs(ax[1]*S-lo)<1e-12
        b0=doc['lower_u'][k]*S;Wt=W[k];b_=3*Bc-1+ga*(c-Wt[2])
        # multiplier conditions: g>=rho(x-s) for some rho>=0
        assert (a>=0).all() and (d>=0).all() and (C0>=0).all() and a.max()<=b_+1e-12
        lohi=[g[i]/(x[i]-s) for i in range(n) if x[i]<s-1e-12],[g[i]/(x[i]-s) for i in range(n) if x[i]>s+1e-12]
        assert max(max(lohi[0]),0)<=min(lohi[1])+1e-9,(base,k)
        A0=b_*h(x)+ga*(Wt[2]*(h(x)+G(x))-np.interp(x,Wt[3],Wt[4]))
        # kinks where slope of price drops must be mesh points
        sl=np.diff(Wt[4])/np.diff(Wt[3])
        for t in np.where(np.diff(sl)<-1e-9)[0]:assert np.abs(x-Wt[3][t+1]).min()<1e-10
        u=np.minimum(x,1-x);J=np.outer(g,x-s)+np.outer(a,h(x)-lo)+np.outer(d,hi-h(x))+np.outer(C0,u-b0)
        K=.5*(A0[:,None]+A0[None]-J-J.T)
        for da in(0,1):
            for db in(0,1):
                i,j=iu[:,0]+da,iu[:,1]+db
                v=LL[:,0]*x[i]*x[j]+LL[:,1]*x[i]*(1-x[j])+LL[:,2]*(1-x[i])*x[j]+LL[:,3]*(1-x[i])*(1-x[j])+K[i,j]
                mg=min(mg,v.min());nc+=len(v)
        strips.append((k,round(lo,9),round(hi,9)))
    t0=time.time();t1,t2=ten(D),ten(E)
    print(base,'n',n,'templates',m,pp,'corner min %.3e'%mg,'ten strong %.2e weak %.2e'%(t1,t2),'rho dev %.1e'%dev,flush=True)
print('STRIPS',nc,json.dumps(strips))
