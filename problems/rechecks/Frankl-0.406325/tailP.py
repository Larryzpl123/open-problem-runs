# Falsification of (7.3), scheme P (no report, zero noise): search laws (t,q) and cell decompositions for a violation
import numpy as np,sys,time
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.time()
s=.593675;p=1-s;c=.07435;eta=.0565
Pt=np.array([[.0005,.319],[.020,.31374158],[.025,.307],[.030,.3054],[.035,.3067],[.040,.307],[.045,.307],[.055,.3044],[.060,.3026],[.065,.3006],[.070,.29932728],[.075,.305],[.081,.305],[.087,.295]])
def xl(x):return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
def h(x):return -xl(x)-xl(1-x)
u=lambda x:np.minimum(x,1-x)
def H0(C):
    M,v,w,a1,a2,c0=C.T;tot=np.ones(len(C));r=1-a1-a2-v-w-c0
    H=lambda *a:xl(sum(a))-sum(xl(np.maximum(x,0)) for x in a)
    return H(a1+v,a2+w,c0,r)-H(M,1-M)
def feas(C):
    M,v,w,a1,a2,c0=C.T;A=a1+a2
    return (C>=0).all(1)&(v>=c0)&(w>=c0)&(A+c0<=np.minimum(1-M,M-v-w)+1e-15)&(M<=1)
def cols(n,pt=None):
    if pt is None:
        M=rng.random(n)
        f=lambda k:np.where(rng.random((n,k))<.15,0,10**rng.uniform(-6,0,(n,k)))
        v,w=(f(2)*.5*M[:,None]).T;c0=np.minimum(v,w)*np.where(rng.random(n)<.3,1,f(1)[:,0])
        cap=np.maximum(np.minimum(1-M,M-v-w)-c0,0);A=cap*np.where(rng.random(n)<.35,1,f(1)[:,0]);z=rng.random(n)
        z=np.where(rng.random(n)<.3,.5,np.where(rng.random(n)<.3,np.round(z),z));C=np.stack([M,v,w,A*z,A*(1-z),c0],1)
    else:
        C=pt[rng.integers(len(pt),size=n)]*np.exp(rng.normal(size=(n,6))*10**rng.uniform(-3,-.3,(n,1)))
        k=rng.random(n)<.4;C[k,5]=np.minimum(C[k,1],C[k,2])
    return C[feas(C)]
base=np.vstack([cols(9000),[[1,0,0,0,0,0],[0,0,0,0,0,0]]]);Hb=H0(base)
def env(a,b_,refine=0):
    (t,q),(t2,q2)=a,b_
    tgt=np.array([1-q*q2,t*(1-q2),t2*(1-q),t*(q2-t2),t2*(q-t),t*t2])
    C,V=base,Hb
    # exact target cell itself is always allowed
    tt=tgt[None];
    if feas(tt)[0]:C=np.vstack([C,tt]);V=np.append(V,H0(tt))
    val=None
    for r in range(refine+1):
        R=linprog(-V,A_eq=np.vstack([C.T,np.ones(len(C))]),b_eq=np.append(tgt,1),bounds=(0,None),method='highs')
        if R.status!=0:return val if val is not None else -9
        val=-R.fun
        if r<refine:
            act=C[R.x>1e-12];N=cols(4000,act);C=np.vstack([act,N]);V=H0(C)
            C=np.vstack([C,base[::20]]);V=np.append(V,Hb[::20])
    return val
def law(z):   # z: params -> atoms (t,q), weights with Eq=s, or None
    qs=np.array([1-10**z[0],10**z[1],1/(1+np.exp(z[2]))]);rh=1/(1+np.exp(-z[3:6]));w3=10**z[6]
    if qs[0]<=qs[1]:return
    w1=(s-w3*qs[2]-(1-w3)*qs[1])/(qs[0]-qs[1]);wt=np.array([w1,1-w3-w1,w3])
    if (wt<0).any():return
    return np.stack([rh*u(qs),qs],1),wt
def score(z,refine):
    L=law(z)
    if L is None:return -9
    A,wt=L;b=wt@u(A[:,1]);mu=wt@A[:,0]
    if not .0005<=b<=.087:return -9
    tot=0
    for i in range(3):
        for j in range(i,3):
            if wt[i]*wt[j]<1e-12:continue
            tot+=wt[i]*wt[j]*(2 if i<j else 1)*env(A[i],A[j],refine)
    return (tot-(1-c)*wt@h(A[:,0])-2*b*np.interp(b,Pt[:,0],Pt[:,1])+2*.023845*(b-mu))/b
best=(-9,)
while time.time()-t0<T:
    z=np.array([rng.uniform(-3.5,-.9),rng.uniform(-3.5,-.9),rng.normal(),*rng.normal(1,2,3),rng.uniform(-4,-.9)]);v=score(z,0);sc=.5
    if v<-1:continue
    for _ in range(40):
        y=z+rng.normal(size=7)*sc;a=score(y,0)
        if a>v:z,v=y,a
        else:sc=max(.93*sc,.02)
        if time.time()-t0>T:break
    if v>best[0]-.02:
        v2=score(z,5)
        if v2>best[0]:
            best=(v2,);A,wt=law(z);print('%.5f'%v2,'b=%.5f mu=%.5f'%(wt@u(A[:,1]),wt@A[:,0]),A.round(5).tolist(),wt.round(5).tolist(),flush=True)
