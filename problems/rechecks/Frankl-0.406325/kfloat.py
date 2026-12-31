# Own floating-point test of (5.1) of the 0.406325 note, using the certificate only as data.
import numpy as np,sys,time
from scipy.optimize import linprog
D='cert/research/work/E1-open-exploration/next/posterior/proof406325'
U=1e-11
s=.593675;p=1-s;c=.07435;zs=.45;C=L0=np.log(2);epsK=6e-7
def xl(x):
    x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
def h(x):return -xl(x)-xl(1-np.asarray(x,float))
def u(x):return np.minimum(x,1-np.asarray(x,float))
def J(a,b):return -xl(a)-xl(b)+xl(np.asarray(a)+b)
def G(q,z):
    q=np.asarray(q,float);return np.where(q<z,-np.log(1-z)*(1-q)-np.log(z)*q-h(q),0.)
tok=iter(open(D+'-W.dat').read().split())
W=[]
for _ in range(int(next(tok))):
    nm=next(tok);lo,hi,dw,z,n=[int(next(tok)) for _ in range(5)]
    g=np.array([int(next(tok)) for _ in range(n)])*U;w=np.array([int(next(tok)) for _ in range(n)])*U
    W.append((nm,lo*U,hi*U,dw*U,z*U,g,w))
L=iter([l.split() for l in open(D+'-cert.dat') if l.strip()])
I=lambda r:np.array([int(x) for x in r])*U
n,nt,cnt,nk=map(int,next(L));width=I(next(L));tags=[]
for _ in range(nt):
    a=next(L);tags.append((a[0],int(a[1]),int(a[2])*U,int(a[3])*U))
a=next(L);tau=int(a[0])*U;pots=[]
for _ in range(int(a[1])):pots.append([I(next(L)) for _ in range(5)])
groups=[]
for _ in range(cnt):
    a=next(L);nm=a[0];ntt,nd,nb,ny,nv,nz=map(int,a[1:])
    bands,B,Y,V,Z=[I(next(L)) for _ in range(5)]
    a=list(map(int,next(L)));ns=a[0];cuts=np.array(a[1:ns+2])*U;pid=a[ns+2:]
    nodes={}
    for _ in range(ntt):
        a=list(map(int,next(L)));nodes[a[0]]=(a[1]*U,a[2]*U,a[3]*U,a[4]*U,I(next(L)),I(next(L)))
    Wg=[W.pop(0) for _ in range(nd-1)];groups.append((nm,bands,B,cuts,pid,nodes,Wg))
assert next(L,None) is None and not W
ho=(1-tau)/(2*tau-1);Cz=-np.log(1-zs)
def coef(j,isM):
    k=1+c;lam=a=d0=0;PN=[];AB=[];dall=0
    if not isM:
        iv=j//2;r=width[:iv].sum()+(j%2)*width[iv]
    for nm,i,z,w in tags:
        if nm=='J':k-=w;lam+=w
        elif nm=='M':k-=w;a+=w;d0+=w
        elif nm=='sh':
            if isM:k-=s*w;a+=w
        elif isM:
            if nm in('clock','mix'):k-=w;lam+=w
            else:k-=w;a+=w;d0+=w
        else:
            dens=w/width[i];x=w*(1 if iv>i else 0) if iv!=i else w*(j%2);Dj=dens if iv==i else 0
            if nm=='clock':aP,aN=x,0;dall+=Dj*(1-r)*C/Cz;As=Bs=0
            elif nm=='mix':aP,aN=x,w-x;As,Bs=Dj*(1-r),Dj
            else:aP,aN=0,w;As,Bs=0,Dj
            k-=aP+aN;a+=aN;PN.append((aP,aN));AB.append((As,Bs))
    return k,lam,a,d0,PN,AB,dall
def Emin(y,v,b,z,pot):
    kn=pot[0];f=lambda x:np.minimum(ho*(x-u(x)),u(x))
    rs=np.unique(np.concatenate([np.linspace(1e-6,1-1e-6,1500),kn[1:]]))
    Lr=-np.log(1-rs);Lk=-np.log(1-kn)
    P=[np.interp(Lr,Lk,q) for q in pot[1:]]
    a0=y*v;d=v*u(y)-y*b;dd=1-v-b-max(0,1-2*y);d3=v*f(y)-y*z;d4=b*f(y)-u(y)*z
    M=(-a0[:,None]*np.log(rs)+(1-a0)[:,None]*Lr+d[:,None]*P[0]+dd[:,None]*P[1]+d3[:,None]*P[2]+d4[:,None]*P[3])
    m=M.min(1);return np.where(a0==0,np.minimum(m,0),m)   # r->0 end
rng=np.random.default_rng(int(sys.argv[1]));t0=time.time();worst={};N=0
vg=np.unique(np.concatenate([np.linspace(0,1,81),[.5,tau,s],np.linspace(.45,.7,40)]))
pts=[]
for v in vg:
    ub=min(v,1-v)
    for b in np.unique(np.concatenate([np.linspace(0,ub,9),[min(ub,v*(1-tau)/tau)]])):
        R=min(b,ho*(v-b));pts+= [(v,b,0.)]+([(v,b,max(R,0))] if R>0 else [])
pts=np.array(pts);v,b,z=pts.T
while time.time()-t0<float(sys.argv[2]):
    g=groups[0] if rng.random()<.6 else groups[rng.integers(len(groups))]
    nm,bands,B,cuts,pid,nodes,Wg=g;j=list(nodes)[rng.integers(len(nodes))];om,sig,d1,sh,nu,ze=nodes[j]
    isM=nm!='R';k,lam,a,d0,PN,AB,dall=coef(j,isM);k-=s*sh;a+=sh
    d2=dall-d1;W0=Wg[0];dW=W0[3];assert -1e-9<=d2<=dW+1e-9,(j,d2,dW)
    bb=rng.uniform(0 if rng.random()<.2 else .3,p);cell=min(np.searchsorted(B,bb,'right')-1,len(B)-2);th=(bb-B[cell])/(B[cell+1]-B[cell])
    nuv=nu[2*cell]*(1-th)+nu[2*cell+1]*th;zv=ze[2*cell]*(1-th)+ze[2*cell+1]*th
    w=Wg[min(np.searchsorted(bands,bb,'right')-1,len(Wg)-1)];pot=pots[pid[min(np.searchsorted(cuts,bb,'right')-1,len(pid)-1)]]
    if rng.random()<.5:ys=np.array([rng.uniform(0,1)]);wt=np.array([1.])
    else:
        ys=np.sort(rng.uniform(0,1,2));q=rng.random();wt=np.array([1-q,q])
        if rng.random()<.5:ys[1]=rng.uniform(.6,1)
    qv=wt@ys;Uq=wt@u(ys)
    Phi=sum(wt[i]*Emin(ys[i],v,b,z,pot) for i in range(len(ys)))-a*qv*h(v)-d0*(1-qv)*J(1-v,b)+sum(A*qv+Bs*(1-qv) for A,Bs in AB)*G(v,.5)
    rhs=lam*J(p,bb)+sum((aP+p*aN)*(C*p+L0*bb) for aP,aN in PN)+wt@(k*h(ys)-d1*G(ys,zs))+nuv*(Uq-bb)+zv*(qv-s)-np.interp(qv,w[5],w[6])-sig+(dW-d2)*G(qv,zs)+epsK
    r=linprog(Phi+om*(v-s),A_eq=[np.ones(len(v)),b],b_eq=[1,bb],A_ub=[-v],b_ub=[-s],bounds=(0,None),method='highs')
    if r.status!=0:continue
    N+=1;gap=r.fun-rhs;key=(nm,j)
    if gap<worst.get(key,(9,))[0]:worst[key]=(gap,bb,ys.tolist(),wt.tolist())
print(N)
for k in sorted(worst):print(k,'%.7f'%worst[k][0],np.round(worst[k][1],4),np.round(worst[k][2],3),np.round(worst[k][3],3))
