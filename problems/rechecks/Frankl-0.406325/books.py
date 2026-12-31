# Section 10 bookkeeping: refund triples, C0(b), tangents to D(x), and the 41 coefficient rows used by (7.5)
import numpy as np,json,re
N='cert/research/work/E1-open-exploration/next/tail/v406325/'
s=.593675;p=1-s;G=1e10;z0=1.435;di=[.15,.25,.30,.375]
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
h=lambda x:-xl(x)-xl(1-x);Fz=lambda z,x:(-xl(z*x)-xl(1-z*x))/z+x*np.log(z)
tx=open(N+'prices.py').read();blk=tx.split('refund={')[1].split('"""')[1]
base={(float(l.split()[0]),0.,0.):list(map(float,l.split()[1:])) for l in blk.strip().splitlines()}
jit={tuple(map(float,l.split()[:3])):list(map(float,l.split()[3:])) for l in open(N+'refund.dat')}
def Fp(z,x):return (-xl(z*x)-xl(1-z*x))/z     # differs from Fz by a linear term
def psi(z,a,L,y):
    if a:return h(y)-np.maximum(L*y,L+Fz(z,y)-Fz(z,a+(1-a)*y))
    return h(y)+np.minimum((1-z)*y*y/2,2*np.maximum(.238-y,0)**2)
u=np.unique(np.r_[0,np.geomspace(1e-6,.5,120),1-np.geomspace(1e-6,.5,120),1]);res=[]
for tab in (base,jit):
    m=9;w=None
    for (z,a,L),v in tab.items():
        k0,k1,k2=v[-3:];assert min(v[:-3])>=k0>=k1>=0
        at=[(0,0,0),(0,1,k0),(.5,1,k1/2),(.5,.5,0),(1/3,1/3,0),(2/3,2/3,-k2)]
        for q,d in enumerate(di):at+=[(0,d,d*v[2*q]),(0,1-d,(1-d)*v[2*q+1])]
        at=np.array(at,float)
        aa=[(a,L)] if a else [(0,0)]
        if a:aa+=[(a*f,L*g) for f in (.1,.5,1) for g in (.2,.6,1)]
        for i in range(len(at)):
            for j in range(i):
                y,t,k=(at[i][:,None]*(1-u)+at[j][:,None]*u)
                for a_,L_ in aa:
                    D=np.maximum(L_*t,L_+Fz(z,t)-Fz(z,a_+(1-a_)*t)) if a_ else 0
                    g=(Fz(z,t)+0-D-psi(z,a_,L_,y)-k);q=g.argmin()
                    if g[q]<m:m=g[q];w=(z,a_,L_,at[i].round(3).tolist(),at[j].round(3).tolist(),u[q])
    res.append((len(tab),m,w))
print('refund tables: count, min of F-D-psi-k',res)
a=np.array(open(N+'labelsT.txt').read().split(),dtype=np.int64);i=0;rows={};mC=mT=9;mt=9;act=0;covs={}
cuts=[500,750,1000,1500,2000,2500,3000,3250,3500,3750,4000,4250,4500,5000,5500,6000,7000,8000,9000,10000,11000,12000,13500,15000,16500,18000,20000,22500,25000,27500,30000,35000,40000,45000,50000,55000,60000,65000,70000,75000,81000,87000]
xs=np.unique(np.r_[0,np.geomspace(1e-8,1,4000),1-np.geomspace(1e-6,.5,500)])
while i<len(a):
    n,m=int(a[i]),int(a[i+1]);i+=2;hd=a[i:i+11]/G;i+=11;l,r,t,lo,hi,ex=hd[0],hd[1],hd[4],hd[5],hd[6],hd[10];key=(int(round(l*G)),int(round(r*G)));covs.setdefault(key,[]).append((lo,hi))
    if n>0:c=np.zeros(13)
    else:
        act+=1;z,K,el,J0,J1,h0,h1,al_,L,y,d=a[i:i+11]/G;i+=11;cnt=int(a[i]);T=(a[i+1:i+1+3*cnt]/G).reshape(-1,3);i+=1+3*cnt
        if al_:
            D=np.maximum(L*xs,L+Fz(z,xs)-Fz(z,al_+(1-al_)*xs));mt=min(mt,(d*xs-D).min(),min((np.maximum(L*xs,w*xs+e)-D).min() for _,w,e in T),J0-L-J1)
            v=min((q for q in jit.items() if abs(q[0][0]-z)<1e-9 and q[0][1]>=al_-1e-12 and q[0][2]>=L-1e-12),key=lambda q:(q[0][1],q[0][2],q[1]))[1]
        else:v=next(q for kk,q in base.items() if abs(kk[0]-z)<1e-9)
        k0,k1,k2=v[-3:];Jb=J0-L
        for b,H in ((l,h0),(r,h1)):mC=min(mC,H-t*(p*b*el+p*(p+2*b)*Jb/2+p*(s-b)*J1+1.5*k2*b*b))
        KB=(p-r)*k0-(k0-k1)*r;Q=p-z0*r;Js=Jb-J1;om=[t*max(0,K-KB)];A=[]
        for q,dd in enumerate(di):
            Ki=KB+Q*(dd*v[2*q]+(1-dd)*v[2*q+1]-k0)
            if dd<.375:om.append(t*max(0,K-Ki))
            else:assert K<=Ki+1e-12
            A.append(t*(max(0,el-k0)*(dd*p+z0*max(0,.355-dd)*r)-dd*(v[2*q]-k0)*Q+(k0-k1)*r))
        up=lambda D_,dd,kk:t*(max(0,el-k0)*D_-dd*(kk-k0)*Q+p*Js)
        A4p=up(.375*p+.355*r,.375,v[6]);A3p=up(.30*p+.431*r,.30,v[4]);C1=up(.15*p+.35*r,.15,v[0]);bs=(l+r)/2;db=t*(np.log((1+s)/bs)+ex-el-1)-np.log(1-t)
        Hs=max(l*db,r*db)+t*bs+t*p*Js/2;H2=(db+t*bs/r)/2-.194*t
        c=np.array([om[0],om[1],A[0],om[2],A[1],om[3],A[2],A[3],A4p,A3p,C1,Hs,H2])
    rows.setdefault(key,[]).append(c);n=abs(n);i+=n+m+5*n*m
co=json.load(open(N+'coefficients.dat'));mr=9;eq=0
for row in co:
    c=np.array(rows[(row[0],row[1])]);got=np.array(row[2:])/1e8;mx=np.maximum(c[:,:12].max(0),0);U=(c[:,12]+(mx[11]-c[:,11])/(row[1]/G)).min();mr=min(mr,(got[:12]-mx).min(),U-got[12]);eq=max(eq,abs(got[:12]-mx).max(),abs(U-got[12]))
print('active strips',act,'C0 margin',mC,'tangent margin',mt);print('coefficient rows',len(co),'upper-bound margin',mr,'max difference',eq)
gapc=0
for k_,v in covs.items():
    x=-1e9
    for lo,hi in sorted((lo if lo>=0 else -1e9,hi if hi>=0 else 1e9) for lo,hi in v):gapc=max(gapc,lo-x if x>-1e9 else 0);x=max(x,hi)
    assert x>=1e9 and min(lo for lo,_ in v)<0
print('bands',len(covs),'largest uncovered strip interval',gapc)
