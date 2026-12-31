# Section 10 "Averaging the local prices": random laws of (t,q) on cells, exact cell sums against the stated formulas and bounds (double)
import numpy as np,sys
rng=np.random.default_rng(5);s=.593675;p=1-s;z0=1.435
ed=[0,.411,.435,.47,.485,.5,.515,.55,.6,1.0000001];ix=[0,1,2,3,3,4,4,5,-1];di=[0,.15,.25,.30,.375,.375,.30,.15,0]
low=[0,1,1,1,1,0,0,0,0]
TB={1:[(240,240)],2:[(240,240)]*2,3:[(270,240),(300,280),(350,350)],4:[(400,290),(405,310),(415,355),(410,410)],5:[(1000,0),(1000,0),(975,10),(730,270),(500,500)]}
# table order: class classes 0..8 : L A1 A2 A3 A4 A4+ A3+ C1 H
def R(i,j):
    if i==8 or j==8:return (1.,0.,0.)
    sw=j>i;a,b=(j,i) if sw else (i,j)
    if a==0:u=v=0.
    elif b==0:v=0.;u=di[a] if a<=4 else 1-di[a]
    else:u,v=[x/1000 for x in TB[ix[a]][ix[b]-1]]
    r=(u+v,1-u,1-v);return (r[0],r[2],r[1]) if sw else r
RR=np.array([[R(i,j) for j in range(9)] for i in range(9)])
def cls(q):return np.searchsorted(ed,q,'right')-1
b0=[l.split() for l in open('cert/research/work/E1-open-exploration/next/tail/v406325/prices.py').read().split('refund={')[1].split('"""')[1].strip().splitlines()]
K_=[[float(x) for x in l[1:]] for l in b0]+[[float(x) for x in l.split()[3:]] for l in open('cert/research/work/E1-open-exploration/next/tail/v406325/refund.dat')]
def law(r):
    n=rng.integers(2,7);q=np.where(rng.random(n)<.45,rng.uniform(.38,.62,n),np.where(rng.random(n)<.5,10**rng.uniform(-5,-1,n),1-10**rng.uniform(-5,-1,n)))
    e=rng.random(n)<.4;q[e]=rng.choice(ed[1:9],e.sum())-rng.choice([0,1e-9],e.sum());b=rng.uniform(.02,1)*r
    w=rng.dirichlet(np.ones(n));w*=b/(w@np.minimum(q,1-q));
    if w.sum()>1:return
    # fill the rest at q=0 and q=1 to reach total mass 1, mean s
    rem=1-w.sum();m1=s-w@q
    if not 0<=m1<=rem:return
    q=np.r_[q,0,1];w=np.r_[w,rem-m1,m1];fr=rng.random(len(q))*rng.choice([0,1,1],len(q))
    if rng.random()<.3:fr[:]=1
    return q,w,fr*np.minimum(q,1-q)
mR=mJ=mV=0;mD=mF=mA=9;n=0
for it in range(int(sys.argv[1])):
    r=rng.choice([.001,.01,.03,.06,.087]);L=law(r)
    if L is None:continue
    q,w,t=L;n+=1;c=cls(q);u=np.minimum(q,1-q);b=w@u;mu=w@t;H=c==8;bH=w[H]@u[H];muH=w[H]@t[H];W=np.outer(w,w);x,y=q[:,None],q[None,:];T,T2=t[:,None],t[None,:]
    Rt=RR[c[:,None],c[None,:]];ps=np.stack([(1-x)*(1-y),x*(1-y),(1-x)*y],-1);ER=(W[...,None]*ps*Rt).sum()
    dl=np.array([w[c==i]@abs(2*q[c==i]-1) for i in range(9)]);bi=np.array([w[c==i]@u[c==i] for i in range(9)])
    DR=(ER-2*p*b+2*b*bH-bH*bH)/2
    Ds=np.array([0]+[di[i]*p+z0*max(.355-di[i],0)*r for i in (1,2,3,4)]+[.375*p+.355*r,.30*p+.431*r,.15*p+.35*r,0]);mD=min(mD,Ds@dl-DR)
    J1=np.maximum(q-.6,0)/.4;EJ=2*(w@J1)*p;mJ=max(mJ,abs(EJ-2*p*(s-b-dl[5]-dl[6]-dl[7]-bH/2)))
    A=(c>=1)&(c<=6);mA=min(mA,z0*(w[A]@u[A])-w[A]@(1-q[A]))
    # deductions per cell
    P,N,DD=1-q-t,q-t,t
    ci,cj=c[:,None],c[None,:];h1=ci==8;h2=cj==8;anyH=h1|h2
    k=K_[rng.integers(len(K_))];k0,k1,k2=k[-3:];kd={}
    for a_,d in enumerate((.15,.25,.30,.375)):kd[d]=k[2*a_];kd[round(1-d,4)]=k[2*a_+1]
    def single(R1,mid,other_L):   # value of k at a single state, mid against a present L singleton may use the third triple
        v=k0*R1
        for d,kk in kd.items():v=np.where(mid&other_L&(abs(R1-d)<1e-12),d*kk,v)
        return v
    mid1=(ci>=1)&(ci<=7);mid2=(cj>=1)&(cj<=7);p1,p2,n1,n2=P[:,None],P[None,:],N[:,None],N[None,:]
    tot=p1*p2*np.maximum(single(Rt[...,0],mid1,cj==0),single(Rt[...,0],mid2,ci==0))      # both present singletons
    tot=tot+n1*p2*single(Rt[...,1],mid1,cj==0)+p1*n2*single(Rt[...,2],mid2,ci==0)
    # pair x absent singleton: one present state, y0=0
    tot=tot+T*n2*k0*Rt[...,2]+n1*T2*k0*Rt[...,1]
    # pair x present singleton
    a1=np.where(h2&~h1,k0/2,k1*(Rt[...,0]+Rt[...,1]-1)/2);a2=np.where(h1,k0/2,k1*(Rt[...,0]+Rt[...,2]-1)/2)
    tot=tot+2*T*p2*a1+2*p1*T2*a2
    tot=tot-3*T*T2*np.where(anyH,0,k2);Dref=(W*tot).sum()
    KB=(p-r)*k0-(k0-k1)*r;Q=p-z0*r;Ki=np.full(9,KB)
    for i in range(1,8):d=di[i];Ki[i]=KB+Q*(d*kd[d]+(1-d)*kd[round(1-d,4)]-k0)
    KA4=Ki[4];K=rng.uniform(0,max(KA4,0)) if rng.random()<.7 else KA4
    rhs=K*(b-mu)-np.maximum(K-Ki,0)@bi+k0*DR-1.5*k2*b*b
    for i in range(1,8):rhs+=(di[i]*(kd[di[i]]-k0)*Q-(k0-k1)*r*(i<=4))*dl[i]
    g=(Dref/2-rhs)/b
    if g<mF:mF=g;ar=(q.round(4),w.round(6),t.round(4),r)
print('laws',n,'E*J1 formula error',mJ,'| D_R bound min',mD,'| P_A<=z0 b_A min',mA,'| deduction bound min/b',mF);print(ar)
