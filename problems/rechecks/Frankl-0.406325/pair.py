# Falsification test of the five exposure inequalities (sec. 4), exact enumeration on small random union-closed families
import random,math,sys
from collections import defaultdict
from numpy.polynomial import polynomial as Pl
import numpy as np
L2=math.log(2)
def xl(x): return x*math.log(x) if x>0 else 0.
def h(x): return -xl(x)-xl(1-x)
def u(x): return min(x,1-x)
def J(a,b): return (a+b)*h(b/(a+b)) if a+b>0 and b>0 and a>0 else 0.
def G(q): return L2-h(q) if q<.5 else 0.   # C(1-q)+Lq-h, z0=1/2
def gen(n,k):
    F={0}if random.random()<.5 else set()
    for _ in range(k):
        g=0
        p=random.choice([.2,.35,.5,.7])
        for i in range(n):
            if random.random()<p:g|=1<<i
        F|={g}|{g|a for a in F}
        if len(F)>300:break
    return F
def cube(n,k):  # dense: start from cube minus lower part
    F=set(range(1<<n))
    for a in list(F):
        if bin(a).count('1')in(1,2) and random.random()<.4:F.discard(a)
    # close
    ch=True
    while ch:
        ch=False
        for a in list(F):
            for b in list(F):
                if a|b not in F:F.add(a|b);ch=True
    return F
def shift(F,I):  # returns map original->final
    m={a:a for a in F};cur=set(F)
    for i in I:
        nm={}
        for a,c in m.items():
            nm[a]=c if (c>>i&1) or (c|1<<i) in cur else c|1<<i
        m=nm;cur=set(m.values());assert len(cur)==len(F)
    return m
def ent(d):return -sum(xl(p) for p in d.values())
def run(F,V_R,V_M,I,delta,ts):
    n0=len(F);m=shift(F,I)
    joint=defaultdict(float)      # (A,flabel)
    jU=defaultdict(float);jAUF=defaultdict(float)
    Vm=sum(1<<i for i in V_R+V_M)
    for a,c in m.items():
        U=tuple(1-(c>>i&1) for i in I)
        jU[(a&Vm,U)]+=1/n0
        fs=[((),1.)]
        for b in U:
            fs=[(f+(1,),p*(1 if b else delta)) for f,p in fs]+[(f+(0,),p*(0 if b else 1-delta)) for f,p in fs]
        for f,p in fs:
            if p>0:joint[(a&Vm,f)]+=p/n0;jAUF[(a&Vm,U,f)]+=p/n0
    def marg(d,k):
        r=defaultdict(float)
        for x,p in d.items():r[k(x)]+=p
        return r
    pf=marg(joint,lambda x:x[1])
    HAF=ent(joint)-ent(pf);HAU=ent(jU)-ent(marg(jU,lambda x:x[1]))
    R0=HAF-HAU
    # RM = I(A;U|Y,Z,F): compute H(A|Y,Z,F)-H(A|Y,Z,U); for fixed Y conditioned on A&~Y
    pA=marg(joint,lambda x:x[0])
    def HA_(d):
        s=0
        for Y,py in pA.items():
            s+=py*(ent(d)-ent(marg(d,lambda x:(x[0]&~Y&Vm,x[1]))))
        return s
    RM=HA_(joint)-HA_(jU)
    def stats(i,S):   # S prefix mask
        c0=defaultdict(float);c1=defaultdict(float)
        for (a,f),p in joint.items():
            k=(a&S,f);c1[k]+=p
            if not a>>i&1:c0[k]+=p
        x={k:c0[k]/c1[k] for k in c1}
        e=sum(p*h(x[k]) for k,p in c1.items());b=sum(p*u(x[k]) for k,p in c1.items())
        pi=1-sum(c0.values())
        f_=sum(p*G(x[k]) for k,p in c1.items())
        pm=defaultdict(float);ym=defaultdict(float)
        for k,p in c1.items():pm[k[0]]+=p;ym[k[0]]+=p*x[k]
        g0=g1=mu=A=0
        for mk,p in pm.items():
            Z=S&~mk;w=defaultdict(float);wv=defaultdict(float);wb=defaultdict(float)
            for k,q in c1.items():
                kk=(k[0]&Z,k[1]);w[kk]+=q;wv[kk]+=q*x[k];wb[kk]+=q*u(x[k])
            eg=sum(q*G(wv[k]/q) for k,q in w.items());eh=sum(q*h(wv[k]/q) for k,q in w.items())
            eJ=sum(q*J(1-wv[k]/q,wb[k]/q) for k,q in w.items())
            g0+=ym[mk]*eg;g1+=(p-ym[mk])*eg;mu+=ym[mk]*eh;A+=(p-ym[mk])*eJ
        return dict(e=e,b=b,pi=pi,f=f_,g0=g0,g1=g1,mu=mu,A=A,P=e-L2*pi-L2*b,N=e-mu-pi*L2*(pi+0)*0-pi*(L2*pi+L2*b),J=J(pi,b))
    RS=sum(1<<i for i in V_R);JM=NM=0;S=RS
    for i in V_M:
        s=stats(i,S);JM+=s['e']-s['J'];NM+=s['e']-s['mu']-s['A'];S|=1<<i
    # ordinary/masked with fixed order
    o=mk=0;S=0
    for i in V_R:
        s=stats(i,S);o+=s['e']-s['J'];mk+=s['e']-s['mu']-s['A'];S|=1<<i
    res={'ord':o+JM-R0,'mask':mk+NM-RM}
    # clocks
    polys={}
    k=len(V_R)
    P=np.zeros(k+1);Np=np.zeros(k+1);fp=np.zeros(k+1);g0=np.zeros(k+1);g1=np.zeros(k+1)
    for i in V_R:
        oth=[j for j in V_R if j!=i]
        for sub in range(1<<len(oth)):
            S=sum(1<<oth[j] for j in range(len(oth)) if sub>>j&1);c=bin(sub).count('1')
            q=np.array([1.])
            for _ in range(c):q=Pl.polymul(q,[0,1])
            for _ in range(len(oth)-c):q=Pl.polymul(q,[1,-1])
            s=stats(i,S);q=np.pad(q,(0,k+1-len(q)))
            P+=q*s['P'];Np+=q*s['N'];fp+=q*s['f'];g0+=q*s['g0'];g1+=q*s['g1']
    ev=lambda p,t:Pl.polyval(t,p)
    IP=Pl.polyint(P);IN=Pl.polyint(Np)
    for t in ts:
        res['clock%.2f'%t]=ev(IP,1)-ev(IP,t)+(1-t)*ev(fp,t)+JM-R0
        res['mix%.2f'%t]=ev(IN,t)+ev(IP,1)-ev(IP,t)+ev(g1,t)+(1-t)*ev(g0,t)+JM-R0
        res['full%.2f'%t]=ev(IN,1)+ev(g1,t)+NM-RM
    return res,R0,RM
random.seed(int(sys.argv[1]));worst=defaultdict(lambda:-9);cnt=0
import time;t0=time.time()
while time.time()-t0<float(sys.argv[2]):
    n=random.randint(3,6);F=gen(n,random.randint(2,7)) if random.random()<.6 else cube(min(n,5),0)
    if len(F)<3:continue
    n=min(n,6);idx=list(range(n));random.shuffle(idx)
    a=random.randint(1,min(4,n));b=random.randint(0,n-a);b=min(b,2)
    R,M,I=idx[:a],idx[a:a+b],idx[a+b:]
    if len(I)>3:M=M+I[3:];I=I[:3]
    d=random.choice([0,0,.00064,.05,.3])
    res,_,_=run(F,R,M,I,d,[.05,.1495,.5,.9]);cnt+=1
    for k,v in res.items():
        if v>worst[k]:worst[k]=v
        if v>1e-9:print('VIOL',k,v,sorted(F),R,M,I,d);
print(cnt,dict(worst))
