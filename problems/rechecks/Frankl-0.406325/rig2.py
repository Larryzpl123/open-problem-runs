# Rigorous check (Arb balls) of the refund triples and of the tangents to D(x) in section 10, for all points, not a grid.
import sys,re,flint
from flint import arb,fmpq,ctx;ctx.prec=160
N='cert/research/work/E1-open-exploration/next/tail/v406325/'
dec=lambda s:arb(fmpq(*(lambda a,b:(int(a+b),10**len(b)))(*(s.split('.')+[''])[:2]))) if not s.startswith('-') else -dec(s[1:])
Q=lambda a,b=1:arb(fmpq(a,b));one=arb(1)
def ball(a,b):m=(a+b)/2;return arb(m.mid() if hasattr(m,'mid') else m,(b-a).abs_upper()/2)
def hull(lo,hi):return arb((lo+hi)/2,(hi-lo)/2*1.0000001)
def xl(x):   # x ln x on a ball inside [0,1]; includes 0 by monotonicity on [0,1/e]
    if bool(x>0):return x*x.log()
    u=x.abs_upper()
    if bool(u==0):return arb(0)
    v=u*u.log();return arb(v.mid()/2,abs(float(v.mid()))/2*1.000001+1e-40) if bool(u<Q(1,3)) else arb(0,1)
h=lambda x:-xl(x)-xl(1-x)
F=lambda z,x:(-xl(z*x)-xl(1-z*x))/z+x*z.log()
dF=lambda z,x:((1-z*x)/(z*x)).log()+z.log()
tx=open(N+'prices.py').read();blk=tx.split('refund={')[1].split('"""')[1]
base=[l.split() for l in blk.strip().splitlines()];base=[([l[0],'0','0'],l[1:]) for l in base];jit=[(l.split()[:3],l.split()[3:]) for l in open(N+'refund.dat')]
di=['.15','.25','.30','.375'];di=[dec('0'+x) for x in di]
U0=2.0**-24;cells=0;fail=0
def edges(row,a0):
    global cells,fail
    (z,A,L),v=row;z,A,L=dec(z),dec(A),dec(L);v=[dec(x) for x in v];k0,k1,k2=v[-3:]
    P=[(arb(0),arb(0),arb(0)),(arb(0),one,k0),(Q(1,2),one,k1/2),(Q(1,2),Q(1,2),arb(0)),(Q(1,3),Q(1,3),arb(0)),(Q(2,3),Q(2,3),-k2)]
    for q,d in enumerate(di):P+=[(arb(0),d,d*v[2*q]),(arb(0),1-d,(1-d)*v[2*q+1])]
    wA=lambda x:A+(1-A)*x
    def corr(y):
        c=(1-z)*y*y/2;w=dec('0.238')-y
        if bool(w<=0):return arb(0)
        lo=w.abs_upper();return arb(0) if False else (c if bool(c<=2*w*w) else (2*w*w if bool(w>=0) else arb(0,1)*0+hullz(2*lo*lo)))
    def hullz(u):return arb(u.mid()/2,float(u.mid())/2*1.001+1e-30)
    def g(y,t,k):
        if a0:return [F(z,t)-h(y)-corr(y)-k]
        return [F(z,t)-L*(t-y)-h(y)-k,F(z,wA(t))-F(z,wA(y))-h(y)+F(z,y)-k]
    for i in range(1,len(P)):
        for j in range(i):
            p,q=P[i],P[j]
            if i in (3,4,5) and j in (3,4,5):continue   # same reason as below
            if j==0:
                y1,t1,k1=p
                # both endpoints: vertex values first
                for x in g(*p):
                    if not bool(x>=0):
                        fail+=1;print('vertex',row[0],i,x.str(5))
                if bool(y1==0):continue      # F concave, F(0)=0 (and F(w(.)) concave), k linear: endpoint suffices
                if i in (3,4,5):continue    # y=t, k<=0: F-h>=(1-z)y^2/2 termwise in the power series; F increasing increments
                # slope bound on (0,U0]: y=y1 u, t=t1 u
                u=hull(arb(0),arb(U0));y=y1*u;t=t1*u
                # A: g/u >= (t1-y1)(1-ln u0) - t1 ln t1 + y1 ln y1 - L(t1-y1) - k1 - (series and square terms <= t1^2 u0 + y1^2 u0)
                lo=(t1-y1)*(1-arb(U0).log())-t1*t1.log()+y1*y1.log()-L*(t1-y1)-k1-3*arb(U0)
                ok=bool(lo>0)
                if not a0:
                    s_=dF(z,wA(t))*(1-A)*t1-dF(z,wA(y))*(1-A)*y1-((1-y).log()-(1-z*y).log())*y1-k1;ok=ok and bool(s_>0)
                if not ok:fail+=1;print('near zero',row[0],i)
                st=[(U0,1.0)]
            else:st=[(0.0,1.0)]
            c1=cells
            while st:
                if cells-c1>200000:fail+=1;print("many cells",row[0],i,j,a_,b_,flush=True);break
                a_,b_=st.pop();u=hull(arb(a_),arb(b_));cells+=1
                y,t,k=[p[c]*u+q[c]*(1-u) for c in range(3)]
                if j==0:y,t,k=[p[c]*u for c in range(3)]
                if all(bool(x>=0) for x in g(y,t,k)):continue
                if b_-a_<1e-13:
                    fail+=1;print('edge',row[0],i,j,a_,[x.str(5) for x in g(y,t,k)]);break
                m=(a_+b_)/2;st+=[(a_,m),(m,b_)]
import time;T0=time.time()
for r_ in base:
    c0=cells;edges(r_,True)
    if '-v' in sys.argv:print(r_[0],cells-c0,round(time.time()-T0,1),flush=True)
print('a=0 tables',len(base),'cells',cells,'failures',fail,flush=True);f0=fail
for r_ in jit:edges(r_,False)
print('a>0 tables',len(jit),'cells',cells,'failures',fail-f0,flush=True)
# tangents: G(x)=L+F(x)-F(a+(1-a)x) is concave, so its value plus slope at one point bounds it on [0,1]
A_=list(map(int,open(N+'labelsT.txt').read().split()));i=0;nt=nb=0;mn=1.;G=10**10;seen=0
def tangent(z,a,L,w,e):
    lo,hi=1e-15,1-1e-12;w_=lambda x:a+(1-a)*x
    d=lambda x:dF(z,arb(x))-(1-a)*dF(z,w_(arb(x)))-w
    if float(d(lo).mid())<=0:x=lo
    elif float(d(hi).mid())>=0:x=hi
    else:
        for _ in range(110):
            x=(lo+hi)/2
            if float(d(x).mid())>0:lo=x
            else:hi=x
    x=arb(x);g=L+F(z,x)-F(z,w_(x))-w*x-e;s=dF(z,x)-(1-a)*dF(z,w_(x))-w
    return min(-float((g-s*x).upper()),-float((g+s*(1-x)).upper())),
while i<len(A_):
    n,m=A_[i],A_[i+1];i+=2+11
    if n<0:
        z,K,el,J0,J1,h0,h1,al,L,y,d=A_[i:i+11];i+=11;cnt=A_[i];T=[A_[i+1+3*c:i+4+3*c] for c in range(cnt)];i+=1+3*cnt
        if al:
            seen+=1;zz,a,LL=Q(z,G),Q(al,G),Q(L,G)
            v,=tangent(zz,a,LL,Q(d,G),arb(0));nt+=1;mn=min(mn,v);nb+=v<0 or d<L
            for _,w,e in T:
                v,=tangent(zz,a,LL,Q(w,G),Q(e,G));nt+=1;nb+=v<0;mn=min(mn,v)
            if J0-L<J1:nb+=1
    n=abs(n);i+=n+m+5*n*m
print('strips with a>0',seen,'tangents',nt,'not proven',nb,'min margin',mn)
