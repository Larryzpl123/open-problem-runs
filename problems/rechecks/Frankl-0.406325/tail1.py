# Numerical tests of analytic lemmas in sections 7-9 (float, own code)
import numpy as np,itertools
np.seterr(all='ignore');rng=np.random.default_rng(3);l=np.log(2)
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
def h(x):return -xl(x)-xl(1-np.asarray(x,float))
def D2(q,r):q=np.asarray(q,float);return xl(q)+xl(1-q)-np.where(q>0,q*np.log(r),0)-np.where(q<1,(1-q)*np.log(1-r),0)
# 7.1
dl=.00064;f=dl+(1-dl)*np.linspace(0,.5,2000001);x=np.linspace(0,.5,2000001)
D=h(f)-h(x);H=h(dl);Ds=D[-1];g=(1-2*x)*H+2*x*Ds-.0001348-.2*(h(x)-2*l*x)
print('7.1 min',(D-g).min(),'at',x[(D-g).argmin()])
# 8.1
N=4000000;d=rng.random(N)**rng.choice([1,3],N);v=rng.random(N)**rng.choice([1,4],N);w=rng.dirichlet(np.ones(4)*.6,N);t=(1-d)*v
gap=h(d[:,None]+t[:,None]*w).sum(1)-3*h(d)-(1-d)*h(v)-.62*t*(-xl(w).sum(1));print('8.1 min gap/t',np.min(gap/t),'argmin',d[(gap/t).argmin()],v[(gap/t).argmin()],w[(gap/t).argmin()])
# 8.6 / product f f'
def P(t):return (1-t)*(2.7+50*np.maximum(t-.94,0)**2)
def J0(t):return .349*np.sqrt(t)/((1-t)**1.5+.8255*t**1.5)
r,r2=rng.random(N)**.5,rng.random(N)**.3;th,th2=rng.random(N),rng.random(N);U1,U2=4*th*(1-th),4*th2*(1-th2);as_=150/119
c=lambda q:(q**as_+(1-q)**as_)**1.19
t=r*r2;lhs=-2*np.log((1-t)**1.5+t**1.5*c(th)*c(th2));mid=t*(P(t)+J0(t)*(U1+U2));fr=lambda r,U:r*np.sqrt(P(r*r)+.8*r*r*U)
print('8.6 min',(lhs-mid).min(),'factor min',(mid-fr(r,U1)*fr(r2,U2)).min())
# 8.8 with La
R=np.linspace(1e-5,1-1e-6,20001)
for am,k in((.21,.63),(.23,.62)):
    w_=9
    for a in np.linspace(.01,am,8):
        for q in np.concatenate([np.linspace(.4,.99,60),np.linspace(.99,.99999,15)]):
            base=np.max(a*fr(R,0)-1.5*D2(q,R))
            for U in(.02,.2,.5,.8,1):
                w_=min(w_,(np.max(a*fr(R,U)-1.5*D2(q,R))-base)/(a*U)-k*q*q/(10-9*q))
    print('8.8 min',am,k,w_)
# cv,Cv
for lo,cb,CB,rh in((.2375,20/9,1.247,.375),(.27,13/6,1.175,.38)):
    v=np.linspace(lo,.4999,5000);cv=np.log((1-v)/v)/(1-2*v);Cv=1/(2*v*(1-v)*cv)
    print('cv',cv.max(),cb,'Cv',Cv.max(),CB,'rho^(4/c)',rh**(4/cb),'<=.172','eta',rh**4*((1-rh**2)*CB+rh**2),'<=.0242')
# hypercontractive product bounds and variance, L*: random functions on product of n<=4 marks
w=.172;b1=b2=b3=b4=9
def T(fv,vs,lam):
    n=len(vs);A=fv.reshape((2,)*n)
    for i,(v,la) in enumerate(zip(vs,lam)):
        m=np.array([1-v,v]);mean=np.tensordot(A,m,axes=(i,0));A=la*A+(1-la)*np.expand_dims(mean,i)
    return A.ravel()
for it in range(60000):
    n=rng.integers(1,5);k=rng.random()<.5;lo,rh=(.2375,.375)if k else(.27,.38)
    vs=np.where(rng.random(n)<.5,lo,rng.uniform(lo,1-lo,n));vs=np.where(rng.random(n)<.5,1-vs,vs)
    mu=np.array([np.prod([v if s else 1-v for v,s in zip(vs,S)]) for S in itertools.product((0,1),repeat=n)])
    F,Gf=[(rng.random(2**n)<rng.random()).astype(float) if rng.random()<.6 else rng.random(2**n)**rng.choice([1,4]) for _ in range(2)]
    X,Y=mu@F,mu@Gf
    if X*Y<=0:continue
    e=mu@(F*T(Gf,vs,[rh**2]*n));a=np.exp(rng.uniform(np.log(w),0));bb=w/a
    b1=min(b1,X**(1/(1+a))*Y**(1/(1+bb))-e)
    if a<.999 and bb<.999:b2=min(b2,e-X**(1/(1-a))*Y**(1/(1-bb)))
    tt=rng.uniform(.01,.999);b3=min(b3,e-X*(-np.log(1-tt*Y)+.0242*np.log(X))/(-np.log(1-tt)))
    vr=mu@(T(F,vs,[rh]*n)-X)**2;u=min(X,1-X);b4=min(b4,min(rh**2*X*(1-X),.861*(u**(500/293)-u*u))-vr)
print('upper',b1,'lower',b2,'L*',b3,'Var',b4)
