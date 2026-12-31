# Float checks of section 12: (12.2) on a fine grid, and adversarial search for (12.3)
import numpy as np,time
s=.593675;p=1-s;eta=.0565;l=np.log(2);b0=.0005;W=.90235;w=.77;c=.07435;lam=1+c-W;la=lam/(1-w/2);k=.2
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
h=lambda x:-xl(x)-xl(1-x)
J=lambda a,b:xl(a+b)-xl(a)-xl(b)
def expr(t,d,mu,de):
    f=lambda x:de+(1-de)*x; D=lambda x:h(f(x))-h(x); Hd=float(h(de));Ds=float(D(.5))
    H=1-s*(2*t+d)+mu*t;R=1-.13-.4205+.13*t/b0+.4205*d/s
    G=(1-2*t)*Hd+2*t*Ds-(.0001348 if de else 0)
    return H*h(f(p*t/H))+2*t*(s-mu)*Ds+(s*d+mu*t)*Hd+mu*(Hd-Ds)+mu*J(d,t)+l*t*d/R-(p+eta)*h(t)-(1-la/2)*D(t)-la/2*G
rng=np.random.default_rng(0)
def grid(tl,th,de,A,B):
    m=9
    for mu in np.linspace(0,b0,6):
        t=np.concatenate([np.geomspace(max(tl,1e-9),th,1500),np.linspace(max(tl,1e-9),th,1500)])
        d=np.concatenate([[0],np.geomspace(1e-9,1,1200)])
        T,D=np.meshgrid(t,d);ok=2*T+D<=1
        m=min(m,(np.where(ok,(A+B*mu)-expr(T,D,mu,de)/T,9)).min())
    return m
print('lambda0',la,'lambda',lam)
print('zero noise, all t: min margin',grid(0,.5,0,.144561,.068))
print('active noise inside [.10,.16]:',grid(.10,.16,.00064,.144010,.12))
print('zero noise outside vs .143995:',grid(0,.10,0,.143995,0),grid(.16,.5,0,.143995,0))
ga=.267;N=.775+.75;sig=.0344;C=2*N*s-.775-1+ga*(c-sig)-1e-6;A0=w/2*.144561+(1-w/2)*.144010
print('A0',A0,'slope',w/2*.068+(1-w/2)*.12)
Dxy=lambda x,y:x*h(y)+y*h(x)-h(x*y)
Ax=lambda x:C*h(x)-2*ga*(A0-sig*l)*np.minimum(x,1-x)
def gap(q,wt):
    u=np.minimum(q,1-q);b=wt@u;DD=np.maximum(Dxy(q,q),0);r=np.sqrt(DD)
    H=q>.994;hi=(q>.55)&~H
    co=np.where(H,1.0199,np.where(hi,.7739,.657));sq=(wt@(co*r))**2/(1-s*s)
    Y=max(1.92*b*b,(sq-3*p*.169*(wt[H]@u[H]))/.972)
    return (Y+wt@Ax(q)-N*wt@Dxy(q[:,None],q[None,:])@wt-2*ga*.1*b*b)/b
def make(z,n):
    a=10**z[:n];a=np.minimum(a,.5);side=z[n:2*n]>0;q=np.where(side,1-a,a);q[0]=min(a[0],.3);q[1]=1-min(a[1],.3)
    w_=10**z[2*n:3*n];w_[:2]=0
    rem=1-w_.sum();w1=(s-w_@q-rem*q[0])/(q[1]-q[0]);w_[1]=w1;w_[0]=rem-w1
    if (w_<0).any():return
    if w_@np.minimum(q,1-q)>b0:return
    return q,w_
best=9;T=time.time();n=5;cnt=0
while time.time()-T<70:
    z=np.concatenate([[rng.uniform(-9,-3),rng.uniform(-9,-3)],rng.uniform(-4,-.3,n-2),rng.normal(size=n),rng.uniform(-9,-3,n)])
    M=make(z,n)
    if M is None:continue
    v=gap(*M);sc=.6
    for _ in range(400):
        y=z+rng.normal(size=3*n)*sc*(rng.random(3*n)<.4);M=make(y,n)
        if M is None:continue
        a=gap(*M);cnt+=1
        if a<v:v,z=a,y
        else:sc=max(sc*.985,.01)
    if v<best:best=v;q,wt=make(z,n);print('(12.3) gap/b %.6f b=%.3g'%(v,wt@np.minimum(q,1-q)),q.round(5),wt.round(6),flush=True)
print('evals',cnt)
