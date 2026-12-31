# (8.6) at S=0,2, concavity of f, and (8.9) for q in [.72,1]; Arb balls. The remaining steps of (8.6)-(8.8) are elementary (done by hand).
import flint
from flint import arb,fmpq,ctx;ctx.prec=100
Q=lambda a,b=1:arb(fmpq(a,b));H=Q(1,2);p32=lambda x:x*x.sqrt()
def rng(a,b):m=(a+b)/2;return arb(m,(b-a)/2*(1+1e-12)+1e-28)
def enh(t):
    u=t-Q(94,100);return u*0 if bool(u<=0) else u if bool(u>=0) else arb(0).union(arb(u.upper()))
P=lambda t:(1-t)*(Q(27,10)+50*enh(t)**2)
J0=lambda t:Q(349,1000)*t.sqrt()/(p32(1-t)+Q(8255,10**4)*p32(t))
def cover(f,a,b,name):
    st=[(a,b)];n=0;m=9
    while st:
        x,y=st.pop();n+=1;v=f(x,y)
        if bool(v>0):m=min(m,float(v.lower()));continue
        if y-x<1e-9:print(name,'FAILED',x,y,v);return
        c=(x+y)/2;st+=[(x,c),(c,y)]
    print(name,'proved, cells',n,'smallest lower bound',m)
def g86(S):
    e=(-Q(31,100)*S*arb(2).log()).exp()
    def f(x,y):
        T=rng(x,y);c=arb((x+y)/2);F=lambda t:-2*(p32(1-t)+p32(t)*e).log()-t*(P(t)+J0(t)*S)
        v=F(T)
        if bool(v>0):return v
        # derivative
        g=p32(1-T)+p32(T)*e;dg=Q(3,2)*(T.sqrt()*e-(1-T).sqrt());de=p32(1-T)+Q(8255,10**4)*p32(T);dd=Q(3,2)*(Q(8255,10**4)*T.sqrt()-(1-T).sqrt())
        dP=-(Q(27,10)+50*enh(T)**2)+100*(1-T)*enh(T);dJ=Q(349,1000)*(1/(2*T.sqrt()*de)-T.sqrt()*dd/de**2)
        d=-2*dg/g-P(T)-J0(T)*S-T*(dP+dJ*S);return F(c)+d*arb(0,(y-x)/2*(1+1e-12))
    return f
E=1e-4   # t<=E and (S=0) 1-t<=E by hand: -2 ln g >= 2(1-g) >= u(3-2 sqrt(E)-E), u=t or 1-t
print('ends:',3-2*E**.5-E>2.7+2*.349*E**.5*1.01,3-2*E**.5-E>2.88)
cover(g86(arb(0)),E,1-E,'(8.6) S=0');cover(g86(arb(2)),E,1-1e-12,'(8.6) S=2')
# last cell of S=2 near t=1: value at 1
print('S=2 at t=1:',(2*Q(62,100)*arb(2).log()-2*Q(349,1000)/Q(8255,10**4)).str(5))
# f(r)=r sqrt(P(r^2)) concave: 3P'+2tP''-t P'^2/P<0 on (0,1), multiplied by P
def conc(x,y):
    T=rng(x,y);u=enh(T);w=1-T;q=Q(27,10)+50*u*u;dq=100*u;d2=arb(100) if bool(T>Q(94,100)) else arb(0) if bool(T<Q(94,100)) else arb(50,50)
    p_=w*q;d1=-q+w*dq;dd=-2*dq+w*d2;return -(3*d1+2*T*dd)*p_+T*d1*d1
cover(conc,0.0,1.0,'f concave')
f=lambda r:r*P(r*r).sqrt()
def df(r):t=r*r;u=enh(t);d=-(Q(27,10)+50*u*u)+100*(1-t)*u;return P(t).sqrt()+t*d/P(t).sqrt()
def D2(q,r):return (q*(q/r).log() if bool(q>0) else arb(0))+((1-q)*((1-q)/(1-r)).log() if bool(q<1) else arb(0))
for am,k in ((Q(21,100),Q(63,100)),(Q(23,100),Q(62,100))):
    def g(l,h):
        L=arb(l);sg=lambda v:df(v)+Q(3,2)*(L-v)/(am*v*(1-v))
        lo,hi=.7072,l
        for _ in range(40):
            c=(lo+hi)/2
            if bool(sg(arb(c))>0):lo=c
            else:hi=c
        vm,vp=arb(lo-1e-9 if lo>.7072 else .7072),arb(min(hi+1e-9,l))
        if not (bool(sg(vm)>0) and (bool(sg(vp)<0) or hi+1e-9>=l)):return arb(-1)
        hh=arb(h);M=f(vm)-Q(3,2)*D2(L,vp)/am+k*hh*hh/(10-9*hh);
        if not bool(M>0):M=arb(1e-9)
        e=lambda q:q*q*(Q(27,10)-Q(19,10)*q*q);c1=[e(L)-M*M,e(hh)-M*M]
        fh=f(hh) if h<1 else arb(0);c2=Q(4,5)*L**4*(4*vm/hh-3)-2*f(vm)*(M-fh)
        r=c1[0]
        for x in (c1[1],c2):r=r if float(r.mid())<float(x.mid()) else x
        return r
    cover(g,.72,1.0,'(8.9) a<=%s'%am.str(3))
