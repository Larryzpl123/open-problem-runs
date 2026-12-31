# (7.1) on [0,1/2] and (12.2) for all (t,d,mu), Arb balls. Reductions as in sections 7 and 12 of the note, re-derived by hand.
import flint
from flint import arb,fmpq,ctx;ctx.prec=100
Q=lambda a,b=1:arb(fmpq(a,b));l=arb(2).log();s=Q(593675,10**6);p=1-s;eta=Q(565,10**4);b0=Q(5,10**4)
def H_(a,b):a,b=arb(a),arb(b);return arb((a+b)/2,(b-a)/2*1.0000001+arb(2)**-90)
def rng(a,b):m=(a+b)/2;return arb(m,(b-a)/2*(1+1e-12)+1e-28)
def xl(x):
    if bool(x>0):return x*x.log()
    u=arb(x.upper());return arb(0) if bool(u<=0) else (lambda v:v.union(arb(0)))(u*u.log()) if bool(u<Q(1,3)) else arb(-.5,.5)
h=lambda x:-xl(x)-xl(1-x)
dh=lambda x:((1-x)/x).log()
def cover(f,df,a,b,name):   # f>0 on [a,b]; f natural, df derivative
    st=[(a,b)];n=0;m=9
    while st:
        x,y=st.pop();n+=1;X=rng(x,y);v=f(X)
        if not bool(v>0) and x>0:c=(x+y)/2;v=f(arb(c))+df(X)*arb(0,(y-x)/2*(1+1e-12))
        if bool(v>0):m=min(m,float(v.lower()));continue
        if y-x<1e-13:print(name,'FAILED at',x,y);return
        c=(x+y)/2;st+=[(x,c),(c,y)]
    print(name,'proved, cells',n,'smallest lower bound',m)
# (7.1)
de=Q(64,10**5);F=lambda x:de+(1-de)*x;Hd=h(de);Ds=h(F(Q(1,2)))-h(Q(1,2));k=Q(1,5)
f=lambda x:h(F(x))-h(x)-((1-2*x)*Hd+2*x*Ds-Q(1348,10**7))+k*(h(x)-2*l*x)
df=lambda x:(1-de)*dh(F(x))-(1-k)*dh(x)+2*Hd-2*Ds-2*k*l
cover(f,df,0.0,.5,'(7.1)')
# (12.2) zero noise, divided by t: rectangles in (t,d), mu replaced by b0 where its coefficient is positive
phi1=lambda x:arb(0) if bool(x==0) else -(1-x)*(1-x).log()/x if not bool(x==1) else arb(0)   # = 1 - x/2 - ... decreasing
def phi(X):
    a,b=arb(X.lower()),arb(X.upper());hi=phi1(a) if bool(a>1e-9) else arb(1);lo=phi1(b) if bool(b>1e-9) else arb(1)-1e-9
    return lo.union(hi)
def psi_hi(x):return x*(1+1/x).log() if bool(x>0) else arb(0)
def test(t1,t2,d1,d2,target):
    T,D=rng(t1,t2) if t1>0 else arb(t2).union(arb(0)),rng(d1,d2);W=1-s*(2*T+D);
    if not bool(W>0):return None
    q=p*T/W
    if not bool(q<1):return None
    qlo,qhi=(p*arb(t1)/(1-s*(2*arb(t1)+arb(d1)))),(p*arb(t2)/(1-s*(2*arb(t2)+arb(d2))))
    t_=arb(t2);r=1-Q(13,100)-Q(4205,10**4)+Q(13,100)*arb(t1)/b0+Q(4205,10**4)*arb(d1)/s
    ps=(1+t_*0+0) if t1==0 else psi_hi(arb(d2)/arb(t1))
    if t1==0:ps=arb(1)
    # psi<=1; phi decreasing
    v=p*((1-s*(2*arb(t1)+arb(d1)))/p).log()+(eta-b0)*t_.log()+p*(phi1(qlo) if bool(qlo>0) else arb(1))-(p+eta)*(phi1(t_))+b0*(-(1-qhi).log()+(t_+d2).log()+ps)+l*arb(d2)/r
    return v-target
def rect(t0,t3,target,name):
    st=[(t0,t3,0.0,1.0)];n=0;m=-9
    while st:
        a,b,c,d=st.pop()
        if 2*a+c>=1:continue
        n+=1;v=None
        b2,d2=min(b,(1-c)/2+1e-15),min(d,1-2*a+1e-15);v=test(a,b2,c,d2,target)
        if v is not None and bool(v<=0):m=max(m,float(v.upper()));continue
        if b-a<1e-9 and d-c<1e-9:print(name,'FAILED',a,b,c,d,v);return
        if (b-a)*3>(d-c) and b-a>1e-9:x=(a+b)/2;st+=[(a,x,c,d),(x,b,c,d)]
        else:x=(c+d)/2;st+=[(a,b,c,x),(a,b,x,d)]
    print(name,'proved, rectangles',n,'closest',m)
rect(0.0,.10,Q(143995,10**6),'(12.2) t<=.10');rect(.16,.5,Q(143995,10**6),'(12.2) t>=.16');
# window [.10,.16]: reduction to d=0
def window(nm,de,g0,A_,B_):
    F=lambda x:de+(1-de)*x
    la=(1+Q(7435,10**5)-Q(90235,10**5))/(1-Q(77,200))
    f1=F(p*Q(1,10)/(1-s*2*Q(1,10)+b0*Q(1,10)));D2=(de*(de/f1).log() if nm!='zero noise' else arb(0))+(1-de)*((1-de)/(1-f1)).log();print('d-derivative dominated:',bool(s*D2>=Q(15,1000)+b0*l/Q(13,100)),'small term:',bool(-b0*(1-(-Q(15,1000)/b0).exp()).log()<1e-12))
    Hd=h(de) if nm!='zero noise' else arb(0);Ds=h(F(Q(1,2)))-h(Q(1,2)) if nm!='zero noise' else arb(0);slack=Q(1,10**12)
    def ex(t,mu,need=True):
        H=1-2*s*t+mu*t;u=p*t/H;fu=F(u);G=(1-2*t)*Hd+2*t*Ds-g0;Dt=h(F(t))-h(t);A,B=A_,B_
        v=(A+B*mu-slack)*t-(H*h(fu)+2*t*(s-mu)*Ds+mu*t*Hd+mu*(Hd-Ds)-(p+eta)*h(t)-(1-la/2)*Dt-la/2*G)
        if not need:return v,None,None
        gH=h(fu)-u*(1-de)*dh(fu)   # d/dH of H h(F(pt/H))
        dt=(A+B*mu-slack)-(gH*(mu-2*s)+p*(1-de)*dh(fu)+2*(s-mu)*Ds+mu*Hd-(p+eta)*dh(t)-(1-la/2)*((1-de)*dh(F(t))-dh(t))-la/2*(2*Ds-2*Hd))
        dm=B*t-(gH*t-2*t*Ds+t*Hd+Hd-Ds);return v,dt,dm
    st=[(.10,.16,0.0,.0005)];n=0;m=9;bad=0
    e_=1e-15
    while st:
        a,b,c,d=st.pop();n+=1;T,M=rng(a,b),rng(c,d);v,dt,dm=ex(T,M);x,y=(a+b)/2,(c+d)/2
        w=ex(arb(x),arb(y),False)[0]+dt*arb(0,(b-a)/2+e_)+dm*arb(0,(d-c)/2+e_)
        if bool(w>=0):m=min(m,float(w.lower()));continue
        if b-a<1e-8:bad=1;print('window FAILED',nm,a,b,c,d,w,ex(arb(x),arb(y),False)[0]);return
        if (b-a)*float(abs(dt).upper())>(d-c)*float(abs(dm).upper()):st+=[(a,x,c,d),(x,b,c,d)]
        else:st+=[(a,b,c,y),(a,b,y,d)]
    print('(12.2) in the window, '+nm+'','failed' if bad else 'proved','cells',n,'smallest lower bound',m)
window('zero noise',arb(0),arb(0),Q(144561,10**6),Q(68,1000))
window('active noise',de,Q(1348,10**7),Q(144010,10**6),Q(12,100))
