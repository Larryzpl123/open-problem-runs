# Section 9: one-coordinate inequality for the bound Var <= .861(u^(500/293)-u^2), reduced by hand to two variables r, t=s0^(2-2theta) in [0,1]
# (1-sg)(D1-t(1+r))^2/(sqrt(1-t)+sqrt(r^k-t r^2))^2 + (1-sg/a)t >= g(r,p0),  k=500/293, D1=(1-r^k)/(1-r), g second divided difference at the smaller p0
from flint import arb,fmpq,ctx;ctx.prec=200
Q=lambda a,b=1:arb(fmpq(a,b));k=Q(500,293);a=Q(861,1000)
pw=lambda x:arb(0) if bool(x==0) else (k*x.log()).exp()
D1=lambda r:(1-pw(r))/(1-r) if bool(r<1) else k
sqp=lambda x:arb(0) if bool(x<=0) else arb(x.upper()).sqrt()
def run(sg,p0):
    g=lambda r:(p0+(1-p0)*pw(r)-pw(p0+(1-p0)*r))/(p0*(1-p0)*(1-r)**2)
    st=[(0.,1.,0.,1.)];n=0;m=9
    while st:
        r1,r2,t1,t2=st.pop();n+=1;R1,R2,T1,T2=map(arb,(r1,r2,t1,t2))
        lo,hi=D1(R1)-T2*(1+R2),D1(R2)-T1*(1+R1);nu=lo*lo if bool(lo>0) else hi*hi if bool(hi<0) else arb(0)
        den=sqp(1-T1)+sqp(pw(R2)-T1*R1*R1)
        v=(1-sg)*(nu/den**2 if bool(den>0) else arb(0))+(1-sg/a)*T1-g(R1)
        if bool(v>=0):m=min(m,float(v.lower()));continue
        if max(r2-r1,t2-t1)<1e-9:print('FAILED',r1,r2,t1,t2,v.str(5));return
        if r2-r1>t2-t1:c=(r1+r2)/2;st+=[(r1,c,t1,t2),(c,r2,t1,t2)]
        else:c=(t1+t2)/2;st+=[(r1,r2,t1,c),(r1,r2,c,t2)]
    print('proved for sigma',sg.str(6),'p0',p0.str(6),'boxes',n,'smallest lower bound',m)
run(Q(1444,10**4),Q(27,100));run(Q(140625,10**6),Q(2375,10**4))
# constants of the product estimates
def con(v,rho,cb,Cb):
    c=((1-v)/v).log()/(1-2*v);C=1/(2*v*(1-v)*c);w=(4/cb*rho.log()).exp()
    print(bool(c<=cb),bool(C<=Cb),bool(w<=Q(172,1000)),bool(rho**4*((1-rho**2)*Cb+rho**2)<=Q(242,10**4)))
con(Q(2375,10**4),Q(375,1000),Q(20,9),Q(1247,1000));con(Q(27,100),Q(38,100),Q(13,6),Q(1175,1000))
