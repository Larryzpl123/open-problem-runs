# (12.3): scalar checks and the closing two-variable inequality, Arb balls. The reduction to these is as in section 12, re-derived by hand.
from flint import arb,fmpq,ctx;ctx.prec=100
Q=lambda a,b=1:arb(fmpq(a,b));l=arb(2).log();s=Q(593675,10**6);p=1-s;ga=Q(267,1000);c=Q(7435,10**5);sg=Q(344,10**4);N=Q(1525,1000);b0=Q(5,10**4)
C=2*N*s-Q(775,1000)-1+ga*(c-sg)-Q(1,10**6);A0=Q(144222135,10**9);ka=2*ga*(A0-sg*l);print('C',C.str(8),'kappa',ka.str(8))
def rng(a,b):m=(a+b)/2;return arb(m,(b-a)/2*(1+1e-12)+1e-28)
xl=lambda x:x*x.log() if bool(x>0) else arb(0);h=lambda x:-xl(x)-xl(1-x)
def hr(a,b):   # h on [a,b] by monotonicity
    v=h(arb(a)).union(h(arb(b)));return v.union(l) if a<=.5<=b else v
def hou(a,b):return (h(arb(a))/arb(a)).union(h(arb(b))/arb(b))     # h(u)/u is decreasing
def cover(f,a,b,name):
    st=[(a,b)];n=0;m=9
    while st:
        x,y=st.pop();n+=1;v=f(x,y)
        if bool(v>=0):m=min(m,float(v.lower()));continue
        if y-x<1e-10*y:print(name,'FAILED',x,y,v);return
        z=(x+y)/2;st+=[(x,z),(z,y)]
    print(name,'proved, cells',n,'smallest lower bound',m)
def D(a,b):T=rng(a,b);return 2*T*hr(a,b)-hr(max(0.,a*a),b*b)
cover(lambda a,b:(Q(867,1000)*(arb(a) if b<=.5 else 1-arb(b)))**2-D(a,b),.45,.5,'x<=.867b, left');cover(lambda a,b:(Q(867,1000)*(1-arb(b)))**2-D(a,b),.5,.55,'x<=.867b, right')
cover(lambda a,b:C*hr(a,b)-ka*(arb(b) if b<=.5 else 1-arb(a) if a>=.5 else Q(1,2)),.45,.55,'A>=0 on J')
e=1e-12
# left part: sqrt D <= t ; right part with u=1-t: D <= t^2(1-t)(1+.387t^2)
cover(lambda a,b:C*hou(a,b)-ka-8*b0,e,.45,'8 b0 sqrt D<=A, left')
cover(lambda a,b:Q(9,100)*(C*hou(a,b)-ka)-b0,e,.45,'b0 D<=.09 u A, left')
def Dr(a,b):U=rng(a,b);t=1-U;return t*t*(1+Q(387,1000)*t*t)   # D/u
cover(lambda a,b:(C*hou(a,b)-ka)-8*b0*(Dr(a,b)/arb(a)).sqrt(),.006,.45,'8 b0 sqrt D<=A, right')
cover(lambda a,b:Q(53,100)*arb(a)*(C*hou(a,b)-ka)-b0*Dr(a,b),.006,.45,'b0 D<=.53 u A, right')
cover(lambda a,b:(C-2*N*Q(1223,1000)*b0)*hou(a,b)-ka-3*p*Q(169,1000),e,.006,'H part')
print('u<=1e-12: ratios h(u)/u only grow')
# coefficients of the second bound
g=p-Q(3,2)*b0;w=Q(972,1000)*Q(27,10);d=Q(1694,1000);v=1-d*Q(6,1000)
co=lambda X:g*(w*(1+X)/(1+Q(387,1000)*X*X)).sqrt()
print('coefficients',bool(co(arb(0))>=Q(657,1000)),bool(g*(v/Q(994,1000))*(w*d*(1+v)/Q(1387,1000)).sqrt()>=Q(10199,10**4)))
cover(lambda a,b:co(rng(a,b))-Q(657,1000)*(1-Q(1,10**9)),0.0,.55,'coefficient .657');cover(lambda a,b:co(rng(a,b))-Q(7739,10**4),.55,.994,'coefficient .7739')
def dv(a,b):   # .169 - divergence per eps; t=(d-1)eps/(1-d eps), ln(1+t)<=t
    E=arb(b);t=(d-1)*E/(1-d*E);return Q(169,1000)+d.log()-(d-1)/(1-d*E)
print('divergence .169 (crude)',dv(0,.006).str(6))
def dv2(a,b):
    E=rng(a,b);t=(d-1)*E/(1-d*E);k=(d-1)/(1-d*E);return Q(169,1000)+d.log()-(1-E)*k*(1-t/2+t*t/3)
cover(dv2,0.0,.006,'divergence .169')
print('Y>=1.92b^2:',bool(Q(1935,1000)*(p-b0)**2/(p*(p+3*b0))>=Q(192,100)),' .028Y pays:',bool(Q(28,1000)*Q(192,100)>=2*ga/10),' .972*1.92>=1.86:',bool(Q(972*192,10**5)>=Q(186,100)))
z1=1/(1-s*s);a=Q(657,1000);b=Q(7739,10**4)-a;f=Q(10199,10**4)
print('difference coefficients',bool(N-a*a*z1<=Q(86,100)),bool(2*a*b*z1>=Q(235,1000)),bool(2*a*f*z1>=Q(206,100)),bool(2*N-2*a*f*z1<=Q(99,100)),bool(2*N-2*a*f*z1-2*b*f*z1<=Q(62,100)),bool(f*f*z1-N>=Q(81,1000)))
st=[(0.,.5,0.,1.)];n=0;m=9
while st:
    t1,t2,z1_,z2=st.pop();n+=1;T,Z=rng(t1,t2),rng(z1_,z2)
    q=arb((Q(99,100)-Q(37,100)*arb(z1_)-Q(206,100)*arb(t1)).upper());q=q*q if bool(q>0) else arb(0)
    w_=(Q(333,100)*(1-Z)+Q(137,100)*Z)**2-Q(86,100)*(1+arb(t2))**2+Q(235,1000)*arb(z1_)-q/Q(324,1000)
    if bool(w_>=0):m=min(m,float(w_.lower()));continue
    if t2-t1<1e-7:print('FAILED',t1,z1_,w_);break
    if t2-t1>(z2-z1_):x=(t1+t2)/2;st+=[(t1,x,z1_,z2),(x,t2,z1_,z2)]
    else:x=(z1_+z2)/2;st+=[(t1,t2,z1_,x),(t1,t2,x,z2)]
print('case r>=2x: rectangles',n,'smallest lower bound',m)
print('case r<2x:',bool(N*(Q(867,1000)**2+Q(1,4))<Q(186,100)),bool(N*(4*Q(867,1000)+1)<8),bool(Q(103,100)>=Q(86*867,10**5)),bool(8-Q(99,200)>=Q(86,100)*4*Q(867,1000)))
