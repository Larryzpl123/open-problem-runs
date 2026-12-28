import sys,math,time
from sympy import primerange, factorint
B=int(float(sys.argv[1])); P=[p for p in primerange(3,int(sys.argv[2])) if p!=5]; LIM=int(sys.argv[3])
H=1
for q in primerange(2,LIM+1):
    qq=q
    while qq*q<=LIM: qq*=q
    H*=qq
Hf=list(factorint(H).items())
res=[]; cnt=[0]
def check(m,E):
    M=m-10
    if M%5==0 or math.gcd(E,M)!=1: return
    if pow(10,H,M)!=1: return
    o=H
    for q,e in Hf:
        for _ in range(e):
            if pow(10,o//q,M)==1: o//=q
            else: break
    if o>10**7: return
    t=(-pow(E,-1,M))%M
    if pow(t,o,M)!=1: return
    s=math.isqrt(o)+1; tab={}; x=1
    for i in range(s): tab.setdefault(x,i); x=x*10%M
    g=pow(pow(10,s,M),-1,M); y=t
    for jj in range(s+1):
        if y in tab:
            sol=(jj*s+tab[y])%o; print("C",m,E,o,sol,flush=True); return
        y=y*g%M
def rec(i,m,s):
    if m>10 and s:
        E=int(s); M=m-10
        if 5*E<M<=200*E: cnt[0]+=1; check(m,E)
    for k in range(i,len(P)):
        p=P[k]
        if m*p>B: break
        mm=m*p; e=1
        while mm<=B:
            rec(k+1,mm,s+f"{p}{e}"); mm*=p; e+=1
t0=time.time(); rec(0,1,""); print("count",cnt[0],time.time()-t0)
