# compute z_n - 2 (root of g_0, odd n) 2-adically via Newton from W_n in z, using exact rationals
import sys
sys.argv=['x']; exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'_W.py')).read())
from fractions import Fraction as F
def v2(q):
    q=F(q)
    if q==0: return 10**9
    a,b=q.numerator,q.denominator;c=0
    while a%2==0:a//=2;c+=1
    while b%2==0:b//=2;c-=1
    return c
PREC0=60
res={}
for n in range(3,200,2):
    PREC=2*n+80
    c=W(n)  # in s; z=4s -> s=z/4
    cz=[F(a,4**j) for j,a in enumerate(c)]
    f=lambda z: sum(a*z**j for j,a in enumerate(cz))
    fp=lambda z: sum(j*a*z**(j-1) for j,a in enumerate(cz) if j)
    z=F(2)
    for it in range(14):
        z=z-f(z)/fp(z)
        # truncate 2-adically: keep rational but reduce size: round mod 2^PREC
        num,den=z.numerator,z.denominator
        # den odd part invert mod 2^(PREC+20)
        e=v2(F(1,den)) if False else 0
        dv=0
        while den%2==0: den//=2; dv+=1
        M=2**(PREC+dv+10)
        z=F((num*pow(den,-1,M))%M, 2**dv)
    d=z-2; fv=v2(d); u=(d/2**fv); uu=(u.numerator*pow(u.denominator,-1,2**20))%2**20
    res[n]=(fv,uu)
coll=[(m,n,res[m],res[n]) for m in res for n in res if m<n and res[m][0]==res[n][0]]
print('check v(z_n-2)=n+1-v(n+1):',all(res[n][0]==n+1-v2(n+1) for n in res))
print('collisions in valuation (m,n,(v, unit part of z-2 mod 2^20)):',coll[:20])
for m,n,a,b in coll:
    d=(a[1]-b[1])%2**20; vv=0
    while d%2==0 and vv<20: d//=2; vv+=1
    print(m,n,'m mod 32=',m%32,'units differ at bit',vv)
