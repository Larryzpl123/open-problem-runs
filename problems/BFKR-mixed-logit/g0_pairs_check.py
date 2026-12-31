import sys
sys.argv=['x']; exec(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'_W.py')).read())
from fractions import Fraction as F
def v2i(a):
    c=0
    while a%2==0: a//=2;c+=1
    return c
NMAX=820
f=lambda n: n+1-v2i(n+1)
odd=range(3,NMAX,2)
pairs=[(m,n) for m in odd for n in odd if m<n and f(m)==f(n)]
need=sorted({x for p in pairs for x in p})
print('pairs',len(pairs),'need',len(need),flush=True)
# 2-adic Newton with integers mod 2^K in z: W_n(z/4) * 4^d is integer poly in z
Z={}
for n in need:
    c=W(n); d=len(c)-1
    cz=[a*4**(d-j) for j,a in enumerate(c)]   # 4^d W(z/4)
    K=3*n+100; M=2**K
    # Newton in Z_2 on root near 2: z=2+2^f*u ; do Newton iterations with rationals mod 2^K carefully using exact Fractions but reduced
    z=F(2)
    for it in range(40):
        fz=sum(a*z**j for j,a in enumerate(cz)); fpz=sum(j*a*z**(j-1) for j,a in enumerate(cz) if j)
        z=z-fz/fpz
        num,den=z.numerator,z.denominator; dv=0
        while den%2==0: den//=2; dv+=1
        MM=2**(K+dv)
        z=F((num*pow(den,-1,MM))%MM,2**dv)
        if it>8 and fz!=0:
            vf=v2i(fz.numerator)-v2i(fz.denominator) if fz else 10**9
            if vf>K//2: break
    Z[n]=z
    print(n,flush=True,end=' ')
print()
for m,n in pairs:
    d=Z[m]-Z[n]; vd=v2i(d.numerator)-v2i(d.denominator)
    print('pair',m,n,'f=',f(m),'v(z_m - z_n)=',vd, 'excess',vd-f(m))
