# Rigorous-check script for: f(n) := Gamma_n(-1/2) != 0 for all n >= 4.
# f(n) = sum_k k!S(n,k) (-sqrt3)^(n-k) u^(k-1),  u=(sqrt3+1)/2, v2(u)=-1/2.
# Tail k>=14 has v2 >= 3/2 (Theorem 1 hull bound H(i) >= i-1-log2 i).
# Head R(n) mod pi^3 depends only on n mod 128 for n>=8 (j^n mod 2^8, 3^m mod 2^8 periods).
from fractions import Fraction as Fr
from math import comb, log2
def v2int(a):
    if a==0: return 10**9
    c=0
    while a%2==0: a//=2;c+=1
    return c
def v2q(q):
    q=Fr(q); 
    return 10**9 if q==0 else v2int(q.numerator)-v2int(q.denominator)
class Z3:  # a + b sqrt3, rationals
    def __init__(s,a,b=0): s.a=Fr(a); s.b=Fr(b)
    def __add__(s,o): return Z3(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return Z3(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return Z3(s.a*o.a+3*s.b*o.b, s.a*o.b+s.b*o.a)
    def v(s):
        N=s.a*s.a-3*s.b*s.b
        return Fr(v2q(N),2) if N!=0 else 10**9
def kS(n,k): return sum((-1)**(k-j)*comb(k,j)*j**n for j in range(k+1))
U=Z3(Fr(1,2),Fr(1,2)); R3=Z3(0,-1)
def pw(x,e):
    r=Z3(1)
    for _ in range(e): r=r*x
    return r
# exact f via delta recurrence
d=[1]; f={1:1}
for n in range(2,700):
    g=d; m=n-1
    d=[(j+1)*(g[j] if j<len(g) else 0)+((m+1-2*j)*g[j-1] if 1<=j<=len(g) else 0) for j in range(n//2+1)]
    while d[-1]==0: d.pop()
    f[n]=sum((-1)**j*x for j,x in enumerate(d))
# 1) tail bound inequality i/2 - log2 i >= 5/2 for i>=13 (i/2-log2 i increasing for i>=3)
assert all(i/2-log2(i)>=2.5 for i in range(13,5000))
# 2) head vs exact: v(f - R) >= 3/2
for n in range(4,260):
    R=Z3(0)
    for k in range(1,min(n,13)+1):
        R=R+Z3(kS(n,k))*pw(R3,n-k)*pw(U,k-1)
    assert (Z3(f[n])-R).v()>=Fr(3,2), n
# 3) periodicity ingredients: j^n mod 2^8 and 3^m mod 2^8
for j in range(14):
    for n in range(8,8+300): assert pow(j,n,256)==pow(j,n+64,256)
# 4) f(n) mod 4 over one full period and small n
bad=[n for n in range(4,8+128+2) if (f[n]%4==0)]
print('n in [4,137] with 4 | f(n):',bad)
print('v2 f even:',{v2int(f[n]) for n in range(4,700,2)},' odd:',{v2int(f[n]) for n in range(5,700,2)})
