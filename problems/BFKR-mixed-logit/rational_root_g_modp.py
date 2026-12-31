from fractions import Fraction as Fr
from math import lcm
from sympy import primerange
N=2000  # need N > 2*(300-1)
d=[1]; G={1:Fr(1)}
for n in range(2,N):
    g=d; m=n-1
    d=[(j+1)*(g[j] if j<len(g) else 0)+((m+1-2*j)*g[j-1] if 1<=j<=len(g) else 0) for j in range(n//2+1)]
    while d[-1]==0: d.pop()
    G[n]=sum(Fr(-1,4)**j*x for j,x in enumerate(d))
print('g(n)=0 for n<%d:'%N,[n for n in G if G[n]==0])
M=1; info=[]
for p in primerange(5,60):  # periodicity + bad classes table
    P=2*(p-1)
    z=lambda n:(G[n].numerator%p==0)
    # verify periodicity empirically too
    assert all(z(n)==z(n+P) for n in range(1,N-P))
    bad=sorted({n%P for n in range(1,P+1) if z(n)})
    info.append((p,P,bad)); M=lcm(M,P)
for x in info: print(x)
# CRT intersection of bad classes
cands={0:None}
res=[r for r in range(lcm(*[x[1] for x in info[:6]])) if all(r%x[1] in x[2] for x in info[:6])]
print('mod',lcm(*[x[1] for x in info[:6]]),'survivors:',res[:20],len(res))

# ---- L = lcm(p-1) over primes p < 300 whose only zero class mod p-1 is n = 4
L=1;used=[]
for p in primerange(5,300):
    P=2*(p-1)
    bad={n%(p-1) for n in range(1,P+1) if G[n].numerator%p==0}
    if bad=={4%(p-1)}: L=lcm(L,p-1); used.append(p)
print(len(used),'primes with only class 4; L =',L, 'digits',len(str(L)))
