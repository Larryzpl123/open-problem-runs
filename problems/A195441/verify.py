from sympy import bernoulli, binomial, Rational, primerange, factorint
from math import lcm
def a_exact(n):
    N=n+1; L=1
    for k in range(1,N+1):
        L=lcm(L,(binomial(N,k)*bernoulli(N-k)).q)
    return L
def sp(n,p):
    s=0
    while n: s+=n%p; n//=p
    return s
def a_formula(n):
    r=1; m=n+1; B=(n+2)//(2+(n%2))
    for p in primerange(2,B+1):
        if sp(m,p)>=p: r*=p
    return r
seq=[1,1,2,1,6,2,6,3,10,2,6,2,210,30,6,3,30,10,210,42,330,30,30,30,546,42]
assert [a_exact(i) for i in range(len(seq))]==seq
for n in range(400): assert a_exact(n)==a_formula(n),n
rad=lambda m: __import__('math').prod(factorint(m))
print([n for n in range(1,3000) if a_formula(n-1)==rad(n+1)])
# note sympy bernoulli(1) convention check
print(bernoulli(1))
