import random
from sympy import isprime
# independent: for n in [1,20000] exhaustive, plus 2000 random n in [1e9,1.5e9], confirm a prime k(n-k)+1 exists
zeros=[n for n in range(1,20001) if not any(isprime(k*(n-k)+1) for k in range(1,n//2+1))]
print("zeros<=20000:",zeros)
random.seed(1); mx=0
for _ in range(2000):
    n=random.randrange(10**9,15*10**8)
    k=next(k for k in range(1,n//2+1) if isprime(k*(n-k)+1)); mx=max(mx,k)
print("random sample ok, max first k",mx)
