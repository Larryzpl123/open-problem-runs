import gmpy2, sys, time
from sympy import isprime, factorint
for n in map(int, sys.argv[1:]):
    t=time.time(); F=gmpy2.mpz(1)<<(1<<n); F+=1
    s=gmpy2.digits(F).encode(); del F
    ds=sum((d-48)*s.count(bytes([d])) for d in range(48,58)); L=len(s); del s
    print(f"n={n} digits={L} digitsum={ds} prime={isprime(ds)} factors={factorint(ds)} ({time.time()-t:.0f}s)",flush=True)
