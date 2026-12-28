import sys,time,gmpy2
from gmpy2 import mpz
for s in sys.argv[1:]:
    n,q=map(int,s.split(','))
    t=time.time()
    N=(mpz(10)**n-1)//(mpz(10)**(n//q)-1)
    td=[p for p in (3,7,11,13,17,19,23,29,31,37) if N%p==0]
    r=gmpy2.powmod(2,N-1,N)
    print(n,q,'digits',len(str(N)) if n<20000 else gmpy2.num_digits(N),'smalldiv',td,'Fermat2', 'COMPOSITE' if r!=1 else 'PRP', round(time.time()-t,1),'s',flush=True)
