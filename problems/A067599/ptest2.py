import gmpy2,sys,time
from gmpy2 import mpz
J=int(sys.argv[2]); jobs=[]
for line in open(sys.argv[1]):
    if not line.startswith("C"): continue
    _,m,E,o,j0=line.split(); m,E,o,j0=map(int,(m,E,o,j0))
    j=j0
    while j<2: j+=o
    while j<=J: jobs.append((j,m,E)); j+=o
jobs.sort(); n=0; t0=time.time()
for j,m,E in jobs:
    M=m-10; num=mpz(E)*mpz(10)**j+1; assert num%M==0
    p=num//M
    if len(str(p))!=j-1: continue
    n+=1
    if gmpy2.is_prime(p,2): print("PRP!",m,E,j,flush=True)
print("jobs",len(jobs),"valid",n,time.time()-t0)
