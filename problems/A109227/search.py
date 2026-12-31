import gmpy2, sys, time
from sympy import primerange
import numpy as np
N0,N1,W,K=map(int,sys.argv[1:5]); log=open(f"a109b_{K}.log","a")
P=list(primerange(2, 100000)); SP=np.array(list(primerange(7,100000)),dtype=np.int64)
res=np.ones(len(SP),dtype=np.int64); x=gmpy2.mpz(1); last=P[0]; t=time.time(); cnt=0
for n in range(2,N1+1):
    p=P[n-1]; g=p-last; last=p; x=x*gmpy2.mpz(10)**g+1
    res=(res*np.array([pow(10,g,int(q)) for q in SP],dtype=np.int64)+1)%SP
    if n<N0 or n%3==0 or (res==0).any(): continue
    cnt+=1
    if cnt%W!=K: continue
    r=gmpy2.is_fermat_prp(x,2)
    log.write(f"n={n} p_n={p} prp={int(r)} t={time.time()-t:.0f}\n"); log.flush()
    if r: open("hits.txt","a").write(f"PRP n={n} p_n={p} bpsw={gmpy2.is_strong_bpsw_prp(x)}\n")
