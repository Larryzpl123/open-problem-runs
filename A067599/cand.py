import numpy as np, sys, math, pickle
from sympy.ntheory import n_order, discrete_log
from math import gcd
N=int(sys.argv[1])
spf=np.zeros(N+1,dtype=np.int32)
for p in range(2,int(N**0.5)+1):
    if spf[p]==0:
        idx=np.arange(p*p,N+1,p); sub=spf[idx]; spf[idx[sub==0]]=p
def fac(n):
    f=[]
    while n>1:
        p=int(spf[n]) or n; e=0
        while n%p==0: n//=p; e+=1
        f.append((p,e))
    return f
def enc(f): return int(''.join(f"{p}{e}" for p,e in f))
out=[]
for m in range(11,N+1,2):
    if m%5==0: continue
    f=fac(m)
    E=enc(f); M=m-10
    if not (8*E < M <= 110*E): continue
    if gcd(E,M)!=1: continue
    out.append((m,E,f))
print(len(out))
pickle.dump(out,open(f'cands_{N}.pkl','wb'))
