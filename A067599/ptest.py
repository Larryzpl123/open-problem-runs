import pickle,gmpy2,sys,time
from gmpy2 import mpz
res=pickle.load(open('dl_100000000.pkl','rb'))
J=int(sys.argv[1]); t0=time.time(); n=0
jobs=[]
for m,E,f,o,j0 in res:
    j=j0
    while j<=J: jobs.append((j,m,E,f)); j+=o
jobs.sort()
for j,m,E,f in jobs:
    M=m-10; num=mpz(E)*mpz(10)**j+1
    assert num%M==0
    p=num//M; d=len(str(p))
    if d!=j-1: continue
    n+=1
    if gmpy2.is_prime(p,2):
        print("PRP!",m,f,j,flush=True)
print("tested",n,"time",time.time()-t0)
