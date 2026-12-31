import pickle,sys,math
from sympy.ntheory import n_order, discrete_log
res=[]
c=pickle.load(open(sys.argv[1],'rb'))
for m,E,f in c:
    M=m-10
    if M==1: continue
    t=(-pow(E,-1,M))%M
    o=n_order(10,M)
    try: j0=discrete_log(M,t,10)
    except ValueError: continue
    j0%=o
    if j0<2: j0+=o
    res.append((m,E,f,o,j0))
print(len(c),len(res))
pickle.dump(res,open(sys.argv[1].replace('cands','dl'),'wb'))
res.sort(key=lambda r:r[3])
for r in res[:15]: print(r)
