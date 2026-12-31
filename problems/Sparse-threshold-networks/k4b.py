import itertools, networkx as nx, time
from pysat.solvers import MapleCM
from pysat.card import CardEnc, EncType
exec(open('tree.py').read().split("# message")[0])
nb={0:(1,2,3),1:(0,2,6),2:(0,1,9),3:(4,5,0),4:(3,5,7),5:(3,4,10),6:(7,8,1),7:(6,8,4),8:(6,7,11),9:(10,11,2),10:(9,11,5),11:(9,10,8)}
assert all(v in nb[u] for v in nb for u in nb[v]); n=12; N=1<<n
top=N; C=[]
for v in range(n):
    sel=list(range(top+1,top+1+len(L3))); top+=len(L3); C.append(sel)       # which of the 104 threshold functions v uses
    for q in range(8):
        X=[x for x in range(N) if all((x>>u)&1==(q>>i)&1 for i,u in enumerate(nb[v]))]
        top+=1; one=top                                                      # value of the function at input q
        for t,s in zip(L3,sel): C.append([-s, one if t[q] else -one])
        for x in X: C.append([-(x+1), one if (x>>v)&1 else -one])
C.append([1])
c=CardEnc.atleast(lits=list(range(1,N+1)),bound=211,top_id=top,encoding=EncType.kmtotalizer)
t=time.time(); s=MapleCM(bootstrap_with=C+c.clauses); print('K4 of triangles, 211 fixed points possible?',s.solve(),'%.0fs'%(time.time()-t))
