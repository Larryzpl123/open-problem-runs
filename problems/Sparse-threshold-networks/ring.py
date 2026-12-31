# ring of m triangles: independent recomputation with transfer matrices
import itertools, numpy as np
exec(open('tree.py').read().split("# message")[0])
F3=[np.array(t) for t in L3]; F2=[np.array(t) for t in L2]
S=set()
for h in F2:
    for f in F3:
        A=[[[ (c==h[a+2*b]) and (a==f[b+2*c+4*l]) for c in (0,1)] for b in (0,1)] for l in (0,1) for a in (0,1)]
        for g in F3:
            T=tuple(sum(int(A[2*l+a][b][c] and b==g[a+2*c+4*r]) for c in (0,1)) for l in (0,1) for a in (0,1) for b in (0,1) for r in (0,1))
            S.add(T)
S=[np.array(v).reshape(4,4) for v in pareto(S)]; print('transfer matrices',len(S))
P=S
for m in range(2,7):
    P2=pareto({tuple((p@s).ravel().tolist()) for p in P for s in S}); P=[np.array(v).reshape(4,4) for v in P2]
    print('ring of',m,'triangles: max',max(int(np.trace(p)) for p in P),'3^m =',3**m,'(',len(P),')',flush=True)
