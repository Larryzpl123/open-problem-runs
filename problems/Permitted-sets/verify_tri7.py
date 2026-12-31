# independent exact check of matrices dumped by tri7 (DUMP=1): PD subsets are the points, the pairs, and the triples outside H
import sys,itertools
from verify_cx import lead
order=[tuple(sorted((i,j,m))) for m in range(2,7) for i in range(m) for j in range(i+1,m)]; pairs=list(itertools.combinations(range(7),2)); k=0
for l in open(sys.argv[1]):
    x=list(map(int,l.split()))
    if len(x)!=22: continue
    H={t for q,t in enumerate(order) if x[0]>>q&1}; B=[[1000]*7 for _ in range(7)]
    for (i,j),v in zip(pairs,x[1:]): B[i][j]=B[j][i]=v
    for r in range(1,8):
        for s in itertools.combinations(range(7),r): assert lead(B,s)==(r<3 or (r==3 and s not in H))
    k+=1
print(k,'matrices verified')
