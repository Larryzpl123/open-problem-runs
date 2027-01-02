# h blocks of r points: family = large subsets of one block, plus one rising chain from each block to the full set.
# checks: connected by single steps; any two members at distance <= k have their union in the family; largest frequency
import sys
from itertools import combinations
h,r,k=map(int,sys.argv[1:]);n=h*r;B=[[j*r+i for i in range(r)] for j in range(h)];F=set()
for j in range(h):
    for s in range((r+1)//2,r+1):
        for c in combinations(B[j],s):F.add(sum(1<<x for x in c))
    X=(1<<n)-1
    for d in range(1,h):
        for x in B[(j+d)%h]:F.add(X);X&=~(1<<x)
    assert X in F
L=sorted(F);bad=sum(1 for a,b in combinations(L,2) if bin(a^b).count('1')<=k and a|b not in F)
st=[L[-1]];seen={L[-1]}
while st:
    a=st.pop()
    for i in range(n):
        b=a^(1<<i)
        if b in F and b not in seen:seen.add(b);st.append(b)
print('h',h,'r',r,'k',k,'points',n,'members',len(F),'connected',len(seen)==len(F),'bad pairs',bad,'largest frequency %.3f'%(max(sum(x>>i&1 for x in L) for i in range(n))/len(L)))
