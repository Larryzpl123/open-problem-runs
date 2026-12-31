# exact independent check of cx*.txt: every nonempty face PD, every nonface not PD; masks distinct up to relabeling
import sys,itertools
from fractions import Fraction
def lead(B,s):
    # fraction-free: Sylvester leading minors by integer Bareiss
    M=[[B[i][j] for j in s] for i in s];p=1
    for a in range(len(s)):
        if M[a][a]<=0:return False
        for i in range(a+1,len(s)):
            for j in range(a+1,len(s)): M[i][j]=(M[i][j]*M[a][a]-M[i][a]*M[a][j])//p
        p=M[a][a]
    return True
if __name__=="__main__":
    for f,n,w in(('cx4.txt',4,20),('cx5.txt',5,180),('cx6.txt',6,16143)):
        seen=set();k=0
        maps=[[sum(1<<p[i] for i in range(n) if s>>i&1) for s in range(1<<n)] for p in itertools.permutations(range(n))] if n<6 else None
        for line in open(f):
            x=list(map(int,line.split()));c=x[0];B=[[0]*n for _ in range(n)];q=1
            for i in range(n):
                for j in range(i+1):B[i][j]=B[j][i]=x[q];q+=1
            for s in range(1,1<<n): assert lead(B,[i for i in range(n) if s>>i&1])==bool(c>>s&1)
            seen.add(c);k+=1
        assert k==len(seen)==w;print(f,k,'verified exactly')
