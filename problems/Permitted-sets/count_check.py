# check of the embedding lemma behind the counting theorem, exact arithmetic
import itertools,random
from fractions import Fraction as F
random.seed(3)
def pd(M):
    M=[r[:] for r in M]
    for a in range(len(M)):
        if M[a][a]<=0:return False
        for i in range(a+1,len(M)):
            f=M[i][a]/M[a][a]
            for j in range(a,len(M)):M[i][j]-=f*M[a][j]
    return True
bad=tot=0
for trial in range(60):
    m=random.choice([3,4,5]);k=m.bit_length()   # balancing weights 1,2,4,.. reach 0..m ; needs squares: use b=1 and duplicate-free scaling
    c=2*random.randint(-9,9)+1; B=[[0]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1): B[i][j]=B[j][i]=random.randint(-9,9)
    # f(s) = c + sum_{i,j in s} B_ij with diagonal doubled so f is odd, hence nonzero
    for i in range(m): B[i][i]*=2
    eta=F(1,10**5); n=m+k+1
    # vertex order: m variables (b=1), k balancers (diag 1/2^t with b=1, i.e. b^2/diag = 2^t), apex
    A=[[F(0)]*n for _ in range(n)]
    for i in range(m):
        for j in range(m):A[i][j]=eta*B[i][j]+(i==j)
    for t in range(k):A[m+t][m+t]=F(1,2**t)
    for i in range(n-1):A[i][n-1]=A[n-1][i]=F(1)
    A[n-1][n-1]=F(m)+eta*c
    for r in range(m+1):
        for s in itertools.combinations(range(m),r):
            T=[m+t for t in range(k) if (m-r)>>t&1]; idx=list(s)+T+[n-1]
            f=c+sum(B[i][j] for i in s for j in s)
            tot+=1;bad+=pd([[A[i][j] for j in idx] for i in idx])!=(f>0)
print('checked',tot,'mismatches',bad)
