# Checks Theorem 16: S_j = sum over the t-roots tau of class j of v(t1 + tau) equals floor(n/2^j) - s(floor(n/2^j)) + 2^(j+1),
# via v_2 Res(F_j(t), F_j(-t)) / deg F_j for the Q_2-factor F_j of the Eulerian polynomial A_n (j = 1,2,3; n < 70).
import cypari2; pari=cypari2.Pari(); pari.allocatemem(4*10**9)
from fractions import Fraction as Fr
def s2(k): return bin(k).count('1')
def vfact(n): return n-s2(n)
def pred(n,j):
    r=n.bit_length()-1
    bj=1-Fr(1,2**(j+1))
    low=[i for i in range(j) if (n>>i)&1 and i<r]
    oth=sum(2**(i+1)*(1-Fr(1,2**(i+1))) for i in low)+bj*(n-1-2**(j+1)-sum(2**(i+1) for i in low))
    return n+1+vfact(n)-(n+1)*bj-oth
for j in (1,2,3):
  for n in range(2**(j+1)+2**j, 70):
    if not (n>>j)&1: continue
    A=pari('sum(k=0,%d-1, sum(i=0,k+1,(-1)^i*binomial(%d+1,i)*(k+1-i)^%d)*t^k)'%(n,n,n))
    F=pari.factorpadic(A,2,4*n+60); bj=1-Fr(1,2**(j+1))
    for i in range(len(F[0])):
        f=F[0][i]
        g=pari.substpol(f,pari('t'),pari('1-t')); npol=[Fr(str(x)) for x in pari.newtonpoly(g,2)]
        if npol and all(x==bj for x in npol):
            S=Fr(int(pari.valuation(pari.polresultant(f,pari.substpol(f,pari('t'),pari('-t'))),2)),len(npol))
            N=n>>j
            print('j',j,'n',n,'S',S,'pred',pred(n,j),'N-s(N)',N-s2(N), 'ok' if S==pred(n,j) else 'MISMATCH')
