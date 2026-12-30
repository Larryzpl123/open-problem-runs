"""p = 7: the quotient R of L by gamma_{C+1}(L') = 0.  See proof.md, Theorem 6.
usage: python3 p7_class.py C KMAX STORE_DIR SEED"""
import sys
from engine import *
class ClassEng(Eng):
    """adds the relations [y,z_1,...,z_C] = 0 for y, z_i products of at least two letters"""
    def reng(s,k,i,j,vr,comp,lvl,rg):
        if k>=2*C+2 and rg.random()<0.4:
            for _ in range(200):
                m=[int(rg.integers(2,5)) for _ in range(C)]; kk=k-sum(m)
                if kk<2: continue
                L,a,b=s.rletters(sum(m),i,j,rg); L=[L[q] for q in rg.permutation(len(L))]; zs=[]; q=0
                for y in m: zs.append(tuple(L[q:q+y])); q+=y
                n=s.d(kk,a,b)
                if not n or any(z[0]==z[1] for z in zs): continue
                Y=rg.integers(0,s.p,(vr,n)).astype(f32) if n>vr else np.eye(n,dtype=f32)
                for z in zs: Y=s.op(Y,kk,a,b,z); kk+=len(z); a+=sum(x for x,_ in z); b+=sum(y for _,y in z)
                return Y
        return super().reng(k,i,j,vr,comp,lvl,rg)
C,KMAX=int(sys.argv[1]),int(sys.argv[2]); D=16
e=ClassEng(7,D,sys.argv[3],seed=int(sys.argv[4]),nt=os.cpu_count())
for k in range(2,KMAX+1): e.level(k,D)
zero=[k for k in range(2,KMAX+1) if all(e.d(k,i,j)==0 for i in range(D+1) for j in range(D+1-i))]
print("L(k;i,j) = 0 in the quotient for all i+j = 16, k = 2..%d:"%KMAX,all(e.d(k,i,D-i)==0 for k in range(2,KMAX+1) for i in range(D+1)))
print("c-degrees k with R(k;i,j) = 0 for all i+j <= 16:",*zero)
