# exact check of matroids.txt: for each matroid, all bases PD and all minimal dependent sets not PD
import ast,mat,slp
L=open('matroids.txt').read().splitlines();D=mat.mats()
for h,m in zip(L[::2],L[1::2]):
    nm=h.split()[0];B=ast.literal_eval(m);n,r,CH=D[nm];F,N=slp.setup(n,r,CH)
    assert all(mat.pd(B,s) for s in F) and not any(mat.pd(B,s) for s in N);print(nm,'verified')
