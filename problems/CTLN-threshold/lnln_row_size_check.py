# Lemma R in lnln_lower_bound.md, step (R2), for the layered blocks of Lemma 1*: size of the row y with y^T adj(mu - S0) e_b = f, f of degree < H.
import math,random
from flint import arb,arb_mat,ctx
ctx.prec=4000
G=8
def block(r,T,K1,c1):
    s=9; J=max(2,math.ceil(4*r/G**2)); R=[0]+[max(1,math.ceil(c1*r/s))]+[max(1,math.ceil(K1*math.sqrt(r/l)/G)) for l in range(2,J)]+[1]
    E=[];n=0
    for i in range(T+1): E.append((n,n+1,float(G))); n+=1           # B,T_1..T_T,A
    A=n;n+=1;prev=[A];starts=[]
    for l in range(1,J+1):
        st=[]
        for i in range(1,R[l]+1):
            c=n;n+=1;st.append(c)
            for p in prev: E.append((p,c,float(G)))
            if i>1: E.append((end,c,G**-5.0))
            if i<R[l]:
                e=c
                for a in range(s-1): E.append((e,n,float(G)));e=n;n+=1
                end=e
        prev=st;starts.append(st)
    for l,st in enumerate(starts):                                   # row A feedback, bounded and decaying
        v=random.uniform(-1,1)*2.0**-l
        for c in st: E.append((c,A,v))
    return n,E,J,R
def run(K1,c1,rs):
    random.seed(1)
    for r in rs:
        nb,E,J,R=block(r,r,K1,c1); k=2; h=nb; H=k*nb+h
        S=[[0]*H for _ in range(H)]                                      # rows targets, diagonal shifted: mu = lambda-d
        for b in range(k):
            for (x,y,w) in E: S[b*nb+y][b*nb+x]+=w
            S[(b+1)*nb][(b+1)*nb-1]+=float(G)
        for i in range(h):
            S[k*nb+i][k*nb+i]+=1.5+0.25*(i%3)
            if i: S[k*nb+i][k*nb+i-1]+=float(G)
        M=arb_mat(S); v=arb_mat(H,1,[1]+[0]*(H-1)); cols=[v]
        for _ in range(H-1): cols.append(M*cols[-1])
        p=M.charpoly() if hasattr(M,'charpoly') else None
        p=[p[i] for i in range(H+1)]
        # adj(mu-S)e_b = sum_j mu^j sum_{i>j} p_i S^(i-j-1) e_b; want y.K.(coeffs)=f  ->  u=y.K solved from the triangular Toeplitz system
        K=arb_mat(H,H,[cols[i][j,0] for i in range(H) for j in range(H)]) # rows: Krylov vectors
        best=0
        for trial in range(3):
            f=[random.choice((-1,1))*(1 if trial else 6.0**-j) for j in range(H)]
            u=[None]*H
            for j in range(H-1,-1,-1):                                    # f_j = sum_{i>j} p_i u_{i-j-1}
                m=H-1-j; t=arb(f[j])
                for i in range(j+1,H): t-=p[i]*u[i-j-1]
                u[m]=t
            y=K.solve(arb_mat(H,1,u))
            best=max(best,max(float(abs(y[i,0]).log().mid()) for i in range(H) if not y[i,0].contains(0)))
        print("r",r,"block size",nb,"J",J,"R",R[1:5],"H",H,"ln|y|max",round(best,1),"per H",round(best/H,3),flush=True)

run(2,0.2,(20,40,80))
run(8,0.6,(16,32,48))
