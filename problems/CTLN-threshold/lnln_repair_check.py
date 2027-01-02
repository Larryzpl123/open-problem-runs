# Toy check of Lemma R in lnln_lower_bound.md, steps (R3)-(R5): plain chain (N stable cells, then h unstable), not the layered blocks.
from mpmath import mp, mpf, matrix, lu_solve
mp.dps=300
def run(bits,N,k):
    h,delta,G=N,mpf(1)/10**k,mpf(4); print('rounding to 2^-%d, delta = 10^-%d'%(bits,k))
    H=N+h
    a=[mpf(1)/2+mpf(i%3)/4 for i in range(h)]; d=[-mpf(1)]*N+a     # cell order = chain order
    sg=mpf(2)**-bits; zeta=mpf(2)**-(bits//2)
    rnd=lambda x: mp.nint(x/sg)*sg
    def mul(p,q):
        r=[mpf(0)]*(len(p)+len(q)-1)
        for i,x in enumerate(p):
            for j,y in enumerate(q): r[i+j]+=x*y
        return r
    def add(p,q,c=1):
        n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+c*(q[i] if i<len(q) else 0) for i in range(n)]
    def lin(r): return [-r,mpf(1)]                                    # lambda - r, low degree first
    ev=lambda p,x: sum(c*x**i for i,c in enumerate(p))
    # column b of adj(lambda-S0): path weight from cell 0 to c times complement
    adj=[]
    suf=[[mpf(1)]]
    for r in reversed(d): suf.append(mul(suf[-1],lin(r)))
    suf=suf[::-1]
    for c in range(H): adj.append([G**c*x for x in suf[c+1]]+[mpf(0)]*(H-len(suf[c+1])))
    Mx=matrix(H,H)
    for c in range(H):
        for i in range(H): Mx[i,c]=adj[c][i]
    solve=lambda f: lu_solve(Mx,matrix([f[i] if i<len(f) else mpf(0) for i in range(H)]))
    p=[mpf(1)]
    ys=[delta/2+delta/2*i/(H-1) for i in range(H)]
    for y in ys: p=mul(p,lin(-y))
    row=[rnd(x) for x in solve(add(suf[0],p,-1)[:H])]                 # row b
    S0poly=suf[0]
    for c in range(H): S0poly=add(S0poly,adj[c],-row[c])
    pts=[-2*delta]+[-(ys[i]+ys[i+1])/2 for i in range(H-2,-1,-1)]+[-delta/4]
    ch=lambda t,P: sum(1 for i in range(len(P)-1) if ev(t,P[i])*ev(t,P[i+1])<0)
    print("bits",bits,"rounded only:",ch(S0poly,pts),"of",H)
    for A in range(1,13):
        om=[mpf(1)+mpf(i+1)/(2*A+2) for i in range(A)]
        R=add(S0poly,p,-1)[:H]; g=R; rows=[]; fs=[]
        for i in range(A):
            f=mul(g,lin(-om[i]))[:H]; f=[x/zeta for x in f]           # drop lambda^n, n>=H
            y=solve(f); yr=[rnd(x) for x in y]; rows.append(yr)
            fr=[mpf(0)]*H
            for c in range(H): fr=add(fr,adj[c],yr[c])
            fs.append(fr); g=add(f,fr,-1)
        # full matrix, determinant computed directly from entries
        n=H+A; S=matrix(n,n)
        for c in range(H): S[c,c]=d[c]
        for c in range(H-1): S[c+1,c]=G
        for c in range(H): S[0,c]+=row[c]
        for i in range(A):
            S[H+i,H+i]=-om[i]; S[0 if i==0 else H+i-1,H+i]=zeta
            for c in range(H): S[H+i,c]=rows[i][c]
        det=lambda x: mp.det(x*mp.eye(n)-S)
        v=[det(x) for x in pts]; k=sum(1 for i in range(H) if v[i]*v[i+1]<0)
        q=[-(om[-1]+mpf(1)/10)]+[-(om[i]+om[i+1])/2 for i in range(A-2,-1,-1)]+[-(1+mpf(1)/(4*A+4))]
        w=[det(x) for x in q]; kw=sum(1 for i in range(A) if w[i]*w[i+1]<0)
        print("A",A,"roots in [-2d,-d/4]:",k,"of",H,"; near -omega:",kw,"of",A,"; largest new entry",mp.nstr(max(abs(x) for r in rows for x in r),3),flush=True)
        if k==H and kw==A: break

for case in ((80,10,3),(110,10,3),(110,10,6),(150,10,6)): run(*case)
