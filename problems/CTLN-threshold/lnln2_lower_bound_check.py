"""Checks for lnln2_lower_bound.md on small cases. The proof does not use them. Needs numpy, mpmath, python-flint; about half a minute."""

import mpmath as mp


def build(N,d,G):
    y=[d/2+d/2*mp.mpf(i)/(2*N-1) for i in range(2*N)]
    ps=[mp.mpf(1)]
    for v in y:ps=[a+b for a,b in zip(ps+[0],[0]+[v*x for x in ps])]      # descending powers
    q=[mp.mpf(1)]
    for _ in range(N):q=[a-b for a,b in zip(q+[0],[0]+q)]
    P=[];r=ps[:]
    for k in range(N+1):
        c=r[k];P.append(c)
        for j in range(N+1):r[k+j]-=c*q[j]
    R=[-x for x in r[N+1:]]                                              # (l-1)^N P - p, degree N-1 (desc)
    z=mp.polyroots(P,maxsteps=3000,extraprec=2000)
    un=[[x] for x in z if abs(x.imag)<1e-50]+[[x,mp.conj(x)] for x in z if x.imag>1e-50]
    m=sum(x.real for x in z)/N;s=mp.mpf(0);order=[]
    while un:
        c=[u for u in un if (sum(x.real-m for x in u)>0)==(s<=0)] or un;u=max(c,key=lambda u:abs(sum(x.real-m for x in u)));un.remove(u);order.append(u);s+=sum(x.real-m for x in u)
    groups=[];cur=[]
    for u in order:
        cur=cur+u
        if len(cur)>=4 and sum(x.real for x in cur)<=0:groups.append(cur);cur=[]
    if cur and groups:groups[-1]+=cur
    elif cur:groups=[cur]
    L=mp.zeros(N);o=0
    for g in groups:
        k=len(g);dd=sum(x.real for x in g)/k;pol=[mp.mpc(1)]
        for x in g:pol=[a-(x-dd)*b for a,b in zip(pol+[0],[0]+pol)]
        for j in range(k):L[o+j,o+j]=dd
        for j in range(2,k+1):L[o,o+j-1]=-pol[j].real/G**(j-1)
        o+=k
    for i in range(1,N):L[i,i-1]=G
    S=mp.zeros(2*N)
    for i in range(N):
        S[i,i]=1
        if i:S[i,i-1]=G
        for j in range(N):S[N+i,N+j]=L[i,j]
    S[0,2*N-1]=1
    # coefficients of R in powers of (l-1): Taylor shift
    co=R[:];n=len(co);t=co[:]
    for i in range(n-1):
        for j in range(1,n-i):t[j]+=t[j-1]
    for j in range(1,N+1):S[N,j-1]=t[j-1]/G**(N+j-2)                        # coefficient of (l-1)^(N-j)
    neg=sum(-L[i,j] for i in range(N) for j in range(N) if L[i,j]<0)/N
    return S,y,neg,len(groups),max(abs(x) for x in z),sum(abs(S[N,j]) for j in range(N))


def part1():
    mp.mp.dps=400
    if True:
      for N,d,G in((8,.1,200),(12,.1,200),(12,.02,1000),(18,.05,400)):
          d=mp.mpf(d);S,y,neg,ng,R0,e=build(N,d,mp.mpf(G))
          E=mp.eig(S,left=False,right=False);E=sorted(E,key=lambda x:x.real);err=max(abs(a+b) for a,b in zip(E,sorted(y,reverse=True)))
          print(N,float(d),G,'groups',ng,'R0',mp.nstr(R0,4),'mean |neg| of Lambda',mp.nstr(neg,7),'sum|E2|',mp.nstr(e,3),'eig error',mp.nstr(err,3),flush=True)


def part2():
    """Toy with 3 levels: S1 (level 1), S2, S3, H3; real nonnegative strengths, all rows of one class with equal sums into every class.
    Claim: modulo class constants the spectrum is the union of the blocks: mode 1, gadget 2, gadget 3, H block."""
    import mpmath as mp,sys
    from flint import acb_mat,acb,ctx,arb
    mp.mp.dps=150;ctx.dps=150
    B1,B2,B3=3,7,9;N=2;d=mp.mpf('.1');G=mp.mpf(300)
    n1,n2,n3=B1*B2*B3,B2*B3,B3
    off={'S1':0,'S2':n1,'S3':n1+n2,'H3':n1+n2+n3};dim=n1+n2+2*n3
    W=mp.zeros(dim)
    S,y,*_=build(N,d,G)                                    # unstable cells 0..N-1, service N..2N-1, rate 1
    def gadget(R):                                        # blocks on R*N+1 siblings, classes u (unstable) and s; returns T_uu,T_us,T_su,T_ss >=0 with constant row sums
        n=R*N+1;T={}
        for cu,rs in(('uu',(0,0)),('us',(0,N)),('su',(N,0)),('ss',(N,N))):
            X=mp.zeros(n)
            for r in range(R):
                for i in range(N):
                    for j in range(N):
                        v=S[rs[0]+i,rs[1]+j]
                        if cu=='uu' and i==j:v=mp.mpf(0)   # own rate is supplied by the lower level
                        X[r*N+i,r*N+j]=v
            for q in range(n-1):
                t=max([mp.mpf(0)]+[-X[p,q] for p in range(n)])
                for p in range(n):X[p,q]+=t
            m=max(sum(X[p,q] for q in range(n-1)) for p in range(n))
            for p in range(n):X[p,n-1]=m-sum(X[p,q] for q in range(n-1))
            T[cu]=X
        return T
    # level-1 cluster index (c,i,g): child c of level-2 sibling i in group g
    S1=lambda c,i,g:c+B1*(i+B2*g);S2=lambda i,g:off['S2']+i+B2*g;S3=lambda g:off['S3']+g;H3=lambda g:off['H3']+g
    U2=mp.mpf(1);G1=U2/(B1-1)
    for g in range(B3):
        for i in range(B2):
            for c in range(B1):
                for c2 in range(B1):
                    if c!=c2:W[S1(c,i,g),S1(c2,i,g)]+=G1
    T=gadget(3)
    for g in range(B3):
        for i in range(B2):
            for j in range(B2):
                W[S2(i,g),S2(j,g)]+=T['ss'][i,j]
                for c in range(B1):
                    W[S1(c,i,g),S2(j,g)]+=T['us'][i,j]
                    for g2 in range(B3):
                        if g2!=g:W[S1(c,i,g),S2(j,g2)]+=sum(T['us'][i,k] for k in range(B2))/B2
                    for c2 in range(B1):
                        W[S1(c,i,g),S1(c2,j,g)]+=T['uu'][i,j]/B1
                for c2 in range(B1):W[S2(i,g),S1(c2,j,g)]+=T['su'][i,j]/B1
    p2=sum(T['ss'][0,j] for j in range(B2));p1=1+sum(T['uu'][0,j] for j in range(B2))     # rates in mode 3
    print('rate S1 mode 3',mp.nstr(p1,6),' rate S2 mode 3 / (B2)',mp.nstr(p2/B2,6),'(loss factor)')
    T3=gadget(4)
    for g in range(B3):
        for g2 in range(B3):
            W[S3(g),S3(g2)]+=p2*T3['ss'][g,g2]
            for i in range(B2):
                W[S2(i,g),S3(g2)]+=p2*T3['us'][g,g2]
                for j in range(B2):W[S2(i,g),S2(j,g2)]+=p2*T3['uu'][g,g2]/B2
            for j in range(B2):W[S3(g),S2(j,g2)]+=p2*T3['su'][g,g2]/B2
    GH=5*p1;k=2*p1*(GH)                                                                  # (x-p1)(x+GH)+k = (x+p1)(x+GH-2p1)
    for g in range(B3):
        for g2 in range(B3):
            if g!=g2:
                W[H3(g),H3(g2)]+=GH
                for i in range(B2):
                    for c in range(B1):W[H3(g),S1(c,i,g2)]+=mp.mpf(1)/(B1*B2)
        for i in range(B2):
            for c in range(B1):W[S1(c,i,g),H3(g)]+=k-2*p1*2*p1*0 if False else (p1*(GH-2*p1)+p1*GH)
    assert min(W)>=0
    cls=[(0,n1),(n1,n1+n2),(n1+n2,n1+n2+n3),(n1+n2+n3,dim)]
    for a,b in cls:
        for a2,b2 in cls:
            rs=[sum(W[i,j] for j in range(a2,b2)) for i in range(a,b)];assert max(rs)-min(rs)<mp.mpf(10)**-120
    # quotient by class constants: subtract last cell of each class
    keep=[i for a,b in cls for i in range(a,b-1)];last={i:b-1 for a,b in cls for i in range(a,b-1)}
    Q=acb_mat([[acb(mp.nstr(W[i,j]-W[last[i],j],140)) for j in keep] for i in keep])
    ev=Q.eig(algorithm='approx',maxiter=5000,tol=1e-60) if True else None
    ev=[mp.mpc(mp.mpf(str(e.real.mid().str(60,radius=False))),mp.mpf(str(e.imag.mid().str(60,radius=False)))) for e in ev]
    pred=[-G1]*((B1-1)*n2)+[-v for v in y]*(3*B3)+[-p2*v for v in y]*4+[-p1]*(B3-1)+[-(GH-2*p1)]*(B3-1)
    print('dim',len(ev),'pred',len(pred));ev.sort(key=lambda x:x.real);pred.sort()
    print('max |difference|, relative:',mp.nstr(max(abs(a-b)/abs(b) for a,b in zip(ev,pred)),3),' max Re',mp.nstr(max(e.real for e in ev),5))


def part3():
    """Ring modes: base 0..u as in [S], then modes m>=u+2 with a single server of rate -G_m. Gamma_k normalised to 1.
    All eigenvalues of the (2(u+2)+1)-matrix of every mode should be real and negative."""
    import mpmath as mp,sys
    mp.mp.dps=400
    def family(f,u,modes,B,s,L):
        kap=16 if f=='P' else 32;G=[kap*s];p=[G[0]*(B[0]-1)];d=[None]
        for l in range(1,u+2):
            dl=(mp.mpf(1) if f=='P' else mp.mpf('.4')) if l==1 else mp.mpf(1)/(l+1)**2
            d.append(dl);G.append((1+dl)*p[-1]);p.append(G[-1]*(B[l]-1))
        R=B[u]**mp.mpf('.25');E={};c={};out={}
        for i in modes:
            base=min(i,u+1) if i<=u+1 else u          # visible levels below the server
            top=i;low=i-1 if i<=u+1 else u
            Gi=G[i] if i<=u+1 else p[u]*R**(i-u)
            t=mp.mpf(1) if f=='P' else 2+mp.mpf(i)/(2*L)
            e={}
            for j in range(low,-1,-1):
                if i<=u+1 and j==i-1:eps=(mp.mpf(1)/40 if f=='P' else mp.mpf('.16')/12) if i==1 else d[i]**2/(40 if f=='P' else 20);e[j]=-eps*p[j]
                else:e[j]=-t*p[j]
            e[top]=-Gi
            lev=list(range(low+1))+[top]
            for j in range(low,-1,-1):
                x={j:mp.mpf(1)};prev=j
                for k in [q for q in lev if q>j]:x[k]=x[prev]/(-e[k]);prev=k
                E[j,i]=(p[j]-e[j]+sum(E[j,k]*(B[k]-1)*x[k] for k in range(j+1,low+1)))/x[top]
            x={};v=mp.mpf(1)
            for k in lev:v=v/(-e[k]);x[k]=v
            want=(-(2*s-4)+(9 if i==0 else mp.mpf(1)/(50*L))) if f=='P' else -(64 if i==0 else 16+mp.mpf(16*i)/L)
            c[i]=(sum(c[k]*(B[k]-1)*x[k] for k in range(low+1))-want)/x[top]
            n=len(lev);N=mp.zeros(n)
            for a,j in enumerate(lev):
                N[a,a]=p[j] if j!=top else -Gi
                if a:N[a,a-1]=1
                for b,k in enumerate(lev):
                    if b>a:N[a,b]=-E[j,top] if k==top else E[j,k]*(B[k]-1)
            out[i]=(N,[-c[top] if k==top else c[k]*(B[k]-1) for k in lev],min(E[j,i]*1 for j in range(low+1)) if i else 1)
        return out,p
    u=4;L=9;B=[mp.mpf(3)**k for k in(7,9,9,11,13,13)];s=mp.mpf(2)**40;modes=list(range(L))
    P,pP=family('P',u,modes,B,s,L);U,pU=family('U',u,modes,B,s,L)
    for i in modes:
        bad=0;v=[]
        for w in(mp.mpf(1)/100,mp.mpf(1),mp.mpf(2)):
            NP,cP,_=P[i];NU,cU,_=U[i];a,b=NP.rows,NU.rows;K=mp.zeros(1+a+b);K[0,0]=-4*w+2*s*w;K[1,0]=1;K[1+a,0]=1
            for q in range(a):
                K[0,1+q]=w*cP[q]
                for q2 in range(a):K[1+q,1+q2]=NP[q,q2]
            for q in range(b):
                K[0,1+a+q]=cU[q]
                for q2 in range(b):K[1+a+q,1+a+q2]=NU[q,q2]
            # balance
            ev=mp.eig(K,left=False,right=False);bad+=sum(1 for x in ev if mp.re(x)>=0 or abs(mp.im(x))>abs(x)*mp.mpf(10)**-60);v.append(max(mp.re(x) for x in ev))
        print('mode',i,'size',1+a+b,'not real negative:',bad,' largest (v-type) at w=.01,1,2:',[mp.nstr(x,6) for x in v],' E>0:',P[i][2]>0 and U[i][2]>0,flush=True)


def part4():
    """Section 3, (C), (D), reference column: 0/1 node matrices for one sibling group, B=27, exact integers.
    Unit: pointing sets are handled by K source copies per sibling; counts are averages over copies."""
    import numpy as np, random
    from fractions import Fraction as Fr
    random.seed(1)
    def mul(a,b):
        r=[0]*5
        for i in range(3):
            for j in range(3):r[i+j]+=a[i]*b[j]
        for i in(4,3):r[i-2]+=r[i];r[i-3]+=r[i];r[i]=0
        return tuple(x%3 for x in r[:3])
    E=[(a,b,c) for a in range(3) for b in range(3) for c in range(3)]
    sq={mul(e,e) for e in E if any(e)};B=27;w=(B+1)//4
    A=np.array([[int(tuple((x-y)%3 for x,y in zip(e,f)) in sq) for f in E] for e in E])
    assert (A@(1-A).T==w*(1-np.eye(B,dtype=int))).all()
    K=16; ref=26; N=[5,5,5,5,6]; ch=[];s=0
    for n in N: ch.append(list(range(s,s+n)));s+=n
    assert s==26
    class Leg:                                     # src rows (sibling,copy), nodes columns; tgt node x sibling
        def __init__(s):s.S=[];s.T=[]
        def node(s,src,tgt):                       # src: set of (i,copy), tgt: set of siblings
            a=np.zeros((B,K),int)
            for i,c in src:a[i,c]=1
            b=np.zeros(B,int);b[list(tgt)]=1;s.S.append(a.ravel());s.T.append(b)
        def counts(s):return np.array(s.S).T@np.array(s.T)       # (B*K) x B
    def finish(L,pt):                              # reference column for the copies in pt
        C=L.counts().reshape(B,K,B);
        for c in pt:assert (C[:,c]==C[:,min(pt)]).all()
        rs=C[:,min(pt)].sum(1);m=rs.max()
        for k in range(1,m+1):
            I=[i for i in range(B) if rs[i]<=m-k]
            if I:L.node({(i,c) for i in I for c in pt},{ref})
    def total(legs):return sum(L.counts().reshape(B,K,B).sum(1) for L in legs)   # sum over copies
    # (C): numbers a_q in units 1/K (times w), digit k points with 2^k copies
    def negC(a,x):                                 # a: dict q->0..K-1, x: label
        legs=[]
        for k in range(4):
            Q=[q for q in a if a[q]>>k&1]
            if not Q:continue
            pt=range(2**k);L=Leg()
            for v in range(B):L.node({(i,c) for i in range(B) if A[i,v] for c in pt},{q for q in Q if not A[x[q],v]})
            finish(L,pt);legs.append(L)
        return legs
    def check(T,X,t):
        for q in range(B):
            if q!=ref:assert all(T[i,q]==X[i,q]+t[q] for i in range(B)),q
        assert len(set(T.sum(1)))==1
        for _ in range(3):
            f=np.array([random.randrange(-9,9) for _ in range(B)]);f[ref]=0
            g=T@f;assert (g-g[ref]==X@f).all()
    tests=0
    for _ in range(20):
        a={q:random.randrange(1,K) for c in ch for q in c};X=np.zeros((B,B),int)
        for q in a:X[q,q]=-w*a[q]
        check(total(negC(a,{q:q for q in a})),X,{q:w*a.get(q,0) for q in range(B)});tests+=1
        j=random.randrange(1,4);a={c[0]:random.randrange(1,K) for c in ch};x={c[0]:c[j] for c in ch};X=np.zeros((B,B),int)
        for q in a:X[x[q],q]=-w*a[q]
        check(total(negC(a,x)),X,{q:w*a.get(q,0) for q in range(B)});tests+=1
    # (D): X[j, cell 1 of chain]=e_j, |e_j|<=t ; chains numbered 0..4, reference = 5
    for _ in range(20):
        t=random.randrange(1,K//2);e={q:random.randrange(-t,t+1) for c in ch for q in c};gr=ch+[[ref]];legs=[]
        L=Leg();pt=range(t)
        for d in range(3):
            for pre in range(2**d):
                for b in(0,1):
                    S=[g for n,g in enumerate(gr) if n>>(2-d)==2*pre+b];Tg=[g[0] for n,g in enumerate(gr[:-1]) if n>>(2-d)==2*pre+1-b]
                    if S and Tg:L.node({(i,c) for g in S for i in g for c in pt},Tg)
        assert all(L.counts().reshape(B,K,B)[i,0,g[0]]==(0 if i in g else 1) for g in ch for i in range(B))
        finish(L,pt);legs.append(L)
        for c0 in range(2*t):                      # own chain: count (t+e_j)/K
            L=Leg()
            for g in ch:
                for q in g:
                    if t+e[q]>c0:L.node({(q,c0)},{g[0]})
            if L.S:finish(L,[c0]);legs.append(L)
        X=np.zeros((B,B),int)
        for g in ch:
            for q in g:X[q,g[0]]=e[q]
        check(total(legs),X,{q:(t if q in [g[0] for g in ch] else 0) for q in range(B)});tests+=1
    print('legs realised and checked exactly:',tests)


if __name__ == "__main__":
    print("Part 1: Lemma 1"); part1()
    print("Part 2: spectrum of the autonomous part (toy)"); part2()
    print("Part 3: ring modes"); part3()
    print("Part 4: legs from 0/1 nodes"); part4()
