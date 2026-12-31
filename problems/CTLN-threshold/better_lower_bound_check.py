"""Checks for better_lower_bound.md (none of them is used in the proof).

Part A: explicit 0/1 matrices for small parameters. Class row counts are constant, and all nonzero
        eigenvalues agree with class matrix + equation (4.2).
Part B: the parameters of Section 1, class-constant modes and the solution of (P), high precision.
Written by Claude (Anthropic) under Larry Zhong's direction. Needs numpy, scipy, mpmath.
"""
import numpy as np, scipy.linalg as sl, mpmath as mp

# ---------- Part A ----------
def core(w):
    H=np.array([[1]])
    while len(H)<4*w:H=np.block([[H,H],[H,-H]])
    A=(H[1:,1:]==1).astype(int);b=4*w-1;assert (A@(1-A.T)==w*(1-np.eye(b,dtype=int))).all();return A
def full(h,w,w0,L,sg,m,C,Re,G,D,c,pad,rl):
    Hb=2**h;s=2*Hb;b=4*w-1;b0=4*w0-1;k=b0*b**(L-1);M=s*k;ell=2*k;cls={};cnt=[0];arcs=[]
    def new(nm,q):
        r=np.arange(cnt[0],cnt[0]+q);cnt[0]+=q;cls.setdefault(nm,[]).append(r);return r
    A=lambda x,y:arcs.append((np.ravel(x),np.ravel(y)))
    v=new('v',M);H=[new('H',k*sg).reshape(k,sg) for _ in(0,1)];drv={}
    pos=np.arange(M)
    for tau in(0,1):
        q=(pos+tau)%M;a=q%ell;leaf=a//2;j=q//ell              # x+tau = 2*leaf+iota+ell*j
        comp=[v[leaf==c0] for c0 in range(k)]
        for i in range(1,h+1):
            blk=leaf*(Hb>>(i-1))+(j>>(i-1))
            for _ in(0,1):
                nd=new(f'b{i}',M//2**i)
                for x in range(M):
                    A(nd[blk[x]],v[x]);sib=leaf[x]*(Hb>>(i-1))+((j[x]>>(i-1))^1)
                    if i<=h and (Hb>>(i-1))>1:A(v[x],nd[sib])
        for c0 in range(k):
            nd=new('g',w);A(comp[c0],nd);A(nd,H[tau][c0])
        par=1
        for l in range(L):
            bb,ww=(b0,w0) if l==0 else (b,w);B=k//par//bb;AA=core(ww)
            for pr in range(par):
                sub=[np.arange((pr*bb+d)*B,(pr*bb+d+1)*B) for d in range(bb)]
                for d in range(bb):
                    nd=new(f'y{l}',2);A(nd,np.concatenate([comp[e] for e in sub[d]]))
                    for e in range(bb):
                        if e!=d:A(H[tau][sub[e]],nd)
                for _ in range(w//ww):
                    nd=new(f'z{l}',bb)
                    for e in range(bb):
                        A(H[tau][sub[e]],nd[AA[e]==1]);A(nd[AA[e]==0],H[tau][sub[e]])
            par*=bb
    for tau in(0,1):
        nd=new('x',w);A(H[tau],nd);A(nd,H[1-tau])
    f=new('f',w);A(v,f);A(f,np.concatenate([H[0].ravel(),H[1].ravel()]));allH=np.concatenate([H[0].ravel(),H[1].ravel()])
    hh=new('h',C+2);A(v,hh);A(hh,v);A(allH,hh[:C]) if C else None
    e=new('e',Re);A(v,e);cc=new('c',1);A(v,cc);A(cc,allH[:G])
    b1=np.concatenate(cls['b1']);npad=pad
    if pad:
        pd=new('pad',pad);A(pd,v[:2])
    p=new('p',16);r=new('r',m);ss=new('s',m);n=cnt[0];N=np.zeros((n,n),np.int8);T=np.zeros((n,n),np.int16)
    for x,y in arcs:T[np.ix_(x,y)]+=1
    hub=v[np.arange(Hb)*ell];T[np.ix_(np.concatenate([v,allH]),hub)]+=1
    for x in hub:T[x,x]-=1;T[x,x+1]+=1
    T[np.ix_(v,p[:2])]+=1;T[np.ix_(allH,p[:2])]+=1;T[np.ix_(p,b1[:M//4])]+=1
    for R,vv in((r,v),(ss,v[:M-c])):T[np.ix_(R,b1[:M//4+D])]+=1;T[np.ix_(R,vv)]+=1;T[np.ix_(R,allH)]+=1
    for nm in cls:
        if nm[0] in 'bgyzxfhec' or nm=='pad':
            d=ss if nm[0] in 'yz' and int(nm[1:])>=rl else r
            for q in cls[nm]:T[np.ix_(q,d)]+=1
    assert T.min()==0 and T.max()==1 and np.trace(T)==0
    cl={x:np.concatenate(q) for x,q in cls.items()};names=list(cl);Q=np.zeros((len(names),)*2)
    for i,x in enumerate(names):
        for jx,y in enumerate(names):
            z=T[np.ix_(cl[x],cl[y])].sum(1);assert (z==z[0]).all(),(x,y);Q[i,jx]=z[0]
    return T.astype(float),names,Q,M,ell,cl
def part_a():
    for h,w,w0,L,sg in((2,2,1,2,16),(1,2,2,1,16),(2,2,2,1,64),(2,1,1,2,64)):
        T,nm,Q,M,ell,cl=full(h,w,w0,L,sg,6,2,3,5,4,1,10,1);n=len(T);Hb=2**h;Lam=w*sg
        ef=sl.eigvals(T);ec=np.linalg.eigvals(Q);pr=[]
        for j in range(Hb):
            eta=np.exp(2j*np.pi*j/Hb);U=np.zeros((ell,ell),complex)
            for x in range(ell):U[x,(x+1)%ell]+=eta if x==ell-1 else 1
            W=2*np.eye(ell)+U+U.conj().T;P=np.zeros((ell,ell),complex);P[0,0]=-1;P[0,1]=1   # right form
            I=np.eye(ell);Z=np.zeros((ell,ell))
            if j:   # z^2 v = zPv-2Wv
                pr+=list(np.linalg.eigvals(np.block([[P,-2*W],[I,Z]])))
            else:   # (z^2+Lam)(z^2-zP+2W)v = 2Hb z^2 W v on zero-mean functions mod constants
                Qm=np.eye(ell)-1/ell;Bs=sl.null_space(np.ones((1,ell)));q=Bs.T
                p1,w1=q@P@Bs,q@W@Bs;d=ell-1;I1=np.eye(d);Z1=np.zeros((d,d))
                c3,c2,c1,c0=-p1,2*w1+Lam*I1-2*Hb*w1,-Lam*p1,2*Lam*w1
                pr+=list(np.linalg.eigvals(np.block([[-c3,-c2,-c1,-c0],[I1,Z1,Z1,Z1],[Z1,I1,Z1,Z1],[Z1,Z1,I1,Z1]])))
        pr=np.array(pr+list(ec));pr=pr[np.abs(pr)>1e-3];ef=ef[np.abs(ef)>1e-3]
        d1=max(np.abs(pr-z).min() for z in ef);d2=max(np.abs(ef-z).min() for z in pr)
        print('h,w,w0,L,sigma',(h,w,w0,L,sg),'n',n,'M',M,'nonzero eigenvalues full/predicted',len(ef),len(pr),'max mismatch %.1e / %.1e'%(d1,d2),flush=True)
        assert len(ef)==len(pr) and max(d1,d2)<1e-8

# ---------- Part B ----------
def eigs(S,N,M,nodes):
    core=[x for x in S if x not in nodes];tot=sum(S.values());st=core+['aV','aH','B'];d=len(st);ix={x:i for i,x in enumerate(st)};c=[mp.mpf(0)]*d
    drv=[x for x in core if (x,'b1') in N and x not in 'vH']
    for j in core:c[ix[j]]=mp.mpf(sum(S[i]*N.get((i,j),0) for i in S))/tot
    c[ix['aV']]=mp.mpf(S['v'])/tot;c[ix['aH']]=mp.mpf(S['H'])/tot;c[ix['B']]=mp.mpf(sum(S[t]*N[t,'b1'] for t in drv))/tot
    A=mp.matrix(d,d)
    for x in core:
        for y in core:A[ix[x],ix[y]]=mp.mpf(N.get((x,y),0))
        if x=='v':A[ix[x],ix['aV']]=1
        elif x=='H':A[ix[x],ix['aH']]=1
        else:A[ix[x],ix['B']]=mp.mpf(N.get((x,'b1'),0))
        for j in range(d):A[ix[x],j]-=c[j]
    for a,x in(('aV','v'),('aH','H'),('B',None)):
        R=[(N[x,p],p) for p in nodes if (x,p) in N] if x else [(1,'b1')];g=sum(t for t,_ in R)
        for y in core:A[ix[a],ix[y]]=mp.mpf(sum(t*N.get((p,y),0) for t,p in R))
        for j in range(d):A[ix[a],j]-=g*c[j]
    q=mp.sqrt(mp.mpf(M));D=[mp.mpf(1)]*len(core)+[q,q,1/q]
    for i in range(d):
        for j in range(d):A[i,j]*=D[j]/D[i]
    e=mp.eig(A,left=False,right=False);return list(e)
def solve(S,N,M,nodes,t):
    """(N+1/t)x=1 by exact node elimination"""
    core=[x for x in S if x not in nodes];n=len(core);A=mp.matrix(n,n);r=mp.matrix(n,1)
    for i,x in enumerate(core):
        r[i]=1;A[i,i]+=1/t
        for j,y in enumerate(core):A[i,j]+=N.get((x,y),0)
        for p in nodes:
            k=N.get((x,p),0)
            if k:
                r[i]-=k*t
                for j,y in enumerate(core):
                    if (p,y) in N:A[i,j]-=k*t*N[p,y]
    u=mp.lu_solve(A,r);X={x:u[i] for i,x in enumerate(core)}
    for p in nodes:X[p]=t*(1-sum(N.get((p,y),0)*X[y] for y in core))
    return X
def build(w,w0,L,pad=0,Re=None):
    Hb=512*w;h=Hb.bit_length()-1;b=4*w-1;b0=4*w0-1;k=b0*b**(L-1);s=2*Hb;M=s*k;sg=2**14;assert w*sg==16*s
    m,C,D,c=3*w,w,Hb,2731;Re=32*w if Re is None else Re;nH=2*k*sg;G=int(mp.floor(mp.mpf(M)**.25));N={};S={};nodes=[]
    def A(x,y,q):N[x,y]=N.get((x,y),0)+q
    S['v']=M;S['H']=nH
    def nd(x,sz,dr='r'):S[x]=sz;nodes.append(x);A(x,dr,m)
    for i in range(1,h+1):nd(f'b{i}',4*M//2**i);A('v',f'b{i}',4);A(f'b{i}','v',2**i)
    nd('g',2*w*k);A('v','g',2*w);A('g','H',sg);par=1
    for l in range(L):
        bb,ww=(b0,w0) if l==0 else (b,w);B=k//par//bb;dr='r' if l<2 else 's'
        nd(f'y{l}',4*par*bb,dr);A('H',f'y{l}',2*(bb-1));A(f'y{l}','v',s*B)
        nd(f'z{l}',2*par*bb*(w//ww),dr);A('H',f'z{l}',(2*ww-1)*(w//ww));A(f'z{l}','H',2*ww*B*sg);par*=bb
    nd('x',2*w);A('H','x',w);A('x','H',k*sg);nd('f',w);A('v','f',w);A('f','H',nH)
    nd('h',C+2);A('v','h',C+2);A('H','h',C);A('h','v',M);nd('e',Re);A('v','e',Re);nd('c',1);A('v','c',1);A('c','H',G)
    if pad:nd('pad',pad);A('pad','v',2)
    S['p']=16;S['r']=S['s']=m
    A('v','v',Hb);A('H','v',Hb);A('v','p',2);A('H','p',2);A('p','b1',M//4)
    for r in 'rs':A(r,'b1',M//4+D);A(r,'v',M if r=='r' else M-c);A(r,'H',nH)
    return S,N,M,nodes
def fixed(S,N,M,nd,w):
    """solution of (P) with n_H*H/eps = 1/2: t = t*(1+tau/M), tau by the secant method"""
    Hb=512*w;m=3*w;t0=mp.mpf(M)/(4*Hb)*(mp.mpf(1)/2-mp.mpf(1)/m)
    def con(t):
        X=solve(S,N,M,nd,t);ep=1-m*X['r'];return M*X['v']/ep,S['H']*X['H']/ep,(1-m*X['s'])/ep,X
    f=lambda tau:con(t0*(1+tau/M))[1]-mp.mpf(1)/2
    tau=mp.findroot(f,(mp.mpf(10)*w,mp.mpf(100)*w),tol=mp.mpf(10)**-30,verify=False);t=t0*(1+tau/M);return t,tau,con(t)
def part_b():
    for w,w0,L,pf in((16,16,16,0),(16,4,32,2),(32,1,16,0),(32,32,32,14),(64,1,32,3),(64,64,64,14)):
        mp.mp.dps=300+int(12*(4+L*len(str(4*w))));M=1024*w*(4*w0-1)*(4*w-1)**(L-1);S,N,M,nd=build(w,w0,L,pf*M);K=512*w;m=3*w
        t,tau,(a,hh,th,X)=fixed(S,N,M,nd,w);assert min(X.values())>0
        z=[x for x in eigs(S,N,M,nd) if abs(x)*t>mp.mpf(10)**-20]          # 0 is an eigenvalue and harmless
        near=[x for x in z if mp.re(x)<0];assert all(mp.re(x)>-1/t for x in z)
        nu=mp.mpf(sum(S[x] for x in nd))/M;nus=mp.mpf(sum(S[x] for x in nd if (x,'s') in N))/M;R2=(L-2)*(10*w-5)
        RH=sum(N.get(('H',x),0) for x in nd);Rv=sum(N.get(('v',x),0) for x in nd);eta=mp.mpf(32)/w
        d2=(16-eta)/(mp.mpf(m)/2-1)*((4*nu+10)*m*R2/nus-4*m*(RH-Rv))/N['c','H']
        print('w,w0,L,e/M',(w,w0,L,pf),'x>0; a=%s theta=%s; roots with Re<0: %d, 1+z*t=%s, formula %s'%(mp.nstr(a,4),mp.nstr(th,4),len(near),[mp.nstr(mp.re(1+x*t),6) for x in near],mp.nstr(d2/(1+d2),6)),flush=True)

if __name__=='__main__':
    part_a();part_b();print('all checks passed')
