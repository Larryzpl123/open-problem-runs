"""Numerical checks for sqrtlog_lower_bound.md. The proof does not use them.

A  0/1 network for Section 3 with L = 2, written down arc by arc: its non-constant modes against (3.1), (3.2).
B  Section 4: the tuned trees with L = 9. All tree modes are real and negative, the v-type zeros are where 4.2 (b) puts them.
C  Section 5: solutions z of the hub equation (3.3) for L = 2, with the tuned tree responses. This is a search, not a complete list.
D  Sections 6 and 7: class matrix with the design data of 6.0, L = 6: number and signs of the roots, the smallest root against (6.12), and the positive solution.
Part D uses prescribed class data (not integer arc numbers) and lists the values of v, A, p, r, r', r'', q, b_1 only.
The complete network with all parameters of the theorem is far too large to write down.
Written by Claude (Anthropic) under Larry Zhong's direction. Needs numpy, scipy, mpmath, python-flint. Runs about 25 seconds.
"""
import random
import numpy as np, mpmath as mp, flint
from scipy.optimize import linear_sum_assignment as lsa
N=mp.nstr

# ---------- A ----------
def part_A():
    B=[3,3];n=[9,3,1];K=2;J=2;KJ=4;s=8;M=s*9;l_=M//K
    src=[];tgt=[]          # nodes
    idx={};cnt=M
    for f in'PU':
        for l in(0,1):
            for h in(0,1):
                for c in range(n[l]): idx[f,l,h,c]=cnt;cnt+=1
    def half(f,x,h): return f=='P' or x%2==h
    def leaf(f,x,h): return (((x+h)%M)//2 if f=='P' else x//2)
    V=lambda f,h,l,c:[x for x in range(M) if half(f,x,h) and leaf(f,x,h)%n[l]==c]
    node=lambda a,b:(src.append(a),tgt.append(b))
    for h in(0,1):                      # b nodes: pairs of one leaf, dyadic siblings, 2 copies
        for q in range(9):
            prs=[[x for x in range(M) if leaf('P',x,h)==q+9*k] for k in range(KJ)]
            for size in(1,2):
                for a in range(0,KJ,size):
                    b=(a//size^1)*size
                    for _ in(0,1): node(sum(prs[a:a+size],[]),sum(prs[b:b+size],[]))
    A=np.array([[0,1,0],[0,0,1],[1,0,0]])  # Paley core of order 3
    for f in'PU':
        for h in(0,1):
            for c in range(9): node(V(f,h,0,c),[idx[f,0,h,c]])                     # g0, b=1
            for c in range(3): node([idx[f,0,h,c+3*k] for k in range(3)],[idx[f,1,h,c]])  # g1, R=1
            for l in(0,1):
                for g in range(n[l+1]):
                    ch=[g+k*n[l+1] for k in range(3)]
                    for i in range(3):
                        S=[idx[f,l,h,ch[a]] for a in range(3) if A[a,i]];T0=[ch[a] for a in range(3) if not A[a,i]]
                        node(S,[idx[f,l,h,c] for c in T0])                                 # e
                        if f=='U' or l==1: node(S,sum([V(f,h,l,c) for c in T0],[]))         # f (c_P0=0,c_P1=1,c_U=1)
                        if l==1: node(S,[idx[f,0,h,c] for c in range(9) if c%3 in T0])      # d_{1,0}
            al=[idx[f,1,h,c] for c in range(3)]; o=1-h                               # between halves
            node(al,[idx[f,1,o,c] for c in range(3)]); node(al,[idx[f,0,o,c] for c in range(9)])
            if f=='U': node(al,[x for x in range(M) if x%2==o])
    n0=cnt;tot=cnt+len(src);N=np.zeros((tot,tot))
    for k,(a,b) in enumerate(zip(src,tgt)): N[a,n0+k]=1;N[n0+k,b]=1
    for a in range(n0):
        for hb in range(0,M,l_): N[a,hb+1 if a==hb else hb]=1
    # sum-zero part: N^T on vectors with sum 0 on v and every A_j
    cells=[range(M)]+[[idx[f,l,h,c] for h in(0,1) for c in range(n[l])] for f in'PU' for l in(0,1)]
    P=np.zeros((n0,len(cells)))
    for k,c in enumerate(cells):P[list(c),k]=1/np.sqrt(len(c))
    X=np.linalg.svd(P,full_matrices=True)[0][:,len(cells):]
    T2=(N[:n0,n0:]@N[n0:,:n0]).T; H=N[:n0,:n0].T
    def quad(T,H):m=len(T);return np.linalg.eigvals(np.block([[H,T],[np.eye(m),np.zeros((m,m))]]))
    full=quad(X.T@T2@X,X.T@H@X)
    # prediction from (3.1),(3.2)
    def pred():
        out=[]
        for r in range(K):
            th=[2*np.pi*(r+K*k)/M for k in range(l_)];ks=[k for k in range(l_)]
            use=[j for j in range(l_) if not(r==0 and j==0)];lab=[('v',j) for j in use]
            for j in use:
                if r==0 and j%J==0:
                    i=1 if j%(3*J)==0 else 0
                    lab+=[(f,l,j) for f in'PU' for l in range(i+1) if not(f=='P' and j*2==l_)]
            pos={a:k for k,a in enumerate(lab)};T=np.zeros((len(lab),)*2,complex);Hh=T.copy()
            for j in use:
                w=1+np.cos(th[j]);v=pos['v',j];T[v,v]+=-4*w
                for jj in use: Hh[v,pos['v',jj]]-=(1-np.exp(-1j*th[j]))/l_
                if r==0 and j%J==0:
                    T[v,v]+=2*s*w;i=1 if j%(3*J)==0 else 0;S=[-1] if i==0 else [2,-1]
                    for f in'PU':
                        if (f,0,j) not in pos: continue
                        a=pos[f,0,j];fac=w if f=='P' else 1
                        T[a,v]=s if f=='P' else s/2
                        c=[0,1] if f=='P' else [1,1]
                        for l in range(i+1): T[v,pos[f,l,j]]+=fac*c[l]*S[l];T[pos[f,l,j],pos[f,l,j]]+=S[l]
                        if i==1:T[pos[f,1,j],a]=3;T[a,pos[f,1,j]]+=S[1]
            out+=list(quad(T,Hh))
        out+=list(quad(np.array([[2,-1],[3,-1]],complex),np.zeros((2,2))))  # P at theta=pi: xi=0, system (3.2) alone
        return np.array(out)
    p=pred();d=abs(full[:,None]-p[None]);a,b=lsa(d);err=d[a,b].max()
    print('A: 0/1 network with',tot,'neurons;',len(full),'non-constant modes,',len(p),'predicted, largest difference %.1e'%err);assert len(full)==len(p) and err<1e-10

# ---------- B ----------
def tune(B,Rl,G0,b,lev,V,vt,tl,eps,delta):
    """vt(m): wanted static v value; returns T(m), row(m), Gamma0, sizes"""
    L=len(B);w=[mp.mpf(x+1)/4 for x in B];G=[mp.mpf(G0)];p=[]
    for l in range(L):
        if l:G.append((1+delta[l])*p[l-1])
        p.append(G[l]*(B[l]-1))
    sg=[G[l]/w[l] for l in range(L)];Gm=[sg[0]*b*lev]+[sg[l]*Rl[l]*B[l-1] for l in range(1,L)];E={};Ev={};Q={}
    for m in range(L):
        e={m:-G[m]};
        if m:e[m-1]=-eps[m]*p[m-1]
        for j in range(m-1):e[j]=-tl(j,m)*p[j]
        for j in range(-1,m):
            x=mp.mpf(1);tot=mp.mpf(0)
            for k in range(j+1,m+1):
                x=Gm[k]*x/(-e[k])
                if k<m:tot+=(E[j,k] if j>=0 else Ev[k])*(B[k]-1)*x
            if j>=0:E[j,m]=(p[j]+tot-e[j])/x;Q[j,m]=E[j,m]/sg[j]/B[j]
            else:Ev[m]=(V+tot-vt(m))/x
    def T(m):
        M=mp.zeros(m+1)
        for l in range(m+1):
            M[l,l]=p[l] if l<m else -G[l]
            if l:M[l,l-1]=Gm[l]
            for k in range(l+1,m+1):M[l,k]=E[l,k]*((B[k]-1) if k<m else -1)
        return M
    row=lambda m:[Ev[k]*((B[k]-1) if k<m else -1) for k in range(m+1)]
    return dict(T=T,row=row,G0=Gm[0],p=p,G=G,sg=sg,Ev=Ev,E=E,Q=Q)
def roots(P,U,m,w,s):
    n=m+1;M=mp.zeros(2*n+1);M[0,0]=(2*s-4)*w
    for f,(F,ww) in enumerate(((P,w),(U,1))):
        o=1+f*n;t=F['T'](m);r=F['row'](m);M[o,0]=F['G0']
        for i in range(n):
            M[0,o+i]=ww*r[i]
            for j in range(n):M[o+i,o+j]=t[i,j]
    return sorted(mp.eig(M,left=False,right=False),key=lambda x:abs(x))
def setup3(L,top=5,y=16,bP=None,s=None,step=1):
    half=L//2;up=[top+2+2*step*0+i for i in range(L-half)];k=up+[top+ i for i in range(half)][::-1]
    B=[3**x for x in k];s=s or mp.mpf(2)**60
    d=[mp.mpf(0)]+[mp.mpf(1)/(m+1)**2+mp.mpf(1)/(L-m+1)**2*1 for m in range(1,L)];d[1]=mp.mpf(1);dU=list(d);dU[1]=mp.mpf('.4')
    eP=[0]+[x*x/40 for x in d[1:]];eU=[0]+[x*x/20 for x in dU[1:]];eU[1]=mp.mpf('.16')/12
    R=[0]+[mp.mpf(y)*(B[l]+1)/4 for l in range(1,L)];bP=bP or L*3
    cp=lambda m:1+mp.mpf(128)/16 if m==0 else mp.mpf(1)/(50*L)
    Em=lambda m:64 if m==0 else 16+mp.mpf(16*m)/L
    P=tune(B,R,16*s,bP,s,2*s-4,cp,lambda j,m:1,eP,d);U=tune(B,R,32*s,1,s/2,mp.mpf(0),lambda m:-Em(m),lambda j,m:2+mp.mpf(m)/(2*L)+mp.mpf(1)/(2*(L-m)**2),eU,dU)
    return B,P,U,cp,Em,s,R,bP
def part_B(L=9,top=9):
    mp.mp.dps=300;B,P,U,cp,Em,s,R,bP=setup3(L,top=top)
    assert min(P['E'].values())>0 and min(U['E'].values())>0
    for m in range(L):
        v=[]
        for w in(mp.mpf(1)/1000,mp.mpf(2)):
            e=roots(P,U,m,w,s);assert all(mp.re(z)<0 and abs(mp.im(z))<abs(z)*mp.mpf(10)**-60 for z in e);v.append(mp.re(e[0]))
        assert -Em(m)-mp.mpf('.01')<v[0]<=v[1]<-Em(m)+(3 if m==0 else mp.mpf(1)/(10*L))
        print('B: mode',m,len(e),'real negative zeros; v-type zero runs from',N(v[0],6),'to',N(v[1],6),' -E_i =',N(-Em(m),6))

# ---------- C ----------
def phi(F,m,y):
    T=F['T'](m);r=F['row'](m);n=m+1;A=mp.eye(n)*y-T;b=mp.zeros(n,1);b[0]=F['G0'];x=mp.lu_solve(A,b);return sum(r[i]*x[i] for i in range(n))
def coth(x):return mp.cosh(x)/mp.sinh(x)
def eqn(z,L,B,P,U,s,J,ell):
    y=z*z;z0=ell*mp.asinh(-z/(2*mp.sqrt(2)))
    if mp.re(z0)<0:z0=-z0+mp.pi*1j*ell*(1 if mp.im(z0)>0 else -1)   # sinh(pi i - x)=sinh x
    h=lambda x,b:coth(x)-coth(x/b)/b
    b=z0/ell;S=(mp.cosh(b)*h(z0,J)-(1-mp.mpf(1)/J)*mp.sinh(b))/mp.sqrt(2);Ji=mp.mpf(J);out=S
    for i in range(L):
        D=-y+phi(U,i,y);c=2*s-4+phi(P,i,y);N=ell/Ji;q=mp.asinh(mp.sqrt(D/(2*c)))
        if mp.re(q)<0:q=-q
        x=N*q;hh=coth(x) if i==L-1 else h(x,B[i]);out+=z/(Ji*c)*(coth(q)*hh-(1 if i==L-1 else 1-mp.mpf(1)/B[i]));Ji*=B[i]
    return out-1
def part_C(L=2,top=5,J=2**10,K=8,tries=6):
    mp.mp.dps=120;random.seed(1);s=mp.mpf(2*K*J);B,P,U,cp,Em,s,R,bP=setup3(L,top=top,s=s);ell=mp.mpf(2*J)*mp.fprod(B)
    f=lambda z:eqn(z,L,B,P,U,s,J,ell);res={'v':[],'A':[]}
    for i in range(L):
        Nn=int(ell/(J*int(mp.fprod(B[:i]))))
        for _ in range(tries):
            k=random.choice([random.randrange(1,min(6,Nn//2)+1),random.randrange(1,Nn//2+1)]);w=1+mp.cos(2*mp.pi*k/Nn)
            for yr in roots(P,U,i,w,s):
                y=mp.re(yr);z=1j*mp.sqrt(-y)
                for off in((-3,-.5,.7+1j) if abs(y)<100 else [mp.mpf(10)**(-q)*(-1+.5j) for q in(1,4,7)]):
                    try:r=mp.findroot(f,(z+off/ell,z+off*1.3/ell,z+off*(1+.2j)/ell),solver='muller',tol=1e-40,maxsteps=60)
                    except (ValueError,ZeroDivisionError):continue
                    if abs(f(r))<1e-20:res['v' if abs(r)<10 else 'A'].append(mp.re(r)*ell)
    for k in res:print('C: ell =',N(ell,3),k+'-type:',len(res[k]),'solutions (with repetitions), Re z * ell between',N(min(res[k]),4),'and',N(max(res[k]),4));assert min(res[k])>-4

# ---------- D ----------
def design(L,c0=3,Cm=60,C0=3,Cv=30,Cb=100,CK=None,pi0=20,kap=16):
    B=[];
    for l in range(L):
        x=min(C0*L*L*3.0**l,c0*L*3.0**(L-1-l));k=1
        while 3**(k+2)<=x*3:k+=2
        B.append(3**k)
    s=mp.mpf(2)**int(mp.ceil(60*mp.log(L,2)));D=[s]
    for b in B:D.append(D[-1]*b)
    M=D[-1];m=mp.mpf(Cm*L);nu=mp.mpf(8);g=m*(1-1/(4*nu))+pi0/(4*nu);eta=[];tau=[];BB=[]
    for f in(1,2):
        kk=mp.mpf(kap)*f
        for l in range(L):
            if l:kk*=(1+mp.mpf(1)/(l+1)**2+mp.mpf(1)/(L-l+1)**2)*(B[l-1]-1)/B[l-1]
            eta.append(8*kk/(B[l]+1));tau.append(1/(20*mp.mpf(L))+mp.mpf('.01')*mp.mpf('.8')**(L-1-l));BB.append(B[l])
    n=2*L;h=mp.floor(g/2);lam=[eta[j]*g/(100*L)*(1+mp.mpf(j)/(50*n)) for j in range(n)]
    rsh=[mp.mpf(2*g*sum(tau)+2*h)]*n;rv=rsh[0]+Cv*L
    # arcs into N'_j, rule of Section 6.0 (iii): top classes 2 and 2.4 times C_v L, the others in increasing order, each at least 1.15 times the one before
    rp=[None]*n;unit=mp.mpf(Cv*L);rp[L-1]=2*unit;rp[2*L-1]=mp.mpf('2.4')*unit;last=rp[2*L-1]
    aim=lambda j:10*(BB[j]*(max(1,L*mp.mpf(2)**-j) if j<=mp.log(L,2) else 1)+unit)
    for j in sorted((j for j in range(n) if rp[j] is None),key=aim):rp[j]=mp.ceil(max(aim(j),last*mp.mpf('1.15')));last=rp[j]
    iota=[Cb*m+BB[j] for j in range(n)];ev=mp.mpf(10*L)
    mass=rv+sum(eta[j]*(rsh[j]+rp[j]+iota[j]) for j in range(n))+ev;K=mp.mpf(CK or 6)*(mass+m)
    return dict(B=B,M=M,m=m,nu=nu,g=g,eta=eta,tau=tau,h=h,lam=lam,rv=rv,rsh=rsh,rp=rp,iota=iota,ev=ev,K=K,pi0=mp.mpf(pi0),n=n,mass=mass)
def matrix(d):
    n,M,m,K,eta=d['n'],d['M'],d['m'],d['K'],d['eta'];ix={};
    for k in['V']+['a%d'%j for j in range(n)]+['P','R']+[x+str(j) for x in('p','s','q') for j in range(n)]+['b','SV']+['S%d'%j for j in range(n)]:ix[k]=len(ix)
    sz=len(ix);A=mp.zeros(sz);one=[mp.mpf(1)]*sz;col=[mp.mpf(0)]*sz
    def put(r,**k):
        for c,v in k.items():A[ix[r],ix[c]]+=v
    cl=['V']+['a%d'%j for j in range(n)];cs=[M]+[e*M for e in eta]
    T=mp.zeros(n+1);T[0,0]=d['h']
    for j in range(n):
        for i in range(n+1):T[i,j+1]=d['tau'][j]*d['g']*eta[j]-(d['lam'][j] if i==j+1 else 0)
        T[j+1,0]=d['h']+d['lam'][j]
    for i,c in enumerate(cl):
        put(c,V=K,P=d['pi0']);A[ix[c],ix['SV' if i==0 else 'S%d'%(i-1)]]+=1;r='SV' if i==0 else 'S%d'%(i-1);rho=d['rv'] if i==0 else d['rsh'][i-1]+d['rp'][i-1]
        one[ix[r]]=rho;put(r,R=rho*m)
        for k,c2 in enumerate(cl):put(r,**{c2:T[i,k]*M})
        if i:put(r,**{'p%d'%(i-1):d['rp'][i-1]});put(r,R=-d['rp'][i-1])
    put('P',b=M/4);put('b',V=2,R=m)
    for r in['R']+['%s%d'%(x,j) for x in'ps' for j in range(n)]:
        put(r,b=M/4+K)
        for c,z in zip(cl,cs):put(r,**{c:z})
        for k in range(n):put(r,**{'q%d'%k:1})
        if r!='R':put(r,**{'q'+r[1:]:-1 if r[0]=='p' else 1})
    for j in range(n):put('q%d'%j,R=m,**{'a%d'%j:cs[j+1]})
    # column sums of N restricted to class variables = content totals, sizes
    cont=[d['ev']]+list(d['iota'])
    nn=d['nu']*M;col[ix['R']]+=nn*m   # p',s' parts cancel up to equal node numbers: add explicitly (equal) below
    for i,c in enumerate(cl):col[ix[c]]+=cont[i]*cs[i]
    def addrow(r,k):
        for j in range(sz):col[j]+=k*A[ix[r],j]
    for r in['R']:addrow(r,m)
    addrow('P',d['pi0'])
    for j in range(n):addrow('p%d'%j,1);addrow('s%d'%j,1);addrow('q%d'%j,2)
    # rows v,A: arcs to nodes contribute sum over nodes' in-arcs * node value : use S variables
    for i,c in enumerate(cl):addrow(c,cs[i])
    tot=M*(1+sum(eta)+d['nu'])+d['pi0']+m+4*n
    return A,one,col,tot,ix,cs
def eigs(d,prec=5000):
    A,one,col,tot,ix,cs=matrix(d);sz=A.rows;flint.ctx.prec=prec;dg=int(prec*.3)
    sc=[mp.mpf(1)]*sz;M=d['M']
    Q=flint.acb_mat(sz,sz,[flint.acb(flint.arb(mp.nstr(A[i,j]-one[i]*col[j]/tot,dg))) for i in range(sz) for j in range(sz)])
    return [mp.mpc(mp.mpf(str(x.real.mid().str(60,radius=False))),mp.mpf(str(x.imag.mid().str(60,radius=False)))) for x in Q.eig(nonstop=True,algorithm='approx')]
def part_D(L=6):
    mp.mp.dps=900;d=design(L,c0=300,C0=100,Cm=3000,Cv=300000,Cb=100);ev=eigs(d,3000);M,m,K,p0,nu,n=d['M'],d['m'],d['K'],d['pi0'],d['nu'],d['n'];ts=4*m*p0*K/((m-p0)*M)
    nz=[z for z in ev if abs(z)>ts*mp.mpf(10)**-20];sm=min(nz,key=abs);H=4*nu*m+p0+m+2*n;F0=H*(d['h']-p0)/(m-p0)-2*nu-p0+d['ev'];bad=[z for z in nz if mp.re(z)<=0 and z!=sm]
    pr=(d['h']+2*nu-d['ev'])/F0
    print('D: L =',L,' nonzero roots',len(nz),' with real part <= 0 apart from the smallest:',len(bad),' smallest root / tau*:',N(mp.re(sm)/ts,6),' by (6.12):',N(pr,6));assert not bad and len(nz)==4*n+4 and abs(mp.re(sm)/ts-pr)<1e-3
    A,one,col,tot,ix,cs=matrix(d);sz=A.rows;big=lambda x:flint.arb(mp.nstr(x,850))
    F=flint.arb_mat(sz,sz,[big(A[i,j]) for i in range(sz) for j in range(sz)]);o=flint.arb_mat(sz,1,[big(x) for x in one])
    def solve(t):
        S=flint.arb_mat(F)
        for i in range(sz):S[i,i]=S[i,i]+big(1/t)
        x=S.solve(o,algorithm='approx');return [mp.mpf(x[i,0].mid().str(800,radius=False)) for i in range(sz)]
    g=lambda t:(lambda x:x[ix['V']]*M/(1-m*x[ix['R']])-mp.mpf('.5'))(solve(t));a=1/ts;b=a*(1+1/M);fa,fb=g(a),g(b)
    for _ in range(60):
        if fb==fa or abs(fb)<mp.mpf(10)**-60:break
        a,fa,b=b,fb,b-fb*(b-a)/(fb-fa);fb=g(b)
    x=solve(b);R=x[ix['R']];eps=1-m*R;th=[1-(x[ix['p%d'%j]]-R)/eps for j in range(n)];vals=[v for k,v in zip(ix,x) if k[0]!='S']
    want=[(d['rv']-d['rsh'][j]-d['lam'][j]/d['eta'][j]+d['lam'][j]/2)/d['rp'][j] for j in range(n)]
    print('D: positive solution: t/t* - 1 =',N(b*ts-1,3),' least value > 0:',min(vals)>0,' theta of the two top classes:',N(th[L-1],4),N(th[2*L-1],4),' largest difference from (7.1):',N(max(abs(p-q) for p,q in zip(th,want)),3))
    assert min(vals)>0 and min(th)>0 and min(th[L-1],th[2*L-1])>mp.mpf(1)/3 and abs(b*ts-1)<1e-3

if __name__=='__main__':
    part_A();part_B();part_C();part_D();print('all checks passed')
