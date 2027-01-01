"""Checks for Lemma 1* of lnln1_lower_bound.md on small cases. The proof does not use them. Needs mpmath and python-flint.
Part 1 builds single blocks from the formulas of A.3 and A.4 (a_i = 1). Part 2 builds the whole matrix S with one or two
linked blocks (three with the option --long) and compares det(x-S) with the prescribed p(x)."""
import math
import sys
import flint
import mpmath as mp
from flint import arb, arb_mat, arb_poly, fmpz_poly


def one_block(G, s, T, Rs, det=False):
    J = len(Rs); assert Rs[-1] == 1
    ncell=[(R-1)*s+1 for R in Rs];Rtot=sum(ncell);r=T+2+Rtot
    flint.ctx.dps=int(3*r*math.log10(G)/2)+100
    mid=lambda p:arb_poly([p[i].mid() for i in range(p.degree()+1)])
    pp=fmpz_poly([math.comb(r+(r-k)-1,r-k) for k in range(r+1)])(fmpz_poly([-1,1]))   # poly part of l^{2r}/(l-1)^r in mu=l-d, d=-1
    c=arb_poly([pp[r-m] for m in range(r+1)]);g=arb(G)
    trunc=lambda p,n:arb_poly([p[i].mid() for i in range(min(n,p.degree()+1))])
    phi=[]
    for R in Rs:
        v=[arb(0)]*((R-1)*s+1)
        for k in range(R):v[k*s]=(1-arb(k)/R)*g**(k*(s-6))
        phi.append(arb_poly(v))
    W=[arb(1)]
    for R in Rs:W.append(W[-1]*g*R)
    # row A
    z=arb_poly([0,1]);sh=lambda p,n:arb_poly([p[i] for i in range(n,p.degree()+1)])
    h=sh(c,1);h=-h;h=arb_poly([arb(0)]+[h[i] for i in range(1,h.degree()+1)])        # -(c-1)/z
    nu=[];M=J+2
    for i in range(J):
        # 1/phi as power series by recursion
        inv=[arb(1)]
        for m in range(1,M):inv.append((-sum((phi[i][k]*inv[m-k] for k in range(1,min(m,phi[i].degree())+1)),arb(0))).mid())
        q=trunc(h*arb_poly(inv),M);q=sh(q,1);nu.append(q[0].mid()/W[i+1]);h=q-q[0]
    a=arb_poly([1]);Phi=arb_poly([1]);Phis=[Phi]
    for i in range(J):
        Phi=mid(Phi*phi[i]);Phis.append(Phi);a=a-arb_poly([arb(0)]*(i+2)+[nu[i]*W[i+1]*Phi[k] for k in range(Phi.degree()+1)])
    a=mid(a)
    # row B, T-part
    yT=[];tau=[arb(1)]
    for m in range(1,T+2):
        v=(c[m]-sum((tau[k]*a[m-k] for k in range(m)),arb(0))).mid();tau.append(v)
        if m>=2:yT.append(-v/g**(m-1))
    miss=c-arb_poly(tau)*a;f=[miss[m].mid() for m in range(T+2,r+1)]
    yA=-f[0]/g**(T+1);f=arb_poly([-x/g**(T+1) for x in f[1:]])                      # sum_cells y*gf(cell)/z = f
    ys=[]
    for l in range(J):
        D=ncell[l];zp=arb_poly([arb(0)]+[phi[l][k] for k in range(phi[l].degree()+1)])   # degree D
        n=f.degree()+1;fl=[f[k] for k in range(max(n,0))];quo=[arb(0)]*max(n-D,0)
        for k in range(n-D-1,-1,-1):
            q=(fl[k+D]/zp[D]).mid();quo[k]=q
            for j in range(D+1):fl[k+j]=(fl[k+j]-q*zp[j]).mid()
        rem=(fl+[arb(0)]*D)[:D];pre=g*W[l]                                                 # gf/z of cell (i,a): pre*(1+..+y^{i-1})(Gz)^a * z^{l}Phi_l
        for i in range(Rs[l]):
            for a_ in range(s if i<Rs[l]-1 else 1):
                H=lambda i:(rem[i*s+a_]/(pre*g**(i*(s-6)+a_)) if i*s+a_<D else arb(0))
                ys.append((H(i)-H(i+1)).mid())
        f=arb_poly(quo)
    E=lambda x:float(x.mid());lA=max(-E(v) for v in nu);lT=max([0]+[-E(v) for v in yT]);lY=max(-E(v) for v in ys+[yA])
    print('r',r,'G',G,'s',s,'T',T,'layers',Rs,'| -nu',['%.2g'%-E(v) for v in nu[:9]],'| row A %.3g, row B: T %.2g, rest %.2g'%(lA,lT,lY),'| loss/r %.2g'%((lA+max(lT,lY))/r),'1/G^3 %.2g'%G**-3,flush=True)
    if det:
        n=r;S=[[arb(0)]*n for _ in range(n)];A=T+1
        for i in range(A):S[i+1][i]=g
        for i,v in enumerate(yT):S[0][i+1]=v
        S[0][A]=yA;pos=A+1;prev=[A];k=0
        for l in range(J):
            st=[]
            for i in range(Rs[l]):
                st.append(pos);S[A][pos]=nu[l]
                for u in prev:S[pos][u]=g
                if i:S[pos][pos-1]=g**-5
                for a_ in range(s if i<Rs[l]-1 else 1):
                    if a_:S[pos][pos-1]=g
                    S[0][pos]=S[0][pos]+ys[k];k+=1;pos+=1
            prev=st
        assert pos==n and k==Rtot
        for mu in(arb(3),arb(-2)/7):
            M_=arb_mat([[(mu if i==j else 0)-S[i][j] for j in range(n)] for i in range(n)])
            t=sum((c[m]*mu**(n-m) for m in range(n+1)),arb(0));print('   det/p-1 at mu =',mu.str(4,radius=False),':',(M_.det()/t-1).str(3),flush=True)


def whole_matrix(G, s, Rs, N, k, digits):
    mp.mp.dps = digits
    G=mp.mpf(G);h=N;de=s/G**3
    n=h+N;y=[de/2+de/2*mp.mpf(i)/(n-1) for i in range(n)];a=[mp.mpf(1) if i%3 else mp.mpf(3)/4 for i in range(h)]
    def flint_roots(P, digits):
        """zeros of a real polynomial (coefficients low to high), with rigorous isolation by Arb"""
        flint.ctx.dps = digits
        f = flint.acb_poly([flint.arb(mp.nstr(c, digits)) for c in P])
        conv = lambda x: mp.mpf(x.mid().str(digits, radius=False))
        return [mp.mpc(conv(z.real), conv(z.imag)) for z in f.roots(tol=flint.arb(10)**-(digits//2), maxprec=40*digits)]


    def mul(p,q):
        r=[mp.mpf(0)]*(len(p)+len(q)-1)
        for i,u in enumerate(p):
            if u:
                for j,v in enumerate(q):r[i+j]+=u*v
        return r
    def fromroots(z):
        p=[mp.mpf(1)]
        for w in z:p=mul(p,[-w,mp.mpf(1)])
        return p                                   # low to high
    def shift(p,t):                                # p(x+t)
        p=p[:];m=len(p)
        for i in range(m):
            for j in range(m-2,i-1,-1):p[j]+=t*p[j+1]
        return p
    P0=fromroots([-v for v in y]);q=fromroots(a);d=-(sum(a)+sum(y))/N
    psi=[mp.mpf(1)]
    for R in Rs:
        q_=[mp.mpf(0)]*((R-1)*s+1)
        for j in range(R):q_[j*s]=(j+1)*(G**6/G**s)**j
        psi=mul(psi,q_)
    psi=shift(psi,-d);pk=[mp.mpf(1)]
    for _ in range(k):pk=mul(pk,psi)
    ev=lambda p,x:mp.polyval(p[::-1],x)
    # E = -p/Psi^k on the a_i (two nodes, multiplicities): solve via series around each node
    def inv(p,m):
        r=[1/p[0]]
        for i in range(1,m):r.append(-sum(p[j]*r[i-j] for j in range(1,min(i,len(p)-1)+1))*r[0])
        return r
    # Newton form with repeated nodes via Hermite divided differences; nodes a_h..a_1 grouped is not needed: solve E by CRT
    nodes=sorted(set(a));E=[mp.mpf(0)]*h
    for c in nodes:
        mu=a.count(c);oth=fromroots([x for x in a if x!=c])
        f=mul((shift(P0,c)+[mp.mpf(0)]*mu)[:mu],inv((shift(pk,c)+[mp.mpf(0)]*mu)[:mu],mu))[:mu]
        g=mul([-v for v in f],inv((shift(oth,c)+[mp.mpf(0)]*mu)[:mu],mu))[:mu]
        t=mul(shift(g,-c),oth)
        for i,v in enumerate(t):E[i]+=v
    num=mul(pk,E);num=[u+(num[i] if i<len(num) else 0) for i,u in enumerate(P0)]
    def divm(u,v):
        u=u[:];r=[]
        while len(u)>=len(v):
            c=u[-1];r.append(c)
            for i in range(len(v)):u[len(u)-len(v)+i]-=c*v[i]
            u.pop()
        return r[::-1],u
    P,rem=divm(num,q);print('division rest',mp.nstr(max(map(abs,rem)),3),' deg',len(P)-1)
    zs=flint_roots(P,mp.mp.dps);print('max |zero of P|',mp.nstr(max(map(abs,zs)),5))
    # groups: conjugate pairs together, greedy order
    un=[];
    for z in zs:
        if abs(mp.im(z))<mp.mpf(10)**-40:un.append([mp.re(z)])
        elif mp.im(z)>0:un.append([z,mp.conj(z)])
    seq=[];S=mp.mpf(0)
    while un:
        un.sort(key=lambda g:abs(S+sum(mp.re(w)-d for w in g)));g=un.pop(0);S+=sum(mp.re(w)-d for w in g);seq.append(g)
    gr=[[]];a_list=a[:]
    for g in seq:
        if len(gr)<k and len(gr[-1])>=N/k-1:gr.append([])
        gr[-1]+=g

    dig=mp.mp.dps;flint.ctx.dps=dig;toarb=lambda x:arb(mp.nstr(x,dig));tomp=lambda x:mp.mpf(x.mid().str(dig,radius=False))
    mid=lambda p:arb_poly([p[i].mid() for i in range(p.degree()+1)])
    trunc=lambda p,n:arb_poly([p[i].mid() for i in range(min(n,p.degree()+1))])
    Gi=int(G);g=arb(Gi);J=len(Rs);ncell=[(R-1)*s+1 for R in Rs];Rtot=sum(ncell);nn=n
    M=mp.zeros(nn);off=0;neg=mp.mpf(0);lo=[]
    phi=[];W=[arb(1)]
    for R in Rs:
        v=[arb(0)]*((R-1)*s+1)
        for kk in range(R):v[kk*s]=(1-arb(kk)/R)*g**(kk*(s-6))
        phi.append(arb_poly(v));W.append(W[-1]*g*R)
    cst=G**(k-1)
    for z_ in gr:
        r=len(z_);T=r-2-Rtot;assert T>=3,T
        cl=[mp.re(v) for v in fromroots([w-d for w in z_])[::-1]];c=arb_poly([toarb(v) for v in cl]);db=-c[1]/(T+1);db=db.mid()
        den=(arb_poly([arb(1),-db]))**(T+1);iv=[arb(1)]
        for m in range(1,r+1):iv.append((-sum((den[q_]*iv[m-q_] for q_ in range(1,min(m,T+1)+1)),arb(0))).mid())
        cp=trunc(c*arb_poly(iv),r+1)
        z=arb_poly([0,1]);sh=lambda p,n:arb_poly([p[i] for i in range(n,p.degree()+1)])
        h=sh(cp,1);h=-h;h=arb_poly([arb(0)]+[h[i] for i in range(1,h.degree()+1)])        # -(c-1)/z
        nu=[];MM=J+2
        for i in range(J):
            # 1/phi as power series by recursion
            inv=[arb(1)]
            for m in range(1,MM):inv.append((-sum((phi[i][k]*inv[m-k] for k in range(1,min(m,phi[i].degree())+1)),arb(0))).mid())
            q=trunc(h*arb_poly(inv),MM);q=sh(q,1);nu.append(q[0].mid()/W[i+1]);h=q-q[0]
        a=arb_poly([1]);Phi=arb_poly([1]);Phis=[Phi]
        for i in range(J):
            Phi=mid(Phi*phi[i]);Phis.append(Phi);a=a-arb_poly([arb(0)]*(i+2)+[nu[i]*W[i+1]*Phi[k] for k in range(Phi.degree()+1)])
        a=mid(a)
        # row B, T-part, in powers of zb = z/(1-db z)
        inva=[arb(1)]
        for m in range(1,T+2):inva.append((-sum((a[k]*inva[m-k] for k in range(1,min(m,a.degree())+1)),arb(0))).mid())
        sg=trunc(cp*arb_poly(inva),T+2)
        sb=[arb(0)]*(T+2);sb[0]=sg[0]
        for i in range(1,T+2):
            co=arb(1)
            for q_ in range(T+2-i):
                sb[i+q_]+=sg[i]*co;co=(co*(-db)*(i+q_)/(q_+1)).mid()
        sb=[x.mid() for x in sb]
        yT=[-sb[m]/g**(m-1) for m in range(2,T+2)];assert abs(float(sb[1].mid()))<1e-60
        lin=arb_poly([arb(1),-db]);tp=arb_poly([0])
        for m in range(T+2):tp=tp+arb_poly([arb(0)]*m+[sb[m]])*lin**(T+1-m)
        miss=c-mid(tp)*a;f=[miss[m].mid() for m in range(T+2,r+1)]
        assert max(float(abs(miss[m].mid())) for m in range(T+2))<1e-60
        yA=-f[0]/g**(T+1);f=arb_poly([-x/g**(T+1) for x in f[1:]])                      # sum_cells y*gf(cell)/z = f
        ys=[]
        for l in range(J):
            D=ncell[l];zp=arb_poly([arb(0)]+[phi[l][k] for k in range(phi[l].degree()+1)])   # degree D
            n=f.degree()+1;fl=[f[k] for k in range(max(n,0))];quo=[arb(0)]*max(n-D,0)
            for k in range(n-D-1,-1,-1):
                q=(fl[k+D]/zp[D]).mid();quo[k]=q
                for j in range(D+1):fl[k+j]=(fl[k+j]-q*zp[j]).mid()
            rem=(fl+[arb(0)]*D)[:D];pre=g*W[l]                                                 # gf/z of cell (i,a): pre*(1+..+y^{i-1})(Gz)^a * z^{l}Phi_l
            for i in range(Rs[l]):
                for a_ in range(s if i<Rs[l]-1 else 1):
                    H=lambda i:(rem[i*s+a_]/(pre*g**(i*(s-6)+a_)) if i*s+a_<D else arb(0))
                    ys.append((H(i)-H(i+1)).mid())
            f=arb_poly(quo)

        # cells
        dm=tomp(db);A=T+1
        for i in range(A):M[off+i,off+i]=d+dm;M[off+i+1,off+i]=G
        for i,v in enumerate(yT):M[off,off+i+1]=tomp(v)
        M[off,off+A]=tomp(yA);M[off+A,off+A]=d;pos=A+1;prev=[A];kk=0
        for l in range(J):
            st=[]
            for i in range(Rs[l]):
                st.append(pos);M[off+A,off+pos]=tomp(nu[l])
                for u in prev:M[off+pos,off+u]=G
                if i:M[off+pos,off+pos-1]=G**-5
                for a_ in range(s if i<Rs[l]-1 else 1):
                    M[off+pos,off+pos]=d
                    if a_:M[off+pos,off+pos-1]=G
                    M[off,off+pos]=tomp(ys[kk]);kk+=1;pos+=1
            prev=st
        assert pos==r
        F=lambda x:float(x.mid());lo.append((r,max(-F(v) for v in nu),max([0]+[-F(v) for v in yT+ys+[yA]]),F(db)))
        if off:M[off,off-1]=G
        off+=r
        cst*=G**(T+1)*G**J
        for R in Rs:cst*=G**((s-6)*(R-1))
    h=N
    for i in range(h):
        M[N+i,N+i]=a_list[i]
        if i:M[N+i,N+i-1]=G
    M[N,N-1]=1;res=E[:];ej=[mp.mpf(0)]*h
    for j in range(h):
        b=fromroots(a_list[j+1:]);cc=res[len(b)-1];ej[j]=cc/(cst*G**j)
        for i,v in enumerate(b):res[i]-=cc*v
    for j in range(h):M[0,N+j]=ej[j]
    print('blocks (r, max -row A, max -row B, d_b):',[tuple(round(v,6) for v in x) for x in lo],'sum|e_j|',mp.nstr(sum(map(abs,ej)),3))
    for x in(mp.mpf('1.7'),mp.mpf('-.4')):
        Ma=arb_mat([[toarb((x if i==j else 0)-M[i,j]) for j in range(nn)] for i in range(nn)])
        print('det/p - 1 at',x,(Ma.det()/toarb(ev(P0,x))-1).mid().str(3,radius=False))


def layers(R1, r, J):
    return [R1]+[max(1, math.ceil(math.sqrt(4*r/j)/20)) for j in range(2, J)]+[1]


if __name__ == '__main__':
    print('part 1: one block')
    one_block(20, 8, 80, [4, 2, 1, 1, 1, 1], det=True)
    for R1, T, J in ((17, 300, 20), (34, 600, 40), (68, 1200, 80)):
        one_block(20, 8, T, layers(R1, T+2+8*R1, J))
    print('part 2: whole matrix S')
    whole_matrix(30, 7, [2, 2, 1, 1], 50, 1, 300)
    whole_matrix(30, 7, [2, 2, 1, 1], 100, 2, 450)
    if '--long' in sys.argv:
        whole_matrix(30, 7, [4, 2, 1, 1], 240, 3, 1000)
