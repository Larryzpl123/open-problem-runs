"""Search for a proof tree of: W^{<=1}[f] >= C for every linear threshold function f.
usage: search.py C out.json.gz seconds
This code is not trusted: verify.py re-checks its output. If verify.py rejects a few leaves, run repair.py."""
import numpy as np, itertools, warnings
warnings.filterwarnings('ignore')
from scipy.special import gammaln
from scipy.optimize import linprog
import clarabel, scipy.sparse as sp
KM=2
def F(s): return 2/np.sqrt(np.pi*s)*np.exp(gammaln((s+1)/2)-gammaln(s/2))
def pats(r): return np.array([(1,)+q for q in itertools.product((1,-1),repeat=r-1)])
def xgrid(pts,R,n):
    g=np.r_[np.linspace(0,R,n),R*np.geomspace(1.02,3,max(n//10,14))]; p=np.asarray(pts); p=p[p<R]
    return np.unique(np.r_[g,p,p+1e-7,np.maximum(p-1e-7,0)])
def haag(ahi,alo,vlo,vhi,d):
    """lower bd of E max(a,X), a in [alo,ahi], tail var in [vlo,vhi], tail weights<=d"""
    b=np.sqrt((alo*alo+vlo)/2)
    if alo>1e-6:
        r1=np.sqrt(alo*alo+vhi); x1=alo*alo/r1*F(1+vhi/alo**2)
        r2=np.sqrt(alo*alo+vlo); x1+=vlo/r2*F(max((alo*alo+vlo)/d**2,1e-9)); b=max(b,x1)
    elif vlo>0: b=max(b,np.sqrt(vlo)*F(max(vlo/d**2,1e-9)))
    return max(b,alo)
class Box:
    def __init__(s,lo,hi,tmul=(.35,.7,1.05,1.4,1.57),ng=140):
        s.lo=lo=np.array(lo,float);s.hi=hi=np.array(hi,float);r=len(lo);s.r=r;s.P=pats(r);s.N=len(s.P)
        s.vhi=1-(lo**2).sum();s.vlo=max(1-(hi**2).sum(),0);s.d=min(hi[-1],np.sqrt(s.vhi))
        up=np.where(s.P>0,hi,-lo).__mul__(1);
        s.Ahi=(np.where(s.P>0,s.P*hi,s.P*lo)).sum(1);s.Alo=(np.where(s.P>0,s.P*lo,s.P*hi)).sum(1)
        s.t=np.array((.22,.45,.67,.89,1.))*min(1.57/s.d,3.5/np.sqrt(s.vhi))
        s.R=max(6*np.sqrt(s.vhi),1.3*np.abs(s.Ahi).max()); s.ng=ng
        ab=np.abs(np.r_[s.Ahi,s.Alo]); s.brk=np.unique(ab)
        # constraints: list of (kind,param); E psi(X) in relation with affine function of v
        s.a=np.unique(np.r_[0,np.round(np.linspace(.15,2.,8)*np.sqrt(s.vhi),6)])
    def Phi(s,X,y,z):
        """lower envelope over box of 2E_x sgn(A+eT)(B+z eT)"""
        o=np.zeros_like(X); B=s.P@y
        for j in range(s.N):
            al,ah=s.Alo[j],s.Ahi[j]
            # A>=0: value B if X<A else zX ; A<0: value -B if X<-A else zX
            v=np.full_like(X,np.inf)
            can=(X>=max(al,0 if ah>=0 else -ah, -ah if ah<0 else 0)) if al>=0 else (X>=(0 if ah>=0 else -ah))
            v=np.where(can,np.minimum(v,z*X),v)
            if ah>=0: v=np.where(X<=ah,np.minimum(v,B[j]),v)
            if al<0: v=np.where(X<=-al,np.minimum(v,-B[j]),v)
            o+=v
        return 2*o/s.N
    def rows(s):
        """(function, slope,intercept): E psi <= slope v + icpt"""
        vl,vh,d=s.vlo,s.vhi,s.d; vm=(vl+vh)/2; L=[]
        ch=lambda f:((f(vh)-f(vl))/(vh-vl) if vh>vl else 0.)
        # moments
        k=3*(vl+vh); L.append((lambda X:X**4,k,-3*vl*vh))
        L.append((lambda X:-X**4,-(6*vm-2*d*d),3*vm*vm))
        k=15*(vl*vl+vl*vh+vh*vh); L.append((lambda X:X**6,k,15*vl**3-k*vl))
        for t in s.t:
            f=lambda v:np.exp(-t*t*v/2); k=ch(f); L.append((lambda X,t=t:np.cos(t*X),k,f(vl)-k*vl))
            c=np.log(np.cos(t*d))/d**2 if t*d<np.pi/2 else -1e9
            f0=np.exp(c*vm); L.append((lambda X,t=t:-np.cos(t*X),-c*f0,-(f0-c*f0*vm)))
        for a in s.a: L.append((lambda X,a=a:-np.maximum(X,a),0.,-haag(a,a,vl,vh,d)))
        # full average over top signs
        lo,hi=s.lo,s.hi
        for m in s.subsets():
            idx,Ah,h=m; L.append((lambda X,Ah=Ah:-np.mean([np.maximum(X,a) for a in Ah],0),0.,-h))
        return L
    def subsets(s):
        r=s.r;out=[];full=np.array(list(itertools.product((1,-1),repeat=r)))
        for k in range(r if r<=4 else KM):
            for U in itertools.combinations(range(r),k):
                seen=set()
                for sg in itertools.product((1,-1),repeat=k):
                    if k and sg[0]<0: continue
                    rest=[i for i in range(r) if i not in U]
                    f=np.array([q for q in full if all(q[u]==g for u,g in zip(U,sg))])
                    H=np.where(f>0,f*s.hi,f*s.lo).sum(1);Lw=np.where(f>0,f*s.lo,f*s.hi).sum(1)
                    Ah=np.maximum(np.abs(H),np.abs(Lw))
                    al=0.
                    if k:
                        g=np.array(sg);u=list(U);h1=np.where(g>0,g*s.hi[u],g*s.lo[u]).sum();l1=np.where(g>0,g*s.lo[u],g*s.hi[u]).sum()
                        al=max(l1,-h1,0.)
                    # norm^2 = al^2+rest^2+v ; E>=sum c^2 F(n2/c^2)/n
                    n2lo=al*al+(s.lo[rest]**2).sum()+s.vlo; 
                    nr=1-(s.lo[list(U)]**2).sum() if k else 1.; nl=1-(s.hi[list(U)]**2).sum() if k else 1. # rest^2+v exactly 1-|U|^2
                    nl=max(nl,0); n2hi=al*al+nr; n2lo=al*al+nl
                    # sum c^2 F(n2/c^2) >= with c^2/n2 decreasing... F>=, use lower: weights in rest <= hi, F decreasing in c
                    val=0.;
                    if al>1e-6: val+=al*al*F(n2lo/al**2)
                    ff=[F(max(n2lo/s.hi[i]**2,1e-9)) for i in rest]; ft=F(max(n2lo/s.d**2,1e-9))
                    # rest masses c_i^2 in [lo^2,hi^2], total between nl,nr: minimise -> lo masses + remainder at smallest F, capped
                    m=[s.lo[i]**2 for i in rest]; rem=nl-sum(m); order=np.argsort(ff)
                    for i in order:
                        ex=min(max(rem,0),s.hi[rest[i]]**2-m[i]); m[i]+=ex; rem-=ex
                    val+=sum(a*b for a,b in zip(m,ff))+max(rem,0)*ft
                    out.append((U,Ah,max(val/np.sqrt(n2hi),np.sqrt(n2lo/2),al)))
        return out
    def center(s):
        """QP at the centre for y,z"""
        w=(s.lo+s.hi)/2; v=1-(w**2).sum()
        if v<=s.vhi/20: v=s.vhi/2; w=w*np.sqrt((1-v)/(w**2).sum())
        X=xgrid(np.abs(s.P@w),s.R,s.ng); n=len(X); A=s.P@w; sg=np.where(A>=0,1,-1);a=np.abs(A)
        ins=(X[None]<a[:,None]).astype(float)
        M=np.zeros((s.r+1,n))
        M[:s.r]=(s.P*sg[:,None]).T@ins/s.N; M[s.r]=((1-ins)*X).mean(0)/np.sqrt(v)
        G=[-np.eye(n)];h=[np.zeros(n)]
        c=Box(w*(1-1e-7),w*(1+1e-7),ng=s.ng); 
        for f,k,b in c.rows(): g=f(X);q=abs(k)*v+abs(b)+abs(f(np.array([np.sqrt(v)]))[0]);G.append(g[None]/q);h.append([(k*v+b)/q+1e-9])
        Aeq=np.vstack([np.ones(n),X*X/v]);beq=np.array([1,1.])
        # variables mu, u=M mu
        q=s.r+1; Pm=sp.block_diag([sp.csc_matrix((n,n)),2*sp.eye(q)]).tocsc()
        A1=sp.bmat([[sp.csc_matrix(Aeq),None],[sp.csc_matrix(M),-sp.eye(q)]]); G=np.vstack(G)
        A2=sp.hstack([sp.csc_matrix(G),sp.csc_matrix((len(G),q))])
        st=clarabel.DefaultSettings();st.verbose=False
        sol=clarabel.DefaultSolver(Pm,np.zeros(n+q),sp.vstack([A1,A2]).tocsc(),np.r_[beq,np.zeros(q),np.concatenate(h)],[clarabel.ZeroConeT(2+q),clarabel.NonnegativeConeT(len(G))],st).solve()
        x=np.array(sol.x)[n:]; return sol.obj_val,x[:s.r],x[s.r]/np.sqrt(v)
    def bound(s,yz=None):
        if yz is None:
            q,y,z=s.center()
        else: y,z=yz;q=None
        z=max(z,0); X=xgrid(s.brk,s.R,s.ng); n=len(X); L=s.rows()
        ph=s.Phi(X,y,z)
        # LP: min ph.mu - z^2 v ; mu>=0, v in [vlo,vhi]
        Aub=np.array([np.r_[f(X),-k*s.vhi] for f,k,b in L]); bub=np.array([b for f,k,b in L]); sc=np.array([abs(k)*s.vhi+abs(b)+abs(f(np.array([np.sqrt(s.vhi)]))[0]) for f,k,b in L]);
        res=linprog(np.r_[ph,-z*z*s.vhi],A_ub=Aub/sc[:,None],b_ub=bub/sc,A_eq=np.array([np.r_[np.ones(n),0],np.r_[X*X/s.vhi,-1]]),b_eq=[1,0],bounds=[(0,None)]*n+[(s.vlo/s.vhi,1)],method='highs')
        if res.status!=0: return None,q
        lam=np.maximum(-res.ineqlin.marginals,0)/sc; l2=res.eqlin.marginals[1]/s.vhi; lam[2]+=1e-6/s.vhi**3; lam[2]=max(lam[2],2e-5/s.vhi**3)
        return s.verify(y,z,lam,l2,L),q
    def verify(s,y,z,lam,l2,L,m=1500):
        """min over X of Phi - l2 X^2 + sum lam psi, + v part; Lipschitz between grid points"""
        X=xgrid(s.brk,s.R,m)
        R=s.Phi(X,y,z)-l2*X*X+sum(l*f(X) for l,(f,k,b) in zip(lam,L))
        cst=-(y**2).sum()-sum(l*b for l,(f,k,b) in zip(lam,L)); kv=-z*z+l2-sum(l*k for l,(f,k,b) in zip(lam,L))
        s.cert=(y,z,lam,l2)
        return R.min()+cst+min(kv*s.vlo,kv*s.vhi)

class Box2(Box):
    def setup(s):
        if hasattr(s,'L'): return
        s.L=s.rows(); s.na=len(s.a); r=s.r; full=list(itertools.product((1,-1),repeat=r)); key={tuple(p):i for i,p in enumerate(s.P)}
        s.sub=[]
        for k in range(r if r<=4 else KM):
            for U in itertools.combinations(range(r),k):
                for sg in itertools.product((1,-1),repeat=k):
                    if k and sg[0]<0: continue
                    c=np.zeros(s.N)
                    for q in full:
                        if all(q[u]==g for u,g in zip(U,sg)): c[key[tuple(np.array(q)*q[0])]]+=1
                    s.sub.append(c/c.sum())
        s.sub=np.array(s.sub); s.k0=13+s.na
    def joint(s,X,e,z,Lam):
        """lower envelope over A in [Alo,Ahi] of sum_x (2/N)Phi - Lam_x max(X,|A|)"""
        o=np.zeros_like(X); E=s.P@e
        for j in range(s.N):
            al,ah=s.Alo[j],s.Ahi[j]; c=2*z/s.N-Lam[j]; v=np.full_like(X,np.inf)
            v=np.where(X>=max(al,-ah,0),c*X,v)
            if ah>=0: v=np.where(X<=ah,np.minimum(v,np.minimum(c*np.maximum(X,al),c*ah)+2*E[j]/s.N),v)
            if al<0: v=np.where(X<=-al,np.minimum(v,np.minimum(c*np.maximum(X,-ah),-c*al)-2*E[j]/s.N),v)
            o+=v
        return o
    def bound2(s):
        s.setup(); q,y,z=s.center(); z=max(z,0); wc=(s.lo+s.hi)/2; e=y-z*wc
        if s.vhi<=0: return None,q
        X=xgrid(np.r_[s.brk,np.abs(s.P@wc)],s.R,s.ng); n=len(X); A=s.P@wc; a=np.abs(A); mx=np.maximum(X[None],a[:,None])
        ins=X[None]<a[:,None]; ph=(np.where(ins,(np.sign(A)*(s.P@y))[:,None],z*X)*2/s.N).sum(0)
        F1=[f(X) for f,k,b in s.L[:s.k0]]+[-(c@mx) for c in s.sub]
        sc=np.array([abs(k)*s.vhi+abs(b)+abs(f(np.array([np.sqrt(s.vhi)]))[0]) for f,k,b in s.L])
        Aub=np.array([np.r_[f,-k*s.vhi] for f,(g,k,b) in zip(F1,s.L)]);bub=np.array([b for f,k,b in s.L])
        res=linprog(np.r_[ph,0.],A_ub=Aub/sc[:,None],b_ub=bub/sc,A_eq=np.array([np.r_[np.ones(n),0],np.r_[X*X/s.vhi,-1]]),b_eq=[1,0],bounds=[(0,None)]*n+[(s.vlo/s.vhi,1)],method='highs')
        if res.status!=0: return None,q
        lam=np.maximum(-res.ineqlin.marginals,0)/sc; l2=res.eqlin.marginals[1]/s.vhi; lam[2]=max(lam[2]+1e-6/s.vhi**3,2e-5/s.vhi**3)
        X=xgrid(s.brk,s.R,1200); Lam=lam[s.k0:]@s.sub
        R=s.joint(X,e,z,Lam)-l2*X*X+sum(l*f(X) for l,(f,k,b) in zip(lam[:s.k0],s.L) if l>0)
        kv=l2-(lam*np.array([k for f,k,b in s.L])).sum(); cst=-z*z-(e**2).sum()-(lam*bub).sum()-2*z*np.maximum(e*s.lo,e*s.hi).sum()
        s.cert=(e,z,lam,l2); return R.min()+cst+min(kv*s.vlo,kv*s.vhi),q

class Box3(Box2):
    def low(s,X,e,z,th,Lam,kv):
        N=s.N; E=s.P@e; c1=2*th*z/N-Lam; c2=2*z/N-Lam
        g=np.broadcast_to((-2*th*z*e)[:,None],(s.r,len(X))).copy(); o=np.zeros_like(X)
        for j in range(N):
            al,ah=s.Alo[j],s.Ahi[j]
            sg=1 if al>=0 else -1 if ah<=0 else 0
            m,M=(al,ah) if sg>0 else (-ah,-al) if sg<0 else (0,max(ah,-al))
            sure=X<m if sg else np.zeros(len(X),bool); out=X>M; amb=~sure&~out
            if sg: g[:,sure]+=(c1[j]*sg*s.P[j])[:,None]; o[sure]+=2*sg*E[j]/N
            o[out]+=c2[j]*X[out]
            if amb.any():
                x=X[amb]; v=c2[j]*x
                if ah>=0: v=np.minimum(v,np.minimum(c1[j]*np.maximum(x,al),c1[j]*ah)+2*E[j]/N+np.where(x<=ah,0,9e9))
                if al<0: v=np.minimum(v,np.minimum(c1[j]*np.maximum(x,-ah),-c1[j]*al)-2*E[j]/N+np.where(x<=-al,0,9e9))
                o[amb]+=v
        c=z*z*(1-th*th)-kv
        for i in range(s.r):
            l,h=s.lo[i],s.hi[i]; q=np.minimum(g[i]*l+c*l*l,g[i]*h+c*h*h)
            if c>0: t=np.clip(-g[i]/(2*c),l,h); q=np.minimum(q,g[i]*t+c*t*t)
            o+=q
        return o
    def bound3(s,opts=((0,0),(0,1),(.5,0),(.5,1),(1.,0),(1.,1))):
        s.setup(); q,y,z=s.center(); z=max(z,0); wc=(s.lo+s.hi)/2
        if s.vhi<=0: return None,q
        X=xgrid(np.r_[s.brk,np.abs(s.P@wc)],s.R,s.ng); n=len(X); A=s.P@wc; a=np.abs(A); mx=np.maximum(X[None],a[:,None])
        ins=X[None]<a[:,None]; ph=(np.where(ins,(np.sign(A)*(s.P@y))[:,None],z*X)*2/s.N).sum(0)
        F1=[f(X) for f,k,b in s.L[:s.k0]]+[-(c@mx) for c in s.sub]
        sc=np.array([abs(k)*s.vhi+abs(b)+abs(f(np.array([np.sqrt(s.vhi)]))[0]) for f,k,b in s.L])
        Aub=np.array([np.r_[f,-k*s.vhi] for f,(g,k,b) in zip(F1,s.L)]);bub=np.array([b for f,k,b in s.L])
        Aeq=np.array([np.r_[np.ones(n),0],np.r_[X*X/s.vhi,-1]]); X2=xgrid(s.brk,s.R,1200); best=-9; vc=min(max(1-(wc**2).sum(),s.vlo),s.vhi)/s.vhi
        fs=np.array([f(X2) for f,k,b in s.L[:s.k0]]); ks=np.array([k for f,k,b in s.L])
        for th,fix in opts:
            res=linprog(np.r_[ph,-z*z*(1-th*th)*s.vhi],A_ub=Aub/sc[:,None],b_ub=bub/sc,A_eq=Aeq,b_eq=[1,0],bounds=[(0,None)]*n+[(vc,vc) if fix else (s.vlo/s.vhi,1)],method='highs')
            if res.status!=0: continue
            lam=np.maximum(-res.ineqlin.marginals,0)/sc; l2=res.eqlin.marginals[1]/s.vhi; lam[2]=max(lam[2]+1e-6/s.vhi**3,2e-5/s.vhi**3)
            Lam=lam[s.k0:]@s.sub; S=-l2*X2*X2+lam[:s.k0]@fs; kv=l2-lam@ks; e=y-th*z*wc
            b=(s.low(X2,e,z,th,Lam,kv)+S).min()-z*z-(e**2).sum()-lam@bub+kv
            if b>best: best=b; s.cert=(e,z,lam,l2,th); s.fix=fix
        if best==-9: return None,q
        return best,q

import sys,json,gzip,time,math,numpy as np
from multiprocessing import Pool
C=float(sys.argv[1]); RM=8
def mom(x): return min(x,3*x**2,15*x**3,105*x**4,945*x**5,10395*x**6)
K6=(1.875**2)/6
def shrink(lo,hi):
    lo,hi=list(lo),list(hi); r=len(lo)
    for i in range(1,r): hi[i]=min(hi[i],hi[i-1],math.sqrt(max(1-sum(x*x for x in lo[:i]),0)))
    for i in range(1,r): hi[i]=min(hi[i],1/math.sqrt(i+1))
    for i in range(r-2,-1,-1): lo[i]=max(lo[i],lo[i+1])
    return lo,hi
def simple(lo,hi):
    r=len(lo); s=sum(x*x for x in lo)
    if s>=1: return 'empty'
    if lo[0]**2>=C: return 'w1'
    p=mom((1-lo[0]**2-lo[1]**2)/(lo[0]+lo[1])**2)
    if p<1 and (1-p)**2/2+C/4>=C+1e-9: return 'pair'
    if r>=4:
        A=lo[1]+lo[2]+lo[3]-hi[0]
        if A>0:
            p=mom((1-sum(x*x for x in lo[:4]))/A**2)
            if p<.17 and .5625*(1-p)**2+(math.sqrt(3/64)-p)**2>=C+1e-9: return 'quad'
    if r>=6:
        A=sum(lo[2:6])-hi[0]-hi[1]
        if A>0:
            p=mom((1-sum(x*x for x in lo[:6]))/A**2)
            if p<.1 and K6*(1-p)**2+(math.sqrt(600/31/1024)-p)**2>=C+1e-9: return 'hex'
    if r>=8:
        A=sum(lo[3:8])-sum(hi[:3])
        if A>0:
            p=mom((1-sum(x*x for x in lo[:8]))/A**2); E0=math.sqrt(200/(1+200/1225)/4**7)
            if p<E0 and 1225/2048*(1-p)**2+(E0-p)**2>=C+1e-9: return 'oct'
def node(a):
    lo,hi=shrink(a[0],a[1]); path=a[2]; r=len(lo)
    if any(x>y for x,y in zip(lo,hi)): return path,['order'],[]
    k=simple(lo,hi)
    if k: return path,[k],[]
    b=Box3(lo,hi)
    if r<=3 or path[-1]!='0' or 1:
        if max(h for U,A,h in b.subsets() if not U)**2>=C+1e-9: return path,['haag'],[]
    W=max(y-x for x,y in zip(lo,hi)); q=None
    if W<.13:
        try:
            x,q=b.bound()
            if x is not None and x>=C+1e-6:
                y,z,lam,l2=b.cert; return path,['lp',0.,list(map(float,y)),float(z),[[i,float(l)] for i,l in enumerate(lam) if l>0],float(l2)],[]
            x,q=b.bound3(((1.,0),(1.,1),(.5,0)))
            if x is not None and x>=C+1e-6:
                e,z,lam,l2,th=b.cert; return path,['lp',float(th),list(map(float,e)),float(z),[[i,float(l)] for i,l in enumerate(lam) if l>0],float(l2)],[]
        except Exception as ex: pass
    if q is not None and r<RM and W<.09 and (q<C+.004 or not q<2):
        return path,['ext'],[(lo+[0.],hi+[min(hi[-1],math.sqrt(max(1-sum(x*x for x in lo),0)))],path+'0')]
    if W<.0004: return path,['fail',q],[]
    i=max(range(r),key=lambda i:(hi[i]-lo[i])*(1.2 if i==0 else 1)); m=(lo[i]+hi[i])/2
    h=hi[:];h[i]=m;l=lo[:];l[i]=m
    return path,['cut',i,m],[(lo,h,path+'0'),(l,hi,path+'1')]
if __name__=='__main__':
    T={};t0=time.time();todo=[([.2,0.,0.],[.8,.75,.75],'r')];lim=float(sys.argv[3]);last=0
    with Pool(4) as p:
        while todo and time.time()-t0<lim:
            nx=[];B=todo[:120];todo=todo[120:]
            for path,nd,ch in p.imap_unordered(node,B,chunksize=2): T[path]=nd; nx+=ch
            todo=nx+todo   # depth first
            if time.time()-last>30:
                last=time.time();k={}
                for v in T.values():
                    q=v[0]+(str(len(v[2])) if v[0]=='lp' else '');k[q]=k.get(q,0)+1
                w=sum(.5**(len(x[2])-1) for x in todo); print(round(time.time()-t0),'todo',len(todo),'open share',round(w,5),k,flush=True)
    k={}
    for v in T.values():
        q=v[0]+(str(len(v[2])) if v[0]=='lp' else '');k[q]=k.get(q,0)+1
    print('END',k,'todo',len(todo),round(time.time()-t0)); json.dump({'C':C,'tree':T,'todo':todo},gzip.open(sys.argv[2],'wt'))
    for x in todo[:5]: print(np.round(x[0],4),np.round(x[1],4))
