"""Rigorous checker (interval arithmetic) of a proof tree for: W^{<=1}[f] >= C for every linear threshold function f.
Usage: verify.py tree.json.gz      needs numpy and python-flint.
Trusts: IEEE double arithmetic (every operation is widened outwards by one float) and Arb for gamma, exp, cos, sqrt.
Uses only the tree, not the search code. Facts and rules: proof.md."""
import sys,json,gzip,math,itertools,time
import numpy as np
from multiprocessing import Pool
from flint import arb
KM=2; TF=(.22,.45,.67,.89,1.)
dn=lambda x:np.nextafter(x,-np.inf); up=lambda x:np.nextafter(x,np.inf)
def ends(a):
    m=float(a.mid()); r=float(a.rad())
    if r==0 and arb(m)==a: return m,m
    r=math.nextafter(math.nextafter(r+abs(m)*2.3e-16,math.inf)*(1+1e-9),math.inf); return math.nextafter(m-r,-math.inf),math.nextafter(m+r,math.inf)
class I:
    """interval of floats or arrays"""
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=l; s.h=l if h is None else h
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I(dn(s.l+o.l),up(s.h+o.h))
    __radd__=__add__
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-(o if isinstance(o,I) else I(o)))
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o); p=(s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h)
        return I(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
def ar(a): return I(*ends(a))
def imin(a,b): return I(np.minimum(a.l,b.l),np.minimum(a.h,b.h))
TWOPI=ar(2*arb.pi())
FACT=[ar(1/arb(math.factorial(2*k))) for k in range(0,19)]
def icos(t,X):
    """enclosure of cos(tX), t,X exact floats"""
    u=I(X)*t; k=np.round(X*t/(2*math.pi)); u=u-TWOPI*I(k); a=np.maximum(np.abs(u.l),np.abs(u.h)); assert a.max()<3.3
    b=np.where((u.l<=0)&(u.h>=0),0.,np.minimum(np.abs(u.l),np.abs(u.h))); y=I(np.maximum(dn(b*b),0.),up(a*a))
    s=FACT[18]
    for j in range(17,-1,-1): s=FACT[j]-y*s
    e=1e-20  # |u|^38/38! < 1e-24 for |u|<3.3
    return I(np.maximum(dn(s.l-e),-1.),np.minimum(up(s.h+e),1.))
def F(s): return 2/(arb.pi()*s).sqrt()*((s+1)/2).gamma()/(s/2).gamma()
def low(a): return ends(a)[0]
def high(a): return ends(a)[1]
def moment(x): return min(high(arb(math.prod(range(1,2*k,2)))*x**k) for k in range(1,7))
def sq(v): return sum((arb(x)**2 for x in v),arb(0))
def shrink(lo,hi):
    lo,hi=list(lo),list(hi); r=len(lo)
    for i in range(1,r):
        a=high(1-sq(lo[:i])); hi[i]=min(hi[i],hi[i-1],high(arb(a).sqrt()) if a>0 else 0.)
    for i in range(1,r): hi[i]=min(hi[i],high(1/arb(i+1).sqrt()))
    for i in range(r-2,-1,-1): lo[i]=max(lo[i],lo[i+1])
    return lo,hi
def total(al,lo,hi,nl,nh,d):
    """lower bound of E|al e0+sum c_i e_i+tail|, c_i in [lo_i,hi_i], tail weights<=d, sum c_i^2+tail var in [nl,nh] (floats)"""
    n0=arb(al)**2+nl; n1=arb(al)**2+nh
    if low(n0)<=0: return al
    f=[low(F(n0/arb(b)**2)) for b in hi]; ft=low(F(n0/arb(d)**2)) if d>0 else 9.
    # min of sum f_i m_i + ft*m_t, m_i in [lo^2,hi^2], total>=nl : weak duality with threshold tau
    best=0.
    for tau in sorted(set(f+[ft])):
        if tau>ft: continue
        v=arb(tau)*nl
        for fi,a,b in zip(f,lo,hi): v+=(arb(fi)-tau)*arb(a if fi>=tau else b)**2
        best=max(best,low(v))
    val=arb(best)+(arb(al)**2*low(F(n0/arb(al)**2)) if al>1e-6 else 0)
    return max(low(val/n1.sqrt()),low((n0/2).sqrt()),al)
def rng(sg,lo,hi):
    """outward float range of sum sg_i w_i"""
    a=sum((arb(l if s>0 else -h) for s,l,h in zip(sg,lo,hi)),arb(0)); b=sum((arb(h if s>0 else -l) for s,l,h in zip(sg,lo,hi)),arb(0))
    return low(a),high(b)
def leaf(lo,hi,cert,C):
    th,e,z,lam,l2=cert; r=len(lo); assert z>=0 and 0<=th<=1 and all(l>=0 for _,l in lam)
    vl=max(low(1-sq(hi)),0.); vh=high(1-sq(lo)); d=min(hi[-1],high(arb(vh).sqrt())); sig=math.sqrt(vh); vm=(vl+vh)/2
    P=[(1,)+q for q in itertools.product((1,-1),repeat=r-1)]; N=len(P); ix={p:i for i,p in enumerate(P)}
    AR=[rng(p,lo,hi) for p in P]; full=list(itertools.product((1,-1),repeat=r))
    avals=sorted(set([0.]+[float(x) for x in np.round(np.linspace(.15,2.,8)*sig,6)])); na=len(avals)
    subs=[(U,sg) for k in range(r if r<=4 else KM) for U in itertools.combinations(range(r),k) for sg in itertools.product((1,-1),repeat=k) if not(k and sg[0]<0)]
    L2=arb(l2); l4=arb(0); l6=arb(0); cos=[]; mx=[]; Lam=[arb(0)]*N; sk=arb(0); sb=arb(0); V0,V1,D=arb(vl),arb(vh),arb(d)
    for i,l in lam:
        l=arb(l)
        if i==0: l4+=l; k=3*(V0+V1); b=-3*V0*V1
        elif i==1: l4-=l; k=-(6*arb(vm)-2*D**2); b=3*arb(vm)**2
        elif i==2: l6+=l; k=15*(V0**2+V0*V1+V1**2); b=15*V0**3-k*V0
        elif i<13:
            t=float(TF[(i-3)//2]*min(1.57/d,3.5/sig)); assert high(arb(t)*D)<1.5707963
            T=arb(t)
            if (i-3)%2==0:
                f0,f1=(-T**2*V0/2).exp(),(-T**2*V1/2).exp(); k=(f1-f0)/(V1-V0) if vh>vl else arb(0); cos.append((l,t)); b=f0-k*V0
            else:
                c=(T*D).cos().log()/D**2; f0=(c*vm).exp(); cos.append((-l,t)); k=-c*f0; b=-(f0-c*f0*vm)
        elif i<13+na:
            a=avals[i-13]; A=arb(a); mx.append((l,a)); k=arb(0); h=max(a,low(((A**2+V0)/2).sqrt()) if a+vl>0 else 0.)
            if a>1e-6: h=max(h,low(A**2/(A**2+V1).sqrt()*F(1+V1/A**2)+V0/(A**2+V0).sqrt()*F((A**2+V0)/D**2)))
            elif vl>1e-12: h=max(h,low(V0.sqrt()*F(V0/D**2)))
            b=-arb(h)
        else:
            U,sg=subs[i-13-na]; rest=[j for j in range(r) if j not in U]
            m=[q for q in full if all(q[u]==g for u,g in zip(U,sg))]
            for q in m: j=ix[tuple(q[0]*x for x in q)]; Lam[j]=Lam[j]+l/len(m)
            al=0.
            if U: x,y=rng(sg,[lo[u] for u in U],[hi[u] for u in U]); al=max(x,-y,0.)
            nh=high(1-sq([lo[u] for u in U])); nl=max(low(1-sq([hi[u] for u in U])),0.)
            k=arb(0); b=-arb(total(al,[lo[j] for j in rest],[hi[j] for j in rest],nl,nh,d))
        sk+=l*k; sb+=l*b
    TH,Z=arb(th),arb(z); kv=L2-sk; c=Z**2*(1-TH**2)-kv; cst=-Z**2-sq(e)-sb+kv
    c1=[2*TH*Z/N-x for x in Lam]; c2=[2*Z/N-x for x in Lam]; E=[2*sum((p*arb(q) for p,q in zip(pp,e)),arb(0))/N for pp in P]
    ic1=[ar(x) for x in c1]; ic2=[ar(x) for x in c2]; iE=[ar(x) for x in E]; ic=ar(c)
    def wpart(g):
        """lower bound of sum_i min over [lo_i,hi_i] of g_i w+c w^2"""
        o=I(0.)
        for i in range(r):
            a=I(lo[i]); b=I(hi[i]); q=imin(g[i]*a+ic*(a*a),g[i]*b+ic*(b*b)).l
            if ic.h>0:
                w0=np.clip(-(g[i].l+g[i].h)/2/(2*max(ic.h,1e-300)),lo[i],hi[i])   # tangent at w0: valid lower bound for c>=0
                s=g[i]+2*ic*I(w0); tb=imin(s*a,s*b)-ic*(I(w0)*I(w0)); q=np.where(ic.l>=0,np.maximum(q*0+tb.l,-np.inf),np.minimum(q,tb.l)) if ic.l>=0 else q-abs(ic.h)*4
            o=o+I(q)
        return o
    g0=[ar(-2*TH*Z*x) for x in e]
    brk=sorted(set([0.]+[abs(x) for q in AR for x in q]+avals)); Rm=max(6*sig,1.3*max(abs(h) for l,h in AR),1.0001*max(brk))
    lin=sum(c2,arb(0))-sum((l for l,_ in mx),arb(0)); sc=sum((abs(l) for l,_ in cos),arb(0))
    gt=wpart([I(np.array([x.l]),np.array([x.h])) for x in g0]); wt=arb(float(gt.l[0]))
    def tail(R):
        co=[-sc,lin,-L2,arb(0),l4,arb(0),l6]; R=arb(R)
        for k in range(1,7):
            if not low(sum((co[m]*math.comb(m,k)*R**(m-k) for m in range(k,7)),arb(0)))>=0: return -math.inf
        return low(sum((co[m]*R**m for m in range(7)),arb(0))+wt+cst)
    R=Rm
    while tail(R)<C:
        R*=1.3
        if R>300*Rm: return -9.
    icst=ar(cst); il2,il4,il6=ar(-L2),ar(l4),ar(l6); icos_=[(ar(l),t) for l,t in cos]; imx=[(ar(-l),a) for l,a in mx]
    M2=I(max(float(high(-2*L2)),0.)); m4=I(max(high(12*l4),0.)); m6=I(max(high(30*l6),0.)); mc=ar(sum((abs(l)*arb(t)**2 for l,t in cos),arb(0)))
    def cells(X):
        x0,x1=X[:-1],X[1:]; n=len(x0); z0=np.zeros(n)
        g=[I(np.full(n,x.l),np.full(n,x.h)) for x in g0]; OL=I(z0.copy()); OR=I(z0.copy())
        for j in range(N):
            al,ah=AR[j]; s=1 if al>=0 else -1 if ah<=0 else 0; m,M=(al,ah) if s>0 else (-ah,-al) if s<0 else (0.,max(ah,-al))
            sure=(x1<=m) if s else np.zeros(n,bool); out=x0>=M
            if s:
                f=sure*1.
                for i in range(r): g[i]=g[i]+ic1[j]*I(f*(s*P[j][i]))
                t=iE[j]*I(f*s); OL=OL+t; OR=OR+t
            inn=~sure
            vL=ic2[j]*I(x0); vR=ic2[j]*I(x1)                      # value for |A|<X (or tie)
            amb=inn&~out
            if amb.any():
                for sg,a,b in ((1,al,ah),(-1,-ah,-al)):
                    if b<=0: continue          # needs |A|>0 with this sign; A=0=X would be a tie
                    can=x0<=b; lnr=x0>=a; ae=max(a,0.)
                    bL=I(np.where(lnr,x0,ae)); bR=I(np.where(lnr,x1,ae))   # smallest |A|>=X, as a linear function on the cell
                    top=ic1[j]*b; tE=iE[j]*sg
                    for v,q in ((0,bL),(1,bR)):
                        w=imin(ic1[j]*q,top)+tE
                        if v==0: vL=I(np.where(can,np.minimum(vL.l,w.l),vL.l),vL.h)
                        else: vR=I(np.where(can,np.minimum(vR.l,w.l),vR.l),vR.h)
            f=inn
            OL=OL+I(np.where(f,vL.l,0.),np.where(f,vL.h,0.)); OR=OR+I(np.where(f,vR.l,0.),np.where(f,vR.h,0.))
        W=wpart(g); Y=I(X); Y2=Y*Y; Y4=Y2*Y2; S=il2*Y2+il4*Y4+il6*(Y4*Y2)
        for l,t in icos_: S=S+l*icos(t,X)
        for l,a in imx: S=S+l*I(np.maximum(X,a))
        h=I(x1)-I(x0); q=I(x1)*I(x1); curv=(M2+m4*q+m6*(q*q)+mc)*(h*h)*.125
        base=W-I(z0,up(curv.h))+icst
        return np.minimum((base+OL+I(S.l[:-1],S.h[:-1])).l,(base+OR+I(S.l[1:],S.h[1:])).l)
    X=np.unique(np.r_[np.linspace(0,Rm,700),Rm*np.geomspace(1,R/Rm,60) if R>Rm else [],brk,R]); X=X[X<=R]
    best=9.
    for it in range(14):
        v=cells(X); bad=np.where(~(v>=C))[0]          # NaN counts as failure
        if it==0 or len(bad)==0: best=min(best,float(v[v>=C].min()) if (v>=C).any() else 9.)
        if len(bad)==0: return min(best,float(v.min()))
        if len(bad)>20000: return float(v.min())
        # refine only the failing cells; the others are proved
        best=min(best,float(v[v>=C].min()) if (v>=C).any() else 9.)
        segs=[np.linspace(X[b],X[b+1],5) for b in bad]; 
        good=True; nx=[]
        X=None; pts=np.array(segs); 
        # evaluate each failing cell's 4 sub-cells, using one array with separate groups
        X=np.unique(pts.ravel())
        # cells between groups were already proved; mark by re-evaluating (harmless)
    return float(v.min())
def check(a):
    lo,hi,nd,C=a; lo,hi=shrink(lo,hi); k=nd[0]; r=len(lo); c=arb(C)
    if any(a>b for a,b in zip(lo,hi)): return True,k,9.
    rem=lambda m:max(high(1-sq(lo[:m])),0.)
    if k=='empty': return low(sq(lo))>=1,k,9.
    if k=='w1': b=low(arb(lo[0])**2)
    elif k=='pair': p=moment(rem(2)/(arb(lo[0])+lo[1])**2); b=low((1-arb(p))**2/2+c/4) if p<1 else -9.
    elif k=='quad':
        A=low(arb(lo[1])+lo[2]+lo[3]-hi[0]); p=moment(rem(4)/arb(A)**2) if A>0 else 9.; E0=(arb(3)/64).sqrt(); b=low(arb(9)/16*(1-arb(p))**2+(E0-p)**2) if p<low(E0) else -9.
    elif k=='hex':
        A=low(arb(lo[2])+lo[3]+lo[4]+lo[5]-hi[0]-hi[1]); p=moment(rem(6)/arb(A)**2) if A>0 else 9.; E0=(arb(600)/31/1024).sqrt(); b=low(arb(75)/128*(1-arb(p))**2+(E0-p)**2) if p<low(E0) else -9.
    elif k=='oct':
        A=low(sum((arb(x) for x in lo[3:8]),arb(0))-sum((arb(x) for x in hi[:3]),arb(0))); p=moment(rem(8)/arb(A)**2) if A>0 else 9.; E0=(arb(200)/(1+arb(200)/1225)/4**7).sqrt(); b=low(arb(1225)/2048*(1-arb(p))**2+(E0-p)**2) if p<low(E0) else -9.
    elif k=='haag': d=min(hi[-1],high((1-sq(lo)).sqrt())); b=low(arb(total(0.,lo,hi,1.,1.,d))**2)
    elif k=='lp': b=leaf(lo,hi,nd[1:],C)
    else: b=-9.
    return b>=C,k,b
def main():
    D=json.load(gzip.open(sys.argv[1],'rt')); C=D['C']; T=D['tree']; jobs=[]; used=0; t0=time.time()
    assert low(F(arb(25))**2)>=C and .64>=C       # outside the root: w1<=0.2, or w1>=0.8
    st=[('r',[.2,0.,0.],[.8,.75,.75])]
    while st:
        p,lo,hi=st.pop(); nd=T[p]; used+=1
        if nd[0] in('cut','ext'):
            lo,hi=shrink(lo,hi)
            if any(a>b for a,b in zip(lo,hi)): continue
            if nd[0]=='cut': i,m=nd[1:]; h=hi[:];h[i]=m;l=lo[:];l[i]=m; st+=[(p+'0',lo,h),(p+'1',l,hi)]
            else: st.append((p+'0',lo+[0.],hi+[hi[-1]]))
        else: jobs.append((lo,hi,nd,C))
    bad=0;mn={};cnt={}
    if len(sys.argv)>3: jobs=jobs[int(sys.argv[2])::int(sys.argv[3])]
    with Pool(4) as pool:
        for j,(ok,k,b) in zip(jobs,pool.imap(check,jobs,chunksize=4)):
            cnt[k]=cnt.get(k,0)+1;mn[k]=min(mn.get(k,9),b)
            if not ok:
                bad+=1
                if bad<8: print('BAD',k,b,j[:2],flush=True)
    print('C',C,'leaves',len(jobs),'nodes used',used,'of',len(T),cnt,'min',{k:round(float(v),9) for k,v in mn.items()},'BAD',bad,round(time.time()-t0),'s')
if __name__=='__main__': main()
