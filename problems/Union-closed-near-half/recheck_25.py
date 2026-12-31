"""Independent check of the certificates behind density 127947/3200000 < 1/25.
Usage: python3 recheck_25.py DIR   (DIR = a clone of shenhuang343/frankl; build recheck_25_leaf first)
From DIR it takes the statements of the bounds (data.py files) and the certificates, no checking code.
Per interval of a table this file prepares the grid, the lower bounds psi for the isoperimetric profile,
the exit functions and the rates (exact, then rounded outwards); recheck_25_leaf does the integer work.
The last part recomputes the final sum on its own division of the parameter space."""
import sys,os,json,gzip,subprocess
from fractions import Fraction as Q
from math import lcm,floor,ceil
from itertools import product
from functools import lru_cache
from concurrent.futures import ThreadPoolExecutor
R=os.path.abspath(sys.argv[1]); LEAF=os.path.join(os.path.dirname(os.path.abspath(__file__)),'recheck_25_leaf'); sys.path.insert(0,R); sys.dont_write_bytecode=True
from multiple.data import TABLE
from projection.data import CLAIMS as PR
from envelope.data import CLAIMS as EN
CD=10**12; TH=Q(1,3)
@lru_cache(None)
def psi(d,z):
    x=min(z,1-z)
    return min(2*x,1-x) if d==0 else x+psi(d-1,2*x)/2
@lru_cache(None)
def knots(d):
    n=2**d; return sorted({(i+t)/n for i in range(n) for t in (Q(0),TH,Q(1,2),2*TH,Q(1))})
@lru_cache(None)
def c(d,u):
    return min([Q(1)]+[psi(d,z)/z for z in [k for k in knots(d) if 0<k<=1-u]+[1-u]])
f=[0]
for i in range(300): f.append(f[-1]+bin(i).count('1'))
EX=json.load(open(R+'/multiple/exit.json'))
def exits():
    for n in (32,64,128,256):
        D=n.bit_length()-1
        P=[[1024*(D*i-2*f[i]) for i in range(n+1)]]+EX[str(n)]
        for m in range(4):
            assert len(P[m])==n+1 and P[m][0]==0 and P[m][n]==-m*1024*n
            p=P[m]; o=P[m-1] if m else None
            def tri(pts):
                lo,hi=Q(0),Q(1)
                for (u,v) in pts:
                    s=u+v; t=2*p[s//2] if s%2==0 else p[s//2]+p[s//2+1]
                    r=1024*(u-v)+p[v]-t; g1=r+p[u]; g2=r+(o[u]-1024*v) if m else g1
                    # need some x in [0,1] with x*g1+(1-x)*g2>=0
                    if g1==g2: assert g1>=0
                    elif g1>g2: lo=max(lo,Q(-g2,g1-g2))
                    else: hi=min(hi,Q(g2,g2-g1))
                assert lo<=hi,(n,m,pts)
            for v in range(n):
                tri([(v,v),(v+1,v),(v+1,v+1)])
                for u in range(v+1,n):
                    tri([(u,v),(u+1,v),(u,v+1)]); tri([(u+1,v+1),(u+1,v),(u,v+1)])
    print('exit recurrences ok',flush=True)
def interp(p,n,z):
    i=min(floor(z*n),n-1); w=z*n-i; return (p[i]*(1-w)+p[i+1]*w)/(1024*n)
def flat(t,out):
    k=len(out); out.append(None)
    if t[0]==0: assert len(t)==2; out[k]=(0,t[1],0,0)
    else:
        j,q,l,r=t; assert j>0; a=flat(l,out); b=flat(r,out); out[k]=(j,q,a,b)
    return k
def entry(e,a,p,delta,floors,claim):
    l,h=Q(e[0]),Q(e[1]); d,K,M,sharp,tree,items=e[2:]
    assert 0<=l<h<=TH and 2<=K<=512 and M in(2,3) and 2<=d<=7
    z={k for k in knots(d) if k<h}|{h}; fix=[]; one=h
    if claim:
        one=min(claim.limit,h); z.add(one)
        if claim.source:
            g=claim.source-claim.section-1; assert g>=0
            for j,b in((1,l**(g+1)),(2**g,l)):
                assert j<K; y=Q(floor(b*claim.demand/2*2**17),2**17); assert y<=h; z.add(y); fix.append((j,y))
    z=sorted(z); n=2**(d+1); P=[[psi(d,x) for x in z]]
    for m in range(2,M+1):
        P.append([interp(EX[str(n)][m-1],n,x) for x in z] if m==3 or sharp else [psi(d,x)-2*max(Q(0),x-Q(1,4)) for x in z])
    Z=lcm(*(x.denominator for x in z))
    gap=[[floor(1000*Z*(y-2*x)) for x,y in zip(z,r)] for r in P]
    v=max([p]+[w for w,_ in floors]); rate=[]
    for i in range(v+1):
        rate.append(floor(CD*c(d,max([l]+[u for w,u in floors if w<=i]))))
    last=rate.pop(); rate=sorted(min(last,r+(floor(CD*delta) if i<p else 0)) for i,r in enumerate(rate))
    De=[last-r for r in rate]; W=ceil((1-l)*sum(De))
    nodes=[]; flat(tree,nodes)
    L=[8*a,p,16*delta,K,M,len(z),Z]+[int(x*Z) for x in z]+[x for r in gap for x in r]+[z.index(one),len(fix)]
    for j,y in fix: L+=[j,z.index(y)]
    L+=[last,len(De)]+De+[W,len(nodes)]+[x for q in nodes for x in q]+[len(items)]
    for it in items:
        assert len(it)==2*M+3 and all(len(r)==K for r in it)
        for r in it: L+=r
    assert all(x==int(x) for x in L[:3])
    o=subprocess.run([LEAF],input=' '.join(str(int(x)) for x in L),capture_output=True,text=True).stdout.split()
    assert o and o[0]=='OK',(l,h,o); return int(o[1]),Q(int(o[2]),10**15)
PAR=[None,Q(13,8),Q(5,8),Q(1),Q(11,8),Q(19,8),Q(27,8),Q(35,8)]
def table(nm):
    if nm in TABLE:
        a,cap,lo,hi,p,delta,fl=TABLE[nm]; cl=None; hd,parts=json.load(open(f'{R}/multiple/tables/{nm}.json')); s=PAR.index(a)
    else:
        cl=PR.get(nm) or EN[nm]; s=cl.section; a=PAR[s]; cap,lo,hi,fl=cl.score,cl.lower,cl.upper,cl.floors
        p=max(3-s,0); delta=Q(5,16) if p else Q(0)
        hd,parts=json.load(open(f'{R}/projection/tables/{nm}.json')) if nm in PR else json.load(gzip.open(f'{R}/envelope/tables/{nm}.json.gz'))
    assert p==max(3-s,0) and delta==(Q(5,16) if p else 0) and [Q(x) for x in hd]==[a,cap,9*10**11]
    n=0; w=Q(-9); x=lo
    for e in parts:
        assert Q(e[0])==x; k,v=entry(e,a,p,delta,fl,cl); n+=k; w=max(w,v); x=Q(e[1])
    assert x==hi and w<cap,(nm,float(w),float(cap))
    return nm,n,float(w),float(cap)
def M(q,h): # sup of qz-phi(z), z<=h, from the piecewise linear lower bound for phi
    pts=[(Q(0),Q(0)),(Q(1,4),Q(1,2))]
    if h==TH: pts=[(Q(0),Q(0)),(TH,2*TH)]
    elif h==Q(3,10): pts.append((h,Q(1,2)+Q(8,3)*(h-Q(1,4))))
    elif h==Q(27,100): pts.append((h,Q(1,2)+4*(h-Q(1,4))))
    else: assert h==Q(1,4)
    return max(q*z-y for z,y in pts)
def total():
    # parameters tau_1..tau_8, b_5, b_6, b_7 in [0,1/3]; cells are cut at the constants in the hypotheses
    opt={s:[] for s in range(1,9)}
    for nm,(a,cap,lo,hi,p,dl,fl) in TABLE.items(): opt[PAR.index(a)].append((cap,lo,hi,TH,0,0,fl,nm))
    for D in (PR,EN):
        for nm,k in D.items(): opt[k.section].append((k.score,k.lower,k.upper,k.limit,k.source,k.demand,k.floors,nm))
    G=[Q(1,4),Q(27,100),Q(3,10),TH]
    for s in (6,7,8):
        a=s-Q(21,8)
        for h in G[1:]:
            for b in G:
                if b<=h: opt[s].append(((h+M(a,h)+M(a-1,b))/2,Q(0),h,b,0,0,(),f'two{s}'))
    cut={('t',s):set() for s in range(1,9)}; cut.update({('b',s):set() for s in range(5,8)})
    for s,v in opt.items():
        for cap,lo,hi,b,src,dem,fl,nm in v:
            for x in(lo,hi): cut['t',s].add(x)
            if b<TH and('b',s) in cut: cut['b',s].add(b)
            if src: cut['b',src].add(dem)
    for x in(Q(27,100),Q(3,10),Q(5,16),Q(32,100)):
        for s in(5,6,7,8): cut['t',s].add(x)
    cut['t',7]-={Q(32,100)}; cut['t',8]-={Q(32,100),Q(5,16)}; cut['t',6]-={Q(32,100),Q(5,16)}; 
    iv={k:(lambda p:list(zip(p,p[1:])))(sorted(v|{Q(0),TH})) for k,v in cut.items()}
    print({k:len(v) for k,v in iv.items()})
    keys=list(iv); idx={k:i for i,k in enumerate(keys)}
    used=set(); best=[Q(0)]*6; cells=0
    for s in opt: opt[s].sort(key=lambda r:r[0])
    def fin(n,q,T): # 2^n times the sum, rounded to multiples of 1/8 before integration
        t=Q(8*n-5)
        for s in range(1,n-1):
            w=2**(n-s); lin=(8*s-37)*floor(w*(T[s][1] if s<=8 else TH)) if s>=6 else None
            if s<=8:
                x=floor(8*w*q[s])
                if s==3: x=0 if n==10 else x//8*8
                if s==4 and n==10: x=min(x,1)
                if lin is not None: x=min(x,lin)
            else: x=lin
            t+=x
        return t/8
    for cell in product(*iv.values()):
        T={s:cell[idx['t',s]] for s in range(1,9)}; B={s:cell[idx['b',s]] for s in range(5,8)}
        if any(B[s][0]>=T[s][1] for s in B): continue   # b_s<=tau_s
        cells+=1; low={s:max(T[s][0],B[s][0] if s in B else 0) for s in T}; q=[0]
        for s in range(1,9):
            x=(s-Q(37,8))*T[s][1] if s>=6 else None; wn='lin'
            for cap,lo,hi,b,src,dem,fl,nm in opt[s]:
                if x is not None and cap>=x: break
                if T[s][0]<lo or T[s][1]>hi: continue
                if b<TH and min(T[s][1],B[s][1] if s in B else TH)>b: continue
                if src and B[src][0]<dem: continue
                if any(max(low[r] for r in range(s+1,min(8,s+v+1)+1))<u for v,u in fl): continue
                x=cap; wn=nm; break
            assert x is not None; q.append(x); used.add(wn)
        r=[sum(q[i]/2**i for i in range(1,9))+Q(43,6144)]+[fin(n,q,T) for n in(10,11,12,13,14)]
        best=[max(x,y) for x,y in zip(best,r)]
    rho=best[0]; print(cells,'cells, sum',rho,float(rho),'finite',[(n,str(x),float(x/2**n)) for n,x in zip((10,11,12,13,14),best[1:])])
    print(len(used),sorted(used))
    assert rho==Q(127947,3200000)<Q(1,25) and all(x<2**n*rho for n,x in zip(range(10,15),best[1:]))
    assert sum((s-Q(37,8))*TH/2**s for s in range(9,200))<Q(43,6144)
    for n in range(12,40): assert n-Q(5,8)+sum((s-Q(37,8))*(2**(n-s)//3-Q(2**(n-s),3)) for s in range(9,n-1))-Q(4,3)*(n-Q(37,8))<0
    for n,x in((7,1),(8,6),(9,19)): assert x<2**n*rho
    print('TOTAL OK')
if __name__=='__main__':
    names=[*TABLE,*PR,*EN]
    exits(); tot=0
    with ThreadPoolExecutor(4) as ex:
        for r in ex.map(table,names): tot+=r[1]; print(*r,flush=True)
    print('ALL OK',len(names),'tables',tot,'leaves')
    total()
