"""Step 2. For every class: the realization space of the 11 points over Q-bar (coordinates in Z[s,t]), and the proof that no point of it
extends to 19 points realizing an STS(19) in which the 8 new points are independent.
python search.py [processes] [first] [step]    handles classes first, first+step, ...; prints a summary and every survivor"""
import pickle,itertools,sys,time
from collections import Counter
from multiprocessing import Pool
from flint import nmod_poly
from lib import C,s,t,ONE,ZERO,cross,dot,norm,key,facs
def setup(n,B,plan):
    """coords in Z[s,t]; list of components (irreducible f or None=whole parameter space); bad factor dict"""
    p,fr,st=plan
    if p>2: return 'manyparams'
    V=[None]*n
    for q,e in zip(fr,[(ONE,ZERO,ZERO),(ZERO,ONE,ZERO),(ZERO,ZERO,ONE),(ONE,ONE,ONE)]): V[q]=e
    par=[t,s]; cons=[]
    for q,bb in st:
        if len(bb)==0: V[q]=(par.pop(),par.pop(),ONE)     # off the line z=0 through frame points 0,1 (else a block)
        elif len(bb)==1:
            x,y=bb[0];u=par.pop(); V[q]=norm(tuple(u*V[x][i]+V[y][i] for i in range(3)))
        else:
            v=norm(cross(cross(V[bb[0][0]],V[bb[0][1]]),cross(V[bb[1][0]],V[bb[1][1]])))
            if v is None: return 'dead'
            V[q]=v
            for x,y in bb[2:]: cons.append(dot(cross(V[x],V[y]),v))
    BS=set(map(tuple,B)); bad={}
    for T in itertools.combinations(range(n),3):
        if T in BS: continue
        d=dot(cross(V[T[0]],V[T[1]]),V[T[2]])
        if d==0: return 'dead'
        bad.update(facs(d))
    cons=[c for c in cons if c!=0]
    if not cons: return V,[None],bad,p
    if len(cons)>1:
        fs=[{k:f for k,f in facs(c).items() if k not in bad} for c in cons]
        com=set(fs[0]).intersection(*fs[1:])
        if any(set(x)-com for x in fs) and all(set(x)-com for x in fs): return 'zerodim',V,fs,bad
        return V,[fs[0][k] for k in com],bad,p
    return V,[f for k,f in facs(cons[0]).items() if k not in bad],bad,p
def facs2(d):
    o={}
    for f,e in d.factor()[1]:
        if f.leading_coefficient()<0: f=-f
        o[key(f)]=(f,e)
    return o
def degs(f):
    d=f.degrees(); return tuple(d) if not isinstance(d,dict) else tuple(d.values())
PR=[2305843009213693951, 2305843009213693921, 2305843009213693907, 2305843009213693723, 2305843009213693693, 2305843009213693669, 2305843009213693613, 2305843009213693561, 2305843009213693549, 2305843009213693487, 2305843009213693421, 2305843009213693373, 2305843009213693277, 2305843009213693193]
def uni(h,ev,r,p):
    o={}
    for e,c in h.terms():
        a,b=e[ev],e[1-ev]; o[a]=(o.get(a,0)+int(c)*pow(r,b,p))%p
    return nmod_poly([o.get(i,0) for i in range(max(o)+1)] if o else [0],p)
def upoly(f,ev,p):
    o={}
    for e,c in f.terms(): o[e[1-ev]]=(o.get(e[1-ev],0)+int(c))%p
    return nmod_poly([o.get(i,0) for i in range(max(o)+1)],p)
def aroot(F):
    # one root in F_p of squarefree F or None
    p=F.modulus()
    for g,e in F.factor()[1]:
        if g.degree()==1: return int(-g[0]/g[1])
    return None
def ev0(c,ev,r,p): return sum(int(v)*pow(r,e[1-ev],p) for e,v in c.terms())%p
def coefs(f,ev,ph):
    o={}
    for e,c in f.terms():
        m=[0,0]; m[1-ev]=e[1-ev]; o[e[ev]]=o.get(e[ev],ZERO)+C.term(coeff=c,exp_vec=tuple(m))
    L=[o.get(i,ZERO) for i in range(max(o)+1)]
    while L and L[-1]%ph==0: L.pop()
    return L
def bareiss(M):
    M=[r[:] for r in M]; n=len(M); pv=ONE; sg=1
    for k in range(n-1):
        if M[k][k]==0:
            q=next((i for i in range(k+1,n) if M[i][k]!=0),None)
            if q is None: return ZERO
            M[k],M[q]=M[q],M[k]; sg=-sg
        for i in range(k+1,n):
            for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//pv
        pv=M[k][k]
    return M[-1][-1]*sg
def psc(cf,j):
    # j-th principal subresultant coefficient of f and f_x (coefficients low to high)
    a=cf; b=[cf[i]*i for i in range(1,len(cf))]; m,n=len(a)-1,len(b)-1; N=m+n-2*j
    if N<=0: return ONE
    row=lambda c,sh:[ (lambda i: c[i] if 0<=i<len(c) else ZERO)(col-sh) for col in range(j,j+N)]
    return bareiss([row(a,sh) for sh in range(n-j)]+[row(b,sh) for sh in range(m-j)])
def psc2(a,b,j):
    m,n=len(a)-1,len(b)-1; N=m+n-2*j
    if N<=0: return ONE
    row=lambda c,sh:[ (lambda i: c[i] if 0<=i<len(c) else ZERO)(col-sh) for col in range(j,j+N)]
    return bareiss([row(a,sh) for sh in range(n-j)]+[row(b,sh) for sh in range(m-j)])
class Comp:
    def __init__(S,B,V,f,bad,p):
        S.V,S.f,S.bad=V,f,bad; n=11; S.stat=Counter()
        S.dim=p-(f is not None)
        if f is not None:
            d=degs(f); S.ev=0 if (d[0]>0 and (d[1]==0 or d[0]<=d[1])) else 1
        pr={(b[i],b[j]) for b in B for i in range(3) for j in range(i+1,3)}
        S.L=[(i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in pr]; S.ln=[norm(cross(V[a],V[b])) for a,b in S.L]
        S.C=[]
        for i,j in itertools.combinations(range(16),2):
            a,b=S.L[i],S.L[j]
            if set(a)&set(b): continue
            v=norm(cross(S.ln[i],S.ln[j]))
            if v is None: continue
            if S.nz3(v,i,j): S.C.append(((1<<i)|(1<<j),sum(1<<x for x in a+b),v))
        S.cache={}; S.pt={}; S.tr={}
        if f is not None:
            S.RB=[]
            for b in bad.values():
                if degs(b)[S.ev]==0: S.RB.append((b,facs2(b)))
                else:
                    R=f.resultant(b,('s','t')[S.ev]); S.RB.append((b,facs2(R)))
    def zero(S,g): return g==0 or (S.f is not None and g% S.f==0)
    def nz3(S,v,i,j):
        # new point off every other line spanned by W  (all pairs of W: block lines and leave lines)
        for k in range(16):
            if k!=i and k!=j and S.zero(dot(S.ln[k],v)): return False
        w=[x for x in range(11) if x not in S.L[i]+S.L[j]]
        for x in range(11):
            if all(S.zero(c) for c in cross(v,S.V[x])): return False
        for x,y in itertools.combinations(w,2):
            if S.zero(dot(cross(S.V[x],S.V[y]),v)): return False
        return True
    def point(S,k,ph):
        """mod-p model of the fibre of f over a root of ph: (p,r,good part of f(x,r)) ; 'unk' if not certified ; 'none' if no good point"""
        if k in S.bad: return 'none'
        if k in S.pt: return S.pt[k]
        ans='unk'; ev=S.ev; phd=degs(ph)[1-ev]
        if k not in S.tr: S.tr[k]=coefs(S.f,ev,ph)
        cf=S.tr[k]; d=len(cf)-1           # degree of f(x,alpha) in char 0 (top coefficients divisible by ph removed exactly)
        if d<=0: ans='none' if d==0 else 'unk'     # f(x,alpha) a nonzero constant: no finite point
        else:
          for p in PR:
            P=upoly(ph,ev,p)
            if P.degree()!=phd or P.gcd(P.derivative()).degree()>0: continue
            r=aroot(P)
            if r is None: continue
            F=nmod_poly([ev0(c,ev,r,p) for c in cf],p)
            if F.degree()!=d: continue
            m=F.gcd(F.derivative()).degree()
            # number of distinct points must be the same in char 0: ph divides psc_0..psc_{m-1}(f,f_x)
            if m>0 and not all(psc(cf,j)%ph==0 for j in range(m)): continue
            ok=True; D=F
            for b,RF in S.RB:
                # Res(f,b) vanishes at r exactly to the order that ph has in it
                if any(kk!=k and int(upoly(q,ev,p)(r))==0 for kk,(q,e) in RF.items()): ok=False; break
                if k in RF:
                    cb=coefs(b,ev,ph)
                    if not cb: D=nmod_poly([1],p); break        # b vanishes on the whole fibre
                    B_=nmod_poly([ev0(c,ev,r,p) for c in cb],p)
                    if B_.degree()!=len(cb)-1: ok=False; break
                    g0=F.gcd(B_).degree()
                    # f(x,alpha), b(x,alpha) really have g0 common roots in char 0: ph | psc_0..psc_{g0-1}
                    S.stat['cert']+=1
                    if not all(psc2(cf,cb,j)%ph==0 for j in range(g0)): S.stat['certfail']+=1; ok=False; break
                    while True:
                        G=D.gcd(B_)
                        if G.degree()<=0: break
                        D=D//G
            if not ok: continue
            ans=(p,r,D) if D.degree()>0 else 'none'; break
        S.stat['pt_'+(ans if isinstance(ans,str) else 'ok')]+=1
        S.pt[k]=ans; return ans
    def fib(S,R,h):
        out={}
        for k,ph in facs(R).items():
            q=S.point(k,ph)
            if q=='none': continue
            if q=='unk': out[k]=None; continue
            p,r,D=q; E=D.gcd(uni(h,S.ev,r,p))
            if E.degree()>0: out[k]=E
        return out
    def con(S,a,b,w):
        """set of irreducible factors of the constraint 'new points a,b and w collinear' ; None = automatically true"""
        if a>b: a,b=b,a
        k=(a,b,w)
        if k in S.cache: return S.cache[k]
        g=dot(cross(S.C[a][2],S.C[b][2]),S.V[w])
        if S.zero(g): r=None
        else:
            F={kk:f for kk,f in facs(g).items() if kk not in S.bad}
            if S.f is None: r={k:None for k in F}
            else:
                r={}
                for h in F.values():
                    S.stat['res']+=1
                    dh=degs(h)
                    R=h if dh[S.ev]==0 else S.f.resultant(h,('s','t')[S.ev])
                    for k1,E in S.fib(R,h).items():
                        if k1 in r and r[k1] is not None: r[k1]=(None if E is None else r[k1]*E//r[k1].gcd(E))
                        elif k1 not in r: r[k1]=E
        S.cache[k]=r; return r
def meet(G,r):
    o={}
    for k,D in G.items():
        if k in r:
            E=r[k]
            if D is None: o[k]=E
            elif E is None: o[k]=D
            else:
                g=D.gcd(E)
                if g.degree()>0: o[k]=g
    return o
def search(S,out,seed=None):
    n=len(S.C); at=[[c for c in range(n) if S.C[c][0]>>e&1] for e in range(16)]
    if any(not a for a in at): return
    def go(ch,used,G,uw):   # G: dict of possible factors or None; uw: used w's for each chosen
        S.stat['node%d'%len(ch)]+=1
        if len(ch)==8: out.append(([S.C[c][0] for c in ch],None if G is None else {k:str(f) for k,f in G.items()})); return
        be=min((e for e in range(16) if not used>>e&1),key=lambda e:sum(1 for c in at[e] if not S.C[c][0]&used))
        for c in at[be]:
            m,ws,v=S.C[c]
            if m&used: continue
            def pairs(i,G,uc,nw):
                if i==len(ch): go(ch+[c],used|m,G,nw+[uc]); return
                for w in range(11):
                    if (ws|S.C[ch[i]][1]|uc|uw[i])>>w&1: continue
                    r=S.con(ch[i],c,w)
                    if r is None: G2=G
                    elif G is None: G2=r
                    else: G2=meet(G,r)
                    if G2 is not None and not G2: continue
                    pairs(i+1,G2,uc|1<<w,nw+[uw[i]|1<<w])
            pairs(0,G,ws,[])
    go(*(seed or ([],0,None,[])))
def surface(B,pl):
    """two-parameter classes, general: branch on points while every imposed collinearity is automatic"""
    V,co,bad,p=setup(11,B,pl); S=Comp(B,V,None,bad,2); n=len(S.C); out=[]; st=Counter(); jobs={}
    at=[[c for c in range(n) if S.C[c][0]>>e&1] for e in range(16)]
    if any(not a for a in at): return out,st
    def go(ch,used,uw):
        st['depth%d'%len(ch)]+=1
        if len(ch)==8: out.append('auto8'); return
        be=min((e for e in range(16) if not used>>e&1),key=lambda e:sum(1 for c in at[e] if not S.C[c][0]&used))
        for c in at[be]:
            m,ws,v=S.C[c]
            if m&used: continue
            def pairs(k,uc,nw):
                if k==len(ch): go(ch+[c],used|m,nw+[uc]); return
                for w in range(11):
                    if (ws|S.C[ch[k]][1]|uc|uw[k])>>w&1: continue
                    g=dot(cross(S.C[ch[k]][2],v),V[w])
                    if g==0: pairs(k+1,uc|1<<w,nw+[uw[k]|1<<w]); continue
                    # leave as soon as one honest constraint appears: seed = already consistent points ch, on the curve f
                    for kk,f in facs(g).items():
                        if kk not in bad: jobs.setdefault(kk,(f,set()))[1].add((tuple(S.C[x][0] for x in ch),tuple(uw)) if ch and len(ch)>1 else ((S.C[ch[0]][0],m),(1<<w,1<<w)))
            pairs(0,ws,[])
    go([],0,[])
    for k,(f,l) in jobs.items():
        T=Comp(B,V,f,bad,2); idx={c[0]:j for j,c in enumerate(T.C)}; st['curves']+=1
        for ms,uw in l:
            if any(m not in idx for m in ms): continue
            u=0
            for m in ms: u|=m
            ch=[idx[m] for m in ms]; st['seeds']+=1
            search(T,out,(ch,u,None,[a for a in uw]))
        st+=T.stat
    return out,st
def job(a):
    i,(B,pl)=a
    if pl is None: return i,'special',[],{}
    r=setup(11,B,pl)
    if isinstance(r,str): return i,r,[],{}
    if r[0]=='zerodim': return i,'zerodim',['not handled'],{}
    V,co,bad,p=r
    if not co: return i,'empty',[],{}
    if any(p-(f is not None)==2 for f in co): o,st=surface(B,pl); return i,'surface',o,dict(st)
    out=[]; st=Counter()
    for f in co: S=Comp(B,V,f,bad,p); search(S,out); st+=S.stat
    return i,'curve',out,dict(st)
if __name__=='__main__':
    a=[int(v) for v in sys.argv[1:]]+[4,0,1][len(sys.argv)-1:]; L=list(enumerate(pickle.load(open('classes.pkl','rb'))))[a[1]::a[2]]
    kind=Counter(); st=Counter(); surv=[]; special=[]; T=time.time()
    with Pool(a[0]) as P:
        for n,(i,k,out,q) in enumerate(P.imap_unordered(job,L),1):
            kind[k]+=1; st.update(q)
            if k=='special': special.append(i)
            if out: surv.append((i,out)); print('SURVIVOR',i,str(out)[:200],flush=True)
            if n%500==0: print(n,'classes,',round(time.time()-T),'s',flush=True)
    print('classes by type:',dict(kind)); print('statistics:',dict(st)); print('left to special.py:',sorted(special)); print('survivors:',len(surv))
