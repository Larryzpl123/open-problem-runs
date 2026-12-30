"""Checks for constant_row_sums.pdf. Needs python-flint (pip install python-flint).

1. Builds the graph of Section 3 for m = 1..7: number of vertices 30m^2+7m+1, out-degrees at most p = 6m,
   no cycles, no double arcs; for m <= 5 its path counts are the coefficients of F_m^p.
2. For m <= 3 builds the 0-1 matrix N and compares its characteristic polynomial, modulo a prime,
   with x^(n-1-p(2m+1)) (x-p) D_m(x)^p.
3. Interval arithmetic: the inequality behind Re(zero of D_m) > -1.468/(2m+1) for every m >= 1.
4. Interval arithmetic: the auxiliary inequality of Theorem 2 with 1.77.
5. Prints rigorous values of q for some m.
"""
import sys
from flint import arb, ctx, fmpz_poly, nmod_mat, nmod_poly
sys.setrecursionlimit(10**6)
ctx.prec = 60

# ---------- the graph ----------
def setup(m):
    h=3*m; r=[0]*(h+1)
    for k in range(m):            # triangle k+1: edges 3k+1 (u,x), 3k+2 (u,u'), 3k+3 (x,u')
        r[3*k+1]=r[3*k+2]=max(0,3*k-2) ; r[3*k+3]=3*k
    return h,2*h,r
def children(s,m,h,p,r):
    if s=='root': return [mono(b,0,None,h,p,r) for b in range(1,p+1)]
    t,a=s[0],s[1]; out=[]
    if t=='A':
        e=s[2]; out=[mono(b,a,r[e],h,p,r) for b in range(a+1,p+1)]
        if e%3==0 or e>3: out.append(B(a,r[e],h))
    else:
        out=[mono(b,a,None,h,p,r) for b in range(a+1,p+1)]
        rho=h if t=='C' else s[2]
        out+=[('A',a,e) for e in range(1,rho+1)]
        if t=='C': out+=[('A',p-a,e) for e in range(p-a+1,s[2]+1)]
    return out
def B(a,rho,h): return ('B',a,min(rho,a) if a<h else rho)
def mono(b,a,rho,h,p,r):          # add the monomer of b; a = last active copy, rho = its free prefix if it has no monomer
    q=p-b
    if b>h and q>0:
        if q>a: x=h
        elif q==a and rho is not None: x=rho
        else: x=0
        if x>q: return ('C',b,x)
    return B(b,h,h)
def graph(m):
    h,p,r=setup(m); ch={}; todo=['root']
    while todo:
        s=todo.pop()
        if s not in ch: ch[s]=children(s,m,h,p,r); todo+=ch[s]
    return ch,p
def F(m):                          # lowest first in x
    P,Q=[0,1],[1]                  # in lambda, lowest first
    def ad(a,b): 
        n=max(len(a),len(b)); return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
    sh=lambda a,k,c=1:[0]*k+[c*x for x in a]
    for _ in range(m): P,Q=ad(ad(sh(P,2),P),sh(Q,1,2)),ad(sh(P,1),Q)
    return ad(P,Q)[::-1]

def matrix(ch,p):
    V=[('rho',i) for i in range(p)]+[s for s in ch if s!='root']; ix={v:i for i,v in enumerate(V)}; M=[]
    for v in V:
        c=[ix[u] for u in ch['root' if v[0]=='rho' else v]]; row=[0]*len(V)
        for j in c+(list(range(p-len(c))) if v[0]!='rho' else []): row[j]+=1
        assert sum(row)==p and max(row)==1
        M.append(row)
    assert all(M[i][i]==0 for i in range(len(V)))
    return M

# ---------- zeros of D_m: |w| = e^l, |cos(arg w)| = c ----------
K=arb('1.468'); s2=arb(2).sqrt()
def I(a,b): return arb((a+b)/2,(b-a)/2)
def gp(l,c):   # d/dl of g(l) = ln|z(2z-1)/(2-z)|, |z|=R=e^{2l}, C=cos 2theta
    R=(2*l).exp(); C=2*c*c-1
    S=4*c*c*(1-c*c); A=(2*R-C)**2+S; E=(R-2*C)**2+4*S
    return 2+ (8*R*R-4*R*C)*1/A*1 - (2*R*R-4*R*C)/E       # d/dl ln A /2 with dR/dl=2R
def gex(l,c):   # g(l) itself
    R=(2*l).exp(); C=2*c*c-1; S=4*c*c*(1-c*c)
    E=arb(((R-2*C)**2+4*S).upper())     # only a lower bound of g is needed; E=0 at z=2
    return 2*l+(((2*R-C)**2+S)/E).log()/2
def Phi(l,c,a8,b8):   # c=cos(theta)<0 handled by c->-c : |w-sqrt2|^2 = r^2+2sqrt2 r c+2, |sqrt2 w+1|^2 = 2r^2-2sqrt2 r c+1
    r=l.exp(); mb=((r*r+2*s2*r*c+2)/(2*(r-s2*c/2)**2+1-c*c)).log()/2-3*l   # equation: m*g(l) = mb; the returned second value is mb-g(l), negative when m<1.  2r^2-2s2 rc+1 = 2(r-c/s2)^2+1-c^2
    g=gex(l,c)/l if a8>0.02 else sum(gp(I(j*b8/8,(j+1)*b8/8).union(I(j*a8/8,(j+1)*a8/8)),c) for j in range(8))/8                    # g/l lies in g'([0,l])
    sh=(l.exp()+(-l).exp())/2          # sinh(l)/l in [1,cosh l]
    sh=arb(1).union(sh)
    return 2*s2*sh*c*(l+2*mb/g), mb-l*g
def rec(a,b,u,v,d=0):
    l=I(a,b); c=I(u,v); f,mb=Phi(l,c,a,b)
    if f<K or mb<0: return True
    if d>40: print('fail',a,b,u,v,f); return False
    if (b-a)/.36>(v-u): m=(a+b)/2; return rec(a,m,u,v,d+1) and rec(m,b,u,v,d+1)
    m=(u+v)/2; return rec(a,b,u,m,d+1) and rec(a,b,m,v,d+1)

# ---------- auxiliary function of Theorem 2 ----------
T=[([0,1],.5854),([-1,1],.548),([-2,1],.098),([1,-3,1],.2051),([1,-4,1],.0262),([2,-4,1],.0174),([-1,6,-5,1],.0925),([-1,8,-6,1],.0062),([-1,9,-6,1],.0098),([1,-7,13,-7,1],.0394),([1,-8,14,-7,1],.0261),([-1,11,-29,26,-9,1],.009),([-1,12,-31,27,-9,1],.0117),([-1,13,-32,27,-9,1],.007),([-1,15,-35,28,-9,1],.0141)]
def ev(q,x):
    v=arb(0)
    for c in q[::-1]: v=v*x+c
    return v
def d(q): return [k*c for k,c in enumerate(q)][1:]
def lower(a,b):
    m=arb((a+b)/2); h=(b-a)/2; X=arb((a+b)/2,h); s=arb(a)
    for q,c in T:
        v=abs(ev(q,m))+arb(h)*abs(ev(d(q),X))        # upper bound of |Q| on the box
        s-=arb(str(c))*arb(v.upper()).log()
    return s
def raux(a,b,k=0):
    if lower(a,b)>arb('1.77'): return True
    if k>45: return False
    m=(a+b)/2; return raux(a,m,k+1) and raux(m,b,k+1)

if __name__=='__main__':
    ok=True
    for m in range(1,8):
        ch,p=graph(m); order=[]; color={'root':1}; st=[('root',iter(ch['root']))]
        while st:
            v,it=st[-1]; u=next(it,None)
            if u is None: color[v]=2; order.append(v); st.pop()
            elif u not in color: color[u]=1; st.append((u,iter(ch[u])))
            else: assert color[u]==2, 'cycle'
        n=len(ch)-1+p; r=n==30*m*m+7*m+1 and len(ch['root'])==p and all(len(set(c))==len(c)<=p for c in ch.values()); t=''
        if m<=5:
            X=fmpz_poly([0,1]); f={}
            for v in order: f[v]=1+X*sum((f[u] for u in ch[v]),fmpz_poly([0]))
            r&=f['root']==fmpz_poly(F(m))**p; t=', path counts'
        if m<=3:
            P=2**61-1; D=nmod_poly(F(m)[::-1],P); x=nmod_poly([0,1],P)
            r&=nmod_mat(n,n,[c for row in matrix(ch,p) for c in row],P).charpoly()==x**(n-1-p*(2*m+1))*(x-p)*D**p; t+=', characteristic polynomial'
        ok&=r; print(f'm = {m}: n = {n}, degrees, no cycles{t}: {r}',flush=True)
    r=rec(0.,.36,0.,1.); ok&=r; print('zeros of D_m, all m >= 1:',r)
    r=raux(0.,64.); ok&=r; print('auxiliary inequality with 1.77:',r)
    for m in (1,2,3,5,7,9,10,20,40,80):
        s=max(float((-x.real).upper()) for x,_ in fmpz_poly(F(m)[::-1]).complex_roots()); n=30*m*m+7*m+1
        print(f'n = {n:6d}   q >= {1/s-1-1e-9:.4f}')
    print('ALL PASSED' if ok else 'FAILED'); sys.exit(not ok)
