"""Compares the relations (P0), (P1), (P2) in the proof of Theorem 5 with a direct expansion.
usage: python3 theorem5_check.py            (p = 5, 7, 11, 13)

An element of c-degree k < p of Q, modulo Q'', is a combination of products [y_i,y_j]*(other letters) with coefficients that are
polynomials in the operators T_i (monomials: sorted tuples of (letter, derivation)). In c-degree p it is a combination of the
W_b^{ij}, stored under the key (b,(i,j)) with i < j."""
from collections import defaultdict
from math import factorial
# element of c-degree k<p: dict {(i,j) i<j or (i,) : {mono: coef}}, mono = sorted tuple of (pos,d) ; subset tracked separately
def padd(P,Q,c=1):
    for m,v in Q.items(): P[m]=(P.get(m,0)+c*v)%p
def shift(P,S,d):
    R={}
    for m,v in P.items():
        for s in S:
            k=tuple(sorted(m+((s,d),))); R[k]=(R.get(k,0)+v)%p
    return R
def pmul(P,Q):
    R={}
    for m,v in P.items():
        for n,w in Q.items(): k=tuple(sorted(m+n)); R[k]=(R.get(k,0)+v*w)%p
    return R
def pair(i,j): return ((i,j),1) if i<j else ((j,i),-1)
def bracket(u,Su,v,Sv,out):
    """u,v dict elements on disjoint supports; out collects final W if total p"""
    k=len(Su)+len(Sv); R=defaultdict(dict)
    if len(Su)==1 and len(Sv)==1:
        (i,),(j,)=tuple(Su),tuple(Sv); q,s=pair(i,j); padd(R[q],pmul(u[(i,)],v[(j,)]),s); return R
    if len(Sv)==1:
        b,=Sv
        for q,P in u.items():
            Z=pmul(P,v[(b,)])
            if k==p: padd(out[(b,q)],Z)
            else: padd(R[q],Z)
        return R
    if len(Su)==1:
        R=bracket(v,Sv,u,Su,(tmp:=defaultdict(dict)))
        for q in tmp: padd(out[q],tmp[q],-1)
        return defaultdict(dict,{q:{m:-x%p for m,x in P.items()} for q,P in R.items()})
    if k<p: return R  # central: irrelevant (killed by any further bracket)
    # F: [ [i,j]Pi , [k,l]Pi' ] = (-1)^{len(Sv)-2} [ [i,j]Pi Pi', [k,l] ] = sign * F_{ij|kl},  F_{ab|kl}=W_b^{kl}-W_a^{kl}
    s=(-1)**(len(Sv)-2)
    for q,P in u.items():
        for r,Q in v.items():
            Z=pmul(P,Q); a,b=q; padd(out[(b,r)],Z,s); padd(out[(a,r)],Z,-s)
    return R
def word(ls): # left normed commutator of positions
    u={(ls[0],):{():1}}; S=frozenset([ls[0]])
    for x in ls[1:]: u=bracket(u,S,{(x,):{():1}},frozenset([x]),defaultdict(dict)); S=S|{x}
    return u,S
def relation(start,xs,ds):
    """symmetrised [start; xs..., ds...]; DP over subsets"""
    ops=[('x',)+word(x) for x in xs]+[('d',d) for d in ds]; n=len(ops); st={0:(word(start))}; out=defaultdict(dict); fin={}  # fin[mask]=W-valued element
    layers={0:[(word(start)[0],word(start)[1],None)]}
    cur={0:(word(start)[0],word(start)[1],defaultdict(dict))}
    for r in range(n):
        nx={}
        for mask,(u,S,W) in cur.items():
            for q,o in enumerate(ops):
                if mask>>q&1: continue
                nm=mask|1<<q
                if o[0]=='d':
                    u2=defaultdict(dict,{k:shift(P,S,o[1]) for k,P in u.items()}); S2=S; W2=defaultdict(dict,{k:shift(P,range(p),o[1]) for k,P in W.items()}) if W else defaultdict(dict)
                else:
                    W2=defaultdict(dict); S2=S|o[2]; u2=bracket(u,S,o[1],o[2],W2) if u else defaultdict(dict)
                if nm not in nx: nx[nm]=[defaultdict(dict),S2,defaultdict(dict)]
                for k,P in u2.items(): padd(nx[nm][0][k],P)
                for k,P in W2.items(): padd(nx[nm][2][k],P)
        cur={m:tuple(v) for m,v in nx.items()}
    (u,S,W),=cur.values(); return {k:{m:c for m,c in P.items() if c} for k,P in W.items()}
def show(W): return {k:{m:c%p for m,c in P.items() if c%p} for k,P in W.items() if any(c%p for c in P.values())}
def comb(*ts):
    R={}
    for c,A,B in ts: padd(R,A if B is None else pmul(A,B),c)
    return R
def T(S,d): return {((s,d),):1 for s in S}
for p in (5,7,11,13):
    half=pow(2,-1,p); f=factorial(p-3)
    e0={(b,(0,j)):{():f} for j in range(1,p) for b in range(1,p) if b!=j}
    e1={(b,(0,1)):comb((f,T([b],0),None),(-f,T([0,1],0),None)) for b in range(2,p)}
    f=factorial(p-4); e2={}
    for b in range(3,p):
        X=[x for x in range(3,p) if x!=b]; t=[T([0,1,2],d) for d in (0,1)]; tb=[T([b],d) for d in (0,1)]; y=[T(X,d) for d in (0,1)]
        terms=[(2,t[0],t[1]),(-1,t[0],tb[1]),(-1,tb[0],t[1]),(half,t[0],y[1]),(half,y[0],t[1]),(2,tb[0],tb[1]),(half,tb[0],y[1]),(half,y[0],tb[1]),(half,y[0],y[1])]
        e2[b,(0,1)]=comb(*[(c*f,A,B) for c,A,B in terms+[(half,T([x],0),T([x],1)) for x in X]])
    ok=[show(relation(s,[(x,) for x in range(len(s),p)],d))==show(e) for s,d,e in (((0,),[],e0),((0,1),[0],e1),((0,1,2),[0,1],e2))]
    print(f"p = {p}: (P0) {ok[0]}, (P1) {ok[1]}, (P2) {ok[2]}")
