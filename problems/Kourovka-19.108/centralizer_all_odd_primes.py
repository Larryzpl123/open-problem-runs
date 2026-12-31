# Writes a GAP file for the group P of order p^(p^2) in centralizer_all_odd_primes.md.
# Usage: python3 centralizer_all_odd_primes.py p > Pp.g ; gap -q Pp.g < /dev/null   (GAP needs the polycyclic package)
# S = Z_p[[x,y]]/(c y, c x - N(1+y), p x), x = pi, y = eta, is computed modulo p^3 and high powers of x and y.
import itertools,sys
p=int(sys.argv[1]);M=p**3;X=p+3;Y=2*p+2
idx={(a,b):i for i,(a,b) in enumerate(sorted(((a,b) for a in range(X) for b in range(Y)),key=lambda t:(t[0]+t[1],t[0])))}
n=len(idx)
def mul(f,g):
    r={}
    for (a,b),u in f.items():
        for (c,d),v in g.items():
            if a+c<X and b+d<Y:
                k=(a+c,b+d); r[k]=(r.get(k,0)+u*v)%M
    return {k:v for k,v in r.items() if v}
def add(f,g,s=1):
    r=dict(f)
    for k,v in g.items(): r[k]=(r.get(k,0)+s*v)%M
    return {k:v for k,v in r.items() if v}
def pw(f,k):
    r={(0,0):1}
    for _ in range(k): r=mul(r,f)
    return r
one={(0,0):1};x={(1,0):1};y={(0,1):1};g=add(one,x);xi=add(one,y)
def N(u):
    r={};q=one
    for _ in range(p): r=add(r,q); q=mul(q,u)
    return r
nu=N(xi)
from math import comb
w1={(i-1,0):comb(p,i)//p for i in range(1,p)}
unit=one; # inverse of w1 mod x^X
_n=add(one,w1,-1); _q=one; unit={}
for _ in range(X): unit=add(unit,_q); _q=mul(_q,_n)
c={(0,0):M-1}
for j in range(2,p): c=mul(c,add(g,pw(xi,j),-1))
c=mul(c,unit)
def vec(f):
    v=[0]*n
    for k,u in f.items(): v[idx[k]]=u%M
    return v
val=lambda a:3 if a%p**3==0 else 2 if a%p**2==0 else 1 if a%p==0 else 0
class L: # submodule of (Z/p^3)^n in echelon form
    def __init__(s): s.r={}
    def red(s,v):
        v=v[:]
        for i in range(n):
            if v[i] and i in s.r:
                r=s.r[i]; q=v[i]//r[i]
                if q: v=[(a-q*b)%M for a,b in zip(v,r)]
        return v
    def ins(s,v):
        st=[v]
        while st:
            v=s.red(st.pop())
            i=next((i for i in range(n) if v[i]),None)
            if i is None: continue
            e=val(v[i]); w=v[i]//p**e; iv=pow(w,-1,M); v=[a*iv%M for a in v]
            old=s.r.get(i); s.r[i]=v
            if old: st.append(old)
            st.append([a*p**(3-e)%M for a in v])
    def index(s): return sum(val(s.r[i][i]) if i in s.r else 3 for i in range(n))
def ideal(gens):
    I=L()
    for f in gens:
        for (a,b) in idx: 
            m=mul(f,{(a,b):1})
            if m: I.ins(vec(m))
    return I

I=ideal([mul(c,y),add(mul(c,x),nu,-1),{(1,0):p}])
R=lambda f: I.red(vec(f)); zero=lambda f: not any(R(f))
inv={i:k for k,i in idx.items()}
B=[(i,val(I.r[i][i]) if i in I.r else 3) for i in range(n)]; assert all(e<=1 for _,e in B); cols=[i for i,e in B if e]; k=len(cols)
pc={a:p*v%M for a,v in c.items()}
print("p",p,"len",k,"pc!=0",not zero(pc),"pi^(p-1)=-p",zero(add(pw(x,p-1),{(0,0):p})),"p*pi=0",zero({(1,0):p}),file=sys.stderr)
def word(f): 
    w=R(f); w=[w[i] for i in cols]; assert all(0<=a<p for a in w); return [z for j,a in enumerate(w) if a for z in (p+1+j,a)]
m=p-1; tot=p+k
o=f'LoadPackage("polycyclic":OnlyNeeded);;\np:={p};;\ncoll:=FromTheLeftCollector({tot});;\nfor i in [1..{tot}] do SetRelativeOrder(coll,i,p); od;\n'
o+=f"SetPower(coll,{p},{word(c)});\n"
for i in range(1,p):
    s=pw(x,i-1);u=add(one,pw(x,i)); assert zero(mul(s,N(u))) and zero(add(pw(u,p),one,-1))
    o+=f"SetConjugate(coll,{p},{i},{[p,1]+word(s)});\n"
    for j,q in enumerate(cols): o+=f"SetConjugate(coll,{p+1+j},{i},{word(mul({inv[q]:1},u))});\n"
for j,q in enumerate(cols): o+=f"SetPower(coll,{p+1+j},{word({inv[q]:p})});\nSetConjugate(coll,{p+1+j},{p},{word(mul({inv[q]:1},xi))});\n"
o+='''UpdatePolycyclicCollector(coll);
Print("p = ",p,": confluent ",IsConfluent(coll),"\\n");
P0:=PcpGroupByCollector(coll);; iso:=IsomorphismPcGroup(P0);; P:=Image(iso);; gg:=List(GeneratorsOfGroup(P0),v->Image(iso,v));; x:=gg[p];; g:=gg{[1..p-1]};;
D:=DerivedSubgroup(P);; C:=Centralizer(P,x);; A:=NormalClosure(P,Subgroup(P,[x]));; K:=DerivedSubgroup(A);;
Print("logs: |P| ",LogInt(Size(P),p)," o(x) ",LogInt(Order(x),p)," |C_P(x)| ",LogInt(Size(C),p)," |A| ",LogInt(Size(A),p)," |K| ",LogInt(Size(K),p),"; P' abelian ",IsAbelian(D),"; class A ",NilpotencyClassOfGroup(A),"\\n");
hom:=NaturalHomomorphismByNormalSubgroup(A,K);; Q:=Image(hom);; q:=p^2;;
Cq:=CyclicGroup(q);; z:=First(Elements(Cq),e->Order(e)=q);;
gens:=Concatenation([Image(hom,x)],List([1..p-2],i->Image(hom,x^g[i])));;
f:=GroupHomomorphismByImages(Q,Cq,gens,Concatenation([One(Cq),z],List([3..p-1],i->One(Cq))));; Print("lambda defined ",f<>fail,"; ker chi = K ",Core(P,PreImage(hom,Kernel(f)))=K,"\\n");
if p^(p-1)<200000 then orb:=[x];; for h in g do orb:=Concatenation(List([0..p-1],e->List(orb,v->v^(h^e))));; od;
tab:=List([0..q-1],j->z^j);; ex:=List(orb,v->Position(tab,Image(f,Image(hom,v)))-1);;
Print("chi(x) = ",Sum(Collected(ex),t->t[2]*E(q)^t[1]),"\\n"); fi;
'''
print(o)
