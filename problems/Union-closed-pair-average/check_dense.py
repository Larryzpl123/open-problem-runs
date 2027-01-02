# checks every step of the proof of Theorem 11 (proofs.md, section 9) on 600 random dense union-closed families
# F = all subsets minus R, 3 to 8 points, in exact fractions except for the logarithm
import random
from fractions import Fraction as Q
from math import log2
R_=random.Random(5)
def fam(n):
    "start from the cube, delete members that are not the union of two other members (keeps closure)"
    F=set(range(1<<n));target=R_.uniform(.75,1)*(1<<n);bias=R_.random();P=R_.sample(range(n),n)
    for _ in range(40*(1<<n)):
        if len(F)<=target:break
        x=R_.randrange(1,1<<n)
        if R_.random()<bias:x&=R_.randrange(1<<n)|1<<P[0]
        if x not in F or x==(1<<n)-1:continue
        sub=0;y=(x-1)&x
        ok=True;u=0
        while y:
            if y in F:u|=y
            y=(y-1)&x
        if u!=x:F.remove(x)
    return F
cnt=0;worst=9
for t in range(600):
    n=R_.choice([3,4,5,6,7,8]);F=fam(n);N=1<<n;R=[x for x in range(N) if x not in F];r=len(R);rho=Q(r,N)
    if r==0:continue
    S=set(R);f=[sum(x>>k&1 for x in F) for k in range(n)];od=sorted(range(n),key=lambda k:-f[k])
    down=[sum(1 for x in R if x>>k&1 and x^(1<<k) not in S) for k in range(n)];up=[sum(1 for x in R if not x>>k&1 and x|(1<<k) not in S) for k in range(n)]
    assert sum(down)<=r and (sum(down)+sum(up))>=r*log2(N/r)-1e-9
    de=[Q(2*sum(x>>k&1 for x in R)-r,N) for k in od]
    assert all(de[i]*N==down[od[i]]-up[od[i]] for i in range(n)) and de==sorted(de) and all(f[od[i]]==Q(N)*(1-rho-de[i])/2 for i in range(n))
    w=[]
    for i,k in enumerate(od):
        a={};b={}
        for x in F:
            e=tuple(x>>j&1 for j in od[:i]);d=b if x>>k&1 else a;d[e]=d.get(e,0)+1
        w.append(Q(2*sum(v*b.get(e,0) for e,v in a.items()),N*N))
        assert Q(1,2**(i+1))*(1-2*rho)<=w[-1]<=Q(1,2**(i+1))*(1-rho)
    lhs=sum(w[i]*N*N/2/f[od[i]] for i in range(n));sl=len(F)-1-lhs
    assert sl==-N*sum(w[i]*de[i]/(1-rho-de[i]) for i in range(n))/(1-rho)
    if rho<=Q(17,100):
        cnt+=1;assert sum(d/(1-rho-d) for d in de)<=0 and sl>=0
    worst=min(worst,float(sl/r))
print('all steps hold; families with density >= 0.83:',cnt,' smallest slack/|R| seen %.4f'%worst)
