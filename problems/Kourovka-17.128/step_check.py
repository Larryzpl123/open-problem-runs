# Exact check of Theorem 2, Steps 1-4 (proof.md): the linear system given by antisymmetry, Jacobi, (1) and (2)
# on words of p letters c*d1^s*d2^t with total bidegree (I,J) has only the zero solution.
import itertools,sys
def run(p,I,J):
    # unknown e(i,j;tuple). Use canonical: ordered pair of letters (x,y) and multiset of the rest.
    var={}
    def key(x,y,rest): return (x,y,tuple(sorted(rest)))
    def term(row,co,x,y,rest):
        if x==y: return
        if x>y: x,y,co=y,x,-co
        k=key(x,y,rest); v=var.setdefault(k,len(var)); row[v]=(row.get(v,0)+co)%p
    def multis(n,I,J,mn=(0,0)):
        if n==0:
            if I==J==0: yield ()
            return
        for s in range(mn[0],I+1):
            for t in range(0,J+1):
                if (s,t)<mn: continue
                for r in multis(n-1,I-s,J-t,(s,t)): yield ((s,t),)+r
    rows=[]
    for Y in multis(p,I,J):
        S=sorted(set(Y))
        def rm(*xs):
            r=list(Y)
            for x in xs: r.remove(x)
            return r
        for x in S:                       # (1)
            r=rm(x); row={}
            for j in range(p-1): term(row,1,x,r[j],r[:j]+r[j+1:])
            rows.append(row)
        for tr in itertools.combinations(S,3):   # Jacobi
            row={}; a,b,c=tr; r=rm(a,b,c); term(row,1,a,b,r+[c]);term(row,1,b,c,r+[a]);term(row,1,c,a,r+[b]); rows.append(row)
    for d in ((1,0),(0,1)):               # (2)
        if I<d[0] or J<d[1]: continue
        for Y in multis(p,I-d[0],J-d[1]):
            ad=lambda z:(z[0]+d[0],z[1]+d[1])
            for x,y in itertools.combinations(sorted(set(Y)),2):
                r=list(Y);r.remove(x);r.remove(y);row={}
                term(row,2,ad(x),y,r);term(row,2,x,ad(y),r)
                for k in range(p-2): term(row,1,x,y,r[:k]+[ad(r[k])]+r[k+1:])
                rows.append(row)
            for x in set(z for z in Y if Y.count(z)>1):
                r=list(Y);r.remove(x);r.remove(x);row={}
                term(row,2,ad(x),x,r);term(row,2,x,ad(x),r); rows.append(row)
    piv={};rank=0
    for row in rows:
        row={k:v for k,v in row.items() if v%p}
        while row:
            k=min(row)
            if k in piv:
                f=row[k]; 
                for a,b in piv[k].items():
                    w=(row.get(a,0)-f*b)%p
                    if w: row[a]=w
                    else: row.pop(a,None)
            else:
                q=pow(row[k],-1,p); piv[k]={a:b*q%p for a,b in row.items()}; break
    return len(var)-len(piv),len(var)
if __name__=='__main__':
    for p,N in ((3,9),(5,10),(7,8)):
        out=[]
        for n in range(1,N+1):
            for I in range((n+1)//2,n+1):
                d,v=run(p,I,n-I); out.append(d)
                if d: print('NONZERO',p,I,n-I,d,v)
        print('p',p,'all bidegrees up to total',N,'dimensions:',set(out),flush=True)
