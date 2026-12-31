"""Step 5. An STS(19) with a sub-STS(9): the 9 points are the Hesse configuration, and any two of the other 10 points are collinear
with exactly one Hesse point.  Adds the 10 points one at a time (up to the symmetries of AG(2,3)); a labelling is kept only if all its
sub-labellings are kept and its equations have a solution with new point 0 off the 12 Hesse lines (Groebner bases over Q(w), w^2+w+1=0).
This is a necessary condition only, so the labellings kept may include degenerate ones; the point is that none is left at 10.
python hesse.py [processes]      needs Singular: put its path in SINGULAR or on PATH"""
import itertools,pynauty,subprocess,os,sys,shutil,time
from multiprocessing import Pool
H=list(itertools.product(range(3),repeat=2)); LN=[T for T in itertools.combinations(range(9),3) if all(sum(H[x][k] for x in T)%3==0 for k in (0,1))]
Z,O=(0,0),(1,0)                                      # c0+c1*w as (c0,c1)
def mul(a,b): c=a[1]*b[1]; return (a[0]*b[0]-c,a[0]*b[1]+a[1]*b[0]-c)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[0],-a[1])
def cr(a,b): return tuple(add(mul(a[i],b[j]),neg(mul(a[j],b[i]))) for i,j in ((1,2),(2,0),(0,1)))
def dt(a,b):
    r=Z
    for x,y in zip(a,b): r=add(r,mul(x,y))
    return r
W=[(1,0),(0,1),(-1,-1)]; P=[(Z,O,neg(e)) for e in W]+[(neg(e),Z,O) for e in W]+[(O,neg(e),Z) for e in W]
col={T for T in itertools.combinations(range(9),3) if dt(cr(P[T[0]],P[T[1]]),P[T[2]])==Z}; assert len(col)==12
pm=next(q for q in itertools.permutations(range(9)) if all(tuple(sorted(q[x] for x in T)) in col for T in LN)); HP=[P[pm[i]] for i in range(9)]
def cert(n,lab):                                     # lab[i,j] = Hesse point on the line of the new points i<j
    E=sorted(lab.items()); N=n+21; adj={n+9+i:[n+x for x in l] for i,l in enumerate(LN)}
    for i,((a,b),h) in enumerate(E): adj[N+i]=[a,b,n+h]
    M=N+len(E); return pynauty.certificate(pynauty.Graph(M,adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+9)),set(range(n+9,N)),set(range(N,M))]))
def extend(a):
    n,l,G=a; use=[{h for e,h in l.items() if i in e} for i in range(n)]; out={}
    def ok(q):
        for d in range(n):
            R=[x for x in range(n+1) if x!=d]
            if cert(n,{(i,j):q[R[i],R[j]] for i,j in itertools.combinations(range(n),2)}) not in G: return False
        return True
    def rec(c):
        i=len(c)
        if i==n:
            q=dict(l); q.update({(k,n):c[k] for k in range(n)})
            if ok(q): out.setdefault(cert(n+1,q),q)
            return
        for h in range(9):
            if h not in c and h not in use[i]: rec(c+[h])
    rec([]); return out
# new point 0 = (x,y,1) (z=0 is a Hesse line); new point j = v_j*(point 0) + Hesse point lab[0,j]
g=lambda c: f"({c[0]}+({c[1]})*w)"
lin=lambda v: "("+"+".join(f"{g(c)}*{m}" for c,m in zip(v,('x','y','1')) if c!=Z)+")"
def system(l,n):
    out=[]
    for j,k in itertools.combinations(range(1,n),2):
        a,b,m=HP[l[0,j]],HP[l[0,k]],HP[l[j,k]]; out.append(f"v{j}*{lin(cr(b,m))}+v{k}*{lin(cr(m,a))}+{g(dt(cr(a,b),m))}")
    return ",".join(out)
def solve(a):
    labs,n=a; o=f"ring r=(0,w),(z,{','.join(f'v{j}' for j in range(1,n))},x,y),dp; minpoly=w2+w+1; ideal J;\n"
    for l in labs: o+=f"J=std(ideal({system(l,n)},z*x*y*((x3+y3+1)^3-27*x3*y3)-1)); print(\"R \"+string(dim(J)));\n"
    r=[int(x.split()[1]) for x in subprocess.run([os.environ.get('SINGULAR') or shutil.which('Singular'),'-q'],input=o+"quit;\n",capture_output=True,text=True,check=True).stdout.splitlines() if x.startswith('R ')]
    assert len(r)==len(labs); return r
if __name__=='__main__':
    L=[{(0,1):0}]; T=time.time()
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as Q:
        for n in range(2,10):
            G={cert(n,l) for l in L}; new={}
            for o in Q.imap(extend,[(n,l,G) for l in L],chunksize=4): new={**o,**new}
            L=list(new.values()); m=len(L)
            if n+1>=5 and L: D=sum(Q.imap(solve,[(L[i:i+40],n+1) for i in range(0,m,40)]),[]); L=[l for l,d in zip(L,D) if d>=0]
            print(n+1,'points:',m,'labellings,',len(L),'kept' if n+1>=5 else '(not tested)',round(time.time()-T),'s',flush=True)
