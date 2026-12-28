import sys, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
def build(I,J,selfm):
    # rulers 0..I-1; pairs (0,1),(2,3),...; the last `selfm` rulers are self-mirror
    N=I*J; pool=IDPool(); cnf=CNF(); x=lambda r,p: pool.id(('x',r,p))
    npair=(I-selfm)//2; sig={}
    for i in range(npair): sig[2*i]=2*i+1; sig[2*i+1]=2*i
    for r in range(I-selfm,I): sig[r]=r
    for p in range(1,N+1):
        cnf.extend(CardEnc.equals([x(r,p) for r in range(I)],1,vpool=pool,encoding=EncType.pairwise).clauses)
        for r in range(I):
            a,b=x(r,p),x(sig[r],N+1-p); cnf.append([-a,b]); cnf.append([a,-b])
    for r in range(I):
        cnf.extend(CardEnc.equals([x(r,p) for p in range(1,N+1)],J,vpool=pool,encoding=EncType.seqcounter).clauses)
        for d in range(1,N):
            ys=[]
            for p in range(1,N-d+1):
                y=pool.id(('y',r,p,d)); ys.append(y); cnf.append([-x(r,p),-x(r,p+d),y])
            if len(ys)>1: cnf.extend(CardEnc.atmost(ys,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    cnf.append([x(0,1)])
    return cnf,x,N
I=int(sys.argv[1]); J=I+2; selfm=int(sys.argv[2]); solver=sys.argv[3]
cnf,x,N=build(I,J,selfm); t=time.time()
with Solver(name=solver,bootstrap_with=cnf.clauses) as s:
    ok=s.solve()
    if not ok: print(f"I={I} selfmirror={selfm} {solver}: UNSAT {time.time()-t:.0f}s"); sys.exit()
    m=set(v for v in s.get_model() if v>0); R=[[p for p in range(1,N+1) if x(r,p) in m] for r in range(I)]
pts=sorted(p for r in R for p in r); assert pts==list(range(1,N+1))
for r in R:
    D=[b-a for i,a in enumerate(r) for b in r[i+1:]]; assert len(r)==J and len(D)==len(set(D))
print(f"I={I} selfmirror={selfm} {solver}: FOUND {time.time()-t:.0f}s  "+' '.join('{'+','.join(map(str,r))+'}' for r in R),flush=True)
