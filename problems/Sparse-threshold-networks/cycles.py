# max number of fixed points on cycle C_n: each x_i is any monotone-or-antitone threshold function of its two neighbours
import itertools, numpy as np, math
fs=[]
for t in itertools.product((0,1),repeat=4):
    f={(a,b):t[2*a+b] for a in(0,1) for b in (0,1)}
    if t in ((0,1,1,0),(1,0,0,1)): continue
    fs.append(f)
# state = (x_{i-1},x_i); matrix M_f[(a,b),(b,c)] = [b = f(a,c)]
Ms=[]
for f in fs:
    M=np.zeros((4,4),int)
    for a in(0,1):
        for b in(0,1):
            for c in(0,1):
                if f[a,c]==b: M[2*a+b,2*b+c]=1
    Ms.append(M)
cur={np.eye(4,dtype=int).tobytes()}
def dom(L):
    # keep componentwise maximal matrices
    L=sorted(set(L),key=lambda b:-np.frombuffer(b,int).sum()); K=[]
    for b in L:
        A=np.frombuffer(b,int)
        if not any((B>=A).all() for B in K): K.append(A)
    return [A.tobytes() for A in K]
for n in range(1,20):
    cur=dom([ (np.frombuffer(b,int).reshape(4,4)@M).tobytes() for b in cur for M in Ms])
    best=max(np.trace(np.frombuffer(b,int).reshape(4,4)) for b in cur)
    print(n,best,'3^(n/3)=%.2f'%3**(n/3),len(cur),flush=True)
