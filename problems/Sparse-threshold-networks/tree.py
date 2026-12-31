# fixed points of trees of triangles joined by single edges, any threshold functions (asymmetric allowed)
import itertools, numpy as np
def ltf(k):
    out=[]
    for t in itertools.product((0,1),repeat=1<<k):
        ok=True; sums={}
        for a in range(1<<k):
            for b in range(a,1<<k):
                key=tuple(((a>>i)&1)+((b>>i)&1) for i in range(k)); sums.setdefault(key,set()).add(t[a]+t[b])
        if any({0,2}<=v for v in sums.values()): continue
        out.append(t)
    return out
L2,L3=ltf(2),ltf(3); print(len(L2),len(L3))
def pareto(S):
    S=sorted(set(S),key=lambda v:-sum(v)); K=[]
    for v in S:
        if not any(all(a>=b for a,b in zip(u,v)) for u in K): K.append(v)
    return K
# message of a rooted branch: F[x_a][x_p] = number of consistent states below, a = top vertex of branch, p = parent vertex
def branch(m1,m2):
    """triangle a,b,c; a joined to parent p; b (c) joined to child whose message is m1 (m2) or None"""
    res=set()
    def tab(m):   # possible count tables  g[x_b][x_a,x_c] for vertex b incl. its child branch
        out=set()
        if m is None:
            for t in L2: out.add(tuple(int(t[q]==x) for x in (0,1) for q in range(4)))
        else:
            for t in L3:
                for M in m:
                    # child top y, parent x_b=x : M[2*y+x]
                    out.add(tuple(sum(M[2*y+x]*int(t[q+4*y]==x) for y in (0,1)) for x in (0,1) for q in range(4)))
        return pareto(out)
    B,C=tab(m1),tab(m2)
    BC=set()
    for g in B:
        for h in C:
            # sum over b,c for each a : but f_a depends on b,c,p ; keep table [a][b][c]
            BC.add(tuple(g[4*b+(a+2*c)]*h[4*c+(a+2*b)] for a in (0,1) for b in (0,1) for c in (0,1)))
    BC=pareto(BC)
    for T in BC:
        for t in L3:
            res.add(tuple(sum(T[4*a+2*b+c]*int(t[b+2*c+4*p]==a) for b in (0,1) for c in (0,1)) for a in (0,1) for p in (0,1)))
    return pareto(res)
def join(m1,m2): # edge between two branch tops
    return max(sum(a[2*x+y]*b[2*y+x] for x in (0,1) for y in (0,1)) for a in m1 for b in m2)
leaf=branch(None,None); two=branch(leaf,None); three=branch(two,None); star=branch(leaf,leaf)
print('messages',len(leaf),len(two),len(three),len(star))
print('2 triangles',join(leaf,leaf),'3',join(leaf,two),'4 path',join(two,two),'4 star',join(leaf,star),'5',join(two,star),join(two,three),'6',join(star,star),join(three,three))
print('leaf messages F[a][p] flattened (a,p)=00,01,10,11:',leaf); print('two',two); print('star',star[:8]); print('three',three)
