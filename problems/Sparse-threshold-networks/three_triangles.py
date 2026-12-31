import networkx as nx, itertools
from fixed_points import val
T=[(0,1,2),(3,4,5),(6,7,8)]; base=nx.Graph([e for t in T for e in itertools.combinations(t,2)])
seen=[]
cross=[(u,v) for u in range(9) for v in range(u+1,9) if u//3!=v//3]
def rec(G,i):
    for j in range(i,len(cross)):
        u,v=cross[j]
        if G.degree(u)==2 and G.degree(v)==2:
            H=G.copy(); H.add_edge(u,v)
            yield H; yield from rec(H,j+1)
L=[]
for H in rec(base,0):
    if sum(1 for v in H if H.degree(v)==2)<=1 and nx.is_connected(H) and not any(nx.is_isomorphic(H,K) for K in L): L.append(H)
print(len(L),'maximal graphs')
for H in L: print(sorted(e for e in H.edges if e[0]//3!=e[1]//3),val(H,lo=27),flush=True)
