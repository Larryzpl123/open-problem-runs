import networkx as nx, itertools, sys, time
from fixed_points import val
def infl(H):
    H=nx.Graph(H); G=nx.Graph(); port={v:0 for v in H}
    for v in H:
        for i,j in ((0,1),(0,2),(1,2)): G.add_edge(3*v+i,3*v+j)
    for u,v in H.edges:
        G.add_edge(3*u+port[u],3*v+port[v]); port[u]+=1; port[v]+=1
    return nx.relabel_nodes(G,{v:v for v in G})
t=time.time()
if sys.argv[1]=='c4': G,lo=infl(nx.cycle_graph(4)),int(sys.argv[2]) if len(sys.argv)>2 else 116
else: G,lo=infl(nx.complete_graph(4)),211
print(sys.argv[1],sorted(d for _,d in G.degree()),'at least',lo,'?',val(G,lo=lo),'%.0fs'%(time.time()-t),flush=True)
