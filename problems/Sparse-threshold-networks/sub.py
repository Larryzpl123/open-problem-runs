import subprocess, math, networkx as nx
from fixed_points import val
for n in range(2,9):
    out=subprocess.run(['nauty-geng','-cq','-D3',str(n)],capture_output=True,text=True).stdout.split(); bad=[]; mn=9
    for g in out:
        G=nx.from_graph6_bytes(g.encode()); e=G.number_of_edges(); lim=math.floor(2**((3*n+e)/7)+1e-9)
        if lim>=2**(n-1): continue          # trivial bound: two neighbours are never both fixed points of one network
        if val(G,lo=lim+1)[0]: bad.append(g)
    print(n,len(out),'exceed 2^((3n+e)/7):',bad,flush=True)
