import subprocess,time,math,networkx as nx,sys
from fixed_points import val
best=lambda n: math.comb(n,n//2)
def phi(d): return 1-math.log2(best(d+1))/(d+1)
which=sys.argv[1]
if which=='k6': print('K6',val(nx.complete_graph(6)),flush=True)
else:
  n=int(which); worst=9; cnt=0; bad=0
  out=subprocess.run(['nauty-geng','-cq',str(n)],capture_output=True,text=True).stdout.split()
  for g in out:
    G=nx.from_graph6_bytes(g.encode()); v=val(G)[0]; de=n-math.log2(v); cw=sum(phi(d) for _,d in G.degree()); cnt+=1
    if de<cw-1e-9: bad+=1; print('VIOLATION',g,v,de,cw,flush=True)
    if de-cw<worst-1e-9 and nx.density(G)<1: worst=de-cw; print('closest',g,'val',v,'def %.4f sum %.4f'%(de,cw),flush=True)
  print('n',n,'connected graphs',cnt,'violations',bad,flush=True)
