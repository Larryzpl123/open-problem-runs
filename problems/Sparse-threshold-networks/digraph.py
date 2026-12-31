# largest number of fixed points of threshold networks on every digraph with n vertices, against bounds by out-degree / in-degree
import sys, math, itertools, subprocess, networkx as nx
from fixed_points import val
class D:                       # val() only uses number_of_nodes and neighbors (= inputs)
    def __init__(s,n,inp): s.n,s.i=n,inp
    def number_of_nodes(s): return s.n
    def neighbors(s,v): return s.i[v]
def phi(d): return 1-math.log2(math.comb(d+1,(d+1)//2))/(d+1)
n=int(sys.argv[1]); a=subprocess.run(['nauty-geng','-q',str(n)],capture_output=True,text=True).stdout
out=subprocess.run(['nauty-directg','-qT'],input=a,capture_output=True,text=True).stdout.split('\n')
cnt=0; bad=[0,0]; mn=[9,9]
for l in out:
    f=list(map(int,l.split()))
    if not f: continue
    e=list(zip(f[2::2],f[3::2])); inp=[[u for u,v in e if v==w] for w in range(n)]; od=[sum(u==w for u,v in e) for w in range(n)]
    N=max(val(D(n,inp))[0],1); L=n-math.log2(N); cnt+=1
    for k,deg in enumerate((od,[len(x) for x in inp])):
        g=L-sum(map(phi,deg)); mn[k]=min(mn[k],g)
        if g<-1e-9:
            bad[k]+=1
            if bad[k]<6: print('exceeds','out' if k==0 else 'in',e,N,'gap',g,flush=True)
print('n',n,'digraphs',cnt,'violations out/in',bad,'smallest gap',mn)
