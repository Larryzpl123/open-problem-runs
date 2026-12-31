# which pattern does each certificate treat?
import glob,os
got={}
for f in sorted(glob.glob('certificates/*.txt')):
    L=open(f).read().split('\n');m=int(L[0].split()[0]);A=[tuple(map(int,l.split())) for l in L[1:m+1]]
    c=lambda j,z:sum(1 for a in A if a[0]==j and a[2] and (a[1]&3)==z);s=tuple(any(a[0]==j and (a[1]&3)==3 for a in A) for j in range(3))
    assert c(0,1)==c(0,2)==c(0,0)==1;got[os.path.basename(f)[:-4]]=((c(1,1),c(1,2)),(c(2,1),c(2,2)),s)
def canon(p):
    a,b,s=p;o=[]
    for (x,y,t) in ((a,b,s),(b,a,(s[0],s[2],s[1]))): o+=[(x,y,t),(x[::-1],y[::-1],t)]
    return min(o)
have={canon(p) for p in got.values()};sp=[(1,1),(1,2),(2,1)];need={canon((a,b,(i,j,k))) for a in sp for b in sp for i in (False,True) for j in (False,True) for k in (False,True)}
print('needed patterns up to symmetry',len(need),'covered',len(need&have),'missing',need-have)
