"""Step 1. Partial triple systems on 11 points with 13 blocks, every point on a block, up to isomorphism (6196 classes),
and for each a construction plan: 4 points in general position, then points placed by the blocks, with as few parameters as possible.
Writes classes.pkl = list of (blocks, plan), and classes.txt for finite_field.cpp.   python classify.py [processes]"""
import pynauty,sys,pickle,itertools
from collections import Counter
from multiprocessing import Pool
th={5:1,6:2,7:3,8:5,9:7,10:10,11:13}
def cert(n,B):
    adj={}
    for i,b in enumerate(B): adj[n+i]=list(b)
    g=pynauty.Graph(n+len(B),adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+len(B)))])
    lab=pynauty.canon_label(g); pos={v:i for i,v in enumerate(lab)}
    return tuple(sorted(tuple(sorted(pos[x] for x in b)) for b in B))
def leave(n,B):
    c=set()
    for a,b,d in B: c|={(a,b),(a,d),(b,d)}
    return [(i,j) for i in range(n) for j in range(i+1,n) if (i,j) not in c]
def matchings(E,k,used=0,s=0):
    if k==0: yield []; return
    for i in range(s,len(E)):
        a,b=E[i]; m=(1<<a)|(1<<b)
        if used&m: continue
        for r in matchings(E,k-1,used|m,i+1): yield [E[i]]+r
def ext(arg):
    n,B,t,exact=arg; E=leave(n,B); deg=[sum(x in b for b in B) for x in range(n)]; out=set()
    for k in range(max(0,t-len(B)),n//2+1):
        if exact and len(B)+k!=t: continue
        for M in matchings(E,k):
            d=deg[:]
            for a,b in M: d[a]+=1; d[b]+=1
            if min(d)<k: continue
            if n+1==11 and (k<1): continue
            out.add(cert(n+1,list(B)+[(a,b,n) for a,b in M]))
    return out
def plans(n,B,maxp=2):
    """return best plan: (params, frame, steps). steps: (q,[(x,y),...]) all back-blocks"""
    Bs=set(map(frozenset,B)); thr=[[tuple(x for x in b if x!=q) for b in B if q in b] for q in range(n)]
    best=None
    for fr in itertools.combinations(range(n),4):
        if any(frozenset(c) in Bs for c in itertools.combinations(fr,3)): continue
        # DFS over param choices
        stack=[(fr,(),0)]; seen=set()
        while stack:
            pl,st,p=stack.pop(); S=set(pl); pl=list(pl); st=list(st)
            ch=True
            while ch:
                ch=False
                for q in range(n):
                    if q in S: continue
                    bb=[xy for xy in thr[q] if xy[0] in S and xy[1] in S]
                    if len(bb)>=2: pl.append(q);S.add(q);st.append((q,tuple(bb)));ch=True
            if len(S)==n:
                if best is None or p<best[0]: best=(p,fr,tuple(st))
                continue
            lim=(best[0] if best else maxp+1)
            if p+1>=lim: continue
            k=frozenset(S)
            if (k,p) in seen: continue
            seen.add((k,p))
            for q in range(n):
                if q in S: continue
                bb=[xy for xy in thr[q] if xy[0] in S and xy[1] in S]
                if len(bb)==1: stack.append((tuple(pl)+(q,),tuple(st)+((q,tuple(bb)),),p+1))
                elif len(bb)==0 and p+2<lim: stack.append((tuple(pl)+(q,),tuple(st)+((q,()),),p+2))
        if best and best[0]<=1: break
    return best
def plan11(B): return plans(11,B)
if __name__=='__main__':
    n=4; L={cert(4,[]),cert(4,[(0,1,2)])}
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as P:
        while n<11:
            S=set()
            for o in P.imap_unordered(ext,[(n,B,th[n+1],n+1==11) for B in L],chunksize=8): S|=o
            n+=1; L=S; print(n,'points:',len(L),'classes',flush=True)
        L=sorted(L); R=P.map(plan11,L,chunksize=16)
    print('parameters needed:',Counter(None if r is None else r[0] for r in R)); pickle.dump(list(zip(L,R)),open('classes.pkl','wb'))
    with open('classes.txt','w') as o:       # the same list as text, for finite_field.cpp
        for B,pl in zip(L,R):
            p,fr,st=pl or plans(11,B,4)
            print(p,*fr,len(st),*[x for q,bb in st for x in (q,len(bb),*sum(bb,()))],*sum(B,()),file=o)
