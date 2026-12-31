"""Replace leaves that the rigorous checker rejects by a finer subtree. usage: repair.py C tree.json.gz"""
import sys,json,gzip
FN=sys.argv[2]; import search as S, verify as V
from multiprocessing import Pool
D=json.load(gzip.open(FN));T=D['tree'];C=D['C'];assert C==S.C
def chk(j): return j[0],V.check(j[1:])[0]
st=[('r',[.2,0.,0.],[.8,.75,.75])];J=[]
while st:
    p,lo,hi=st.pop();nd=T[p]
    if nd[0] in('cut','ext'):
        lo,hi=V.shrink(lo,hi)
        if any(a>b for a,b in zip(lo,hi)): continue
        if nd[0]=='cut': i,m=nd[1:];h=hi[:];h[i]=m;l=lo[:];l[i]=m;st+=[(p+'0',lo,h),(p+'1',l,hi)]
        else: st.append((p+'0',lo+[0.],hi+[hi[-1]]))
    else: J.append((p,lo,hi,nd,C))
if __name__=='__main__':
    with Pool(4) as q: bad={p for p,ok in q.imap_unordered(chk,J,chunksize=8) if not ok}
    todo=[(j,True) for j in J if j[0] in bad]; print('bad',len(todo)); n=0
    while todo:
        (p,lo,hi,nd,_),force=todo.pop(); lo,hi=V.shrink(lo,hi)
        if not force:
            _,nd,ch=S.node((lo,hi,p)); assert nd[0]!='fail'
            if nd[0]=='ext': T[p]=nd; todo.append(((p+'0',ch[0][0],ch[0][1],None,C),False)); continue
            if nd[0]!='cut' and V.check((lo,hi,nd,C))[0]: T[p]=nd; n+=1; continue
        i=max(range(len(lo)),key=lambda i:hi[i]-lo[i]);m=(lo[i]+hi[i])/2; T[p]=['cut',i,m]
        h=hi[:];h[i]=m;l=lo[:];l[i]=m; todo+=[((p+'0',lo,h,None,C),False),((p+'1',l,hi,None,C),False)]
    print('new leaves',n); D['tree']=T; D.pop('todo',None); json.dump(D,gzip.open(FN,'wt'))
