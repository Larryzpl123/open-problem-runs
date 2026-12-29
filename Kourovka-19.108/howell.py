"""Howell-type echelon forms for subgroups of (Z/N)^n with N = p^e, and the kernel of a linear map
into (Z/N)^w modulo a target subgroup. Used by check_howell.py."""
import numpy as np
def val(a,p,N):
    a=int(a)%N
    if a==0: return None
    v=0
    while a%p==0: a//=p; v+=1
    return v
def howell(R,ncols,p,N,stop=None):
    """Howell-type echelon over Z/N, N=p^e, on first `stop` columns (default all). Returns (pivot_rows, rest_rows)."""
    R=[np.array(r,dtype=np.int64)%N for r in R]
    R=[r for r in R if r.any()]
    stop=ncols if stop is None else stop
    piv=[]
    e=round(np.log(N)/np.log(p))
    for c in range(stop):
        best=None;bv=None
        for i,r in enumerate(R):
            v=val(r[c],p,N)
            if v is not None and (bv is None or v<bv): best,bv=i,v
                
        if best is None: continue
        pr=R.pop(best)
        u=(int(pr[c])//p**bv)%N
        pr=(pr*pow(u,-1,N))%N
        newR=[]
        for r in R:
            if r[c]%N:
                q=(int(r[c])//p**bv)
                r=(r-q*pr)%N
            if r.any(): newR.append(r)
        extra=(pr*p**(e-bv))%N
        if extra.any(): newR.append(extra)
        R=newR
        # reduce earlier pivots
        for k in range(len(piv)):
            cc,row=piv[k]
            if row[c]%N:
                q=int(row[c])//p**bv
                piv[k]=(cc,(row-q*pr)%N)
        piv.append((c,pr))
    return piv,R
def member(v,piv,p,N):
    v=np.array(v,dtype=np.int64)%N
    for c,row in piv:
        if v[c]%N:
            pv=int(row[c])
            if int(v[c])%pv: return False
            v=(v-(int(v[c])//pv)*row)%N
    return not v.any()
def span(R,n,p,N):
    piv,rest=howell(R,n,p,N)
    return piv
def kernel(imgs,target,w,p,N):
    m=len(imgs)
    rows=[np.concatenate([np.array(imgs[i])%N,np.eye(m,dtype=np.int64)[i]]) for i in range(m)]
    rows+=[np.concatenate([np.array(t)%N,np.zeros(m,dtype=np.int64)]) for t in target]
    piv,rest=howell(rows,w+m,p,N,stop=w)
    K=[r[w:] for r in rest if r[w:].any()]
    return [row for c,row in span(K,m,p,N)] if K else []
