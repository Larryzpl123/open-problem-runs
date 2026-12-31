# Full recomputation of the section 5 table on the certificate's own grid (floating point; certificate read as numbers)
import numpy as np,ctypes as ct,sys,time
from multiprocessing import Pool
src=open('kfloat.py').read();exec(src.split('groups=[]')[0])
groups=[]
for _ in range(cnt):
    a=next(L);nm=a[0];ntt,nd,nb,ny,nv,nz=map(int,a[1:]);bands,B,Y,V,Z=[I(next(L)) for _ in range(5)]
    a=list(map(int,next(L)));ns=a[0];cuts=np.array(a[1:ns+2])*U;pid=a[ns+2:];nodes={}
    for _ in range(ntt):a=list(map(int,next(L)));nodes[a[0]]=(a[1]*U,a[2]*U,a[3]*U,a[4]*U,I(next(L)),I(next(L)))
    groups.append((nm,bands,B,Y,V,Z,cuts,pid,nodes,[W.pop(0) for _ in range(nd-1)]))
exec('ho=(1-tau)'+src.split('ho=(1-tau)')[1].split('def Emin')[0])
ln=np.log
def dh(x):return ln((1-x)/x)
def tang(fm,dm,m,e,fe):return fm+dm*(e-m)-fe
def corr(X,rate):
    X=np.asarray(X);m=(X[1:]+X[:-1])/2;e0=(h(m)+dh(m)*(X[:-1]-m)-h(X[:-1]))*rate;e1=(h(m)+dh(m)*(X[1:]-m)-h(X[1:]))*rate
    o=np.zeros(len(X));o[:-1]=np.maximum(o[:-1],e0);o[1:]=np.maximum(o[1:],e1);return o
def Jt(d,l,r):      # midpoint tangent of J(d,.) at l and r
    m=(l+r)/2;f=J(d,m);g=np.where(m>0,ln((d+m)/np.where(m>0,m,1)),0);return f+g*(l-m),f+g*(r-m)
def Eexact(y,v,b,z,pot):
    kn=pot[0];Lk=-np.log1p(-kn);f=lambda x:np.minimum(ho*(x-u(x)),u(x));a0=y*v;c=[v*u(y)-y*b,1-v-b-max(0,1-2*y),v*f(y)-y*z,b*f(y)-u(y)*z]
    if y==0:return 0*v
    t=np.maximum(a0,kn[-1]);best=np.where(a0>=1,0,-a0*ln(np.maximum(t,1e-300))-xl(0)-(1-a0)*np.log1p(-np.minimum(t,1-1e-16)))+sum(q*P[-1] for q,P in zip(c,pot[1:]))
    for j in range(len(kn)-1):
        dl=Lk[j+1]-Lk[j];g=sum(q*(P[j+1]-P[j]) for q,P in zip(c,pot[1:]))/dl;st=sum(q*P[j] for q,P in zip(c,pot[1:]))
        r=np.where(1+g>0,a0/np.where(1+g>0,1+g,1),1.);r=np.clip(r,max(kn[j],1e-300),kn[j+1]);Lr=-np.log1p(-r)
        best=np.minimum(best,-a0*ln(r)+(1-a0)*Lr+st+g*(Lr-Lk[j]))
    return np.where(v==0,0,best)
geo={}
def geometry(gi,pi):
    if (gi,pi) in geo:return geo[gi,pi]
    nm,bands,B,Y,V,Z=groups[gi][:6];cv=[];cb=[];cz=[];cj=[]
    for v in V:
        ub=min(v,1-v);t=min(ub,(1-tau)/tau*v);bs=np.sort(np.r_[Z*ub,t,t]);roof=np.maximum(0,np.minimum(bs,ho*(v-bs)));jv=np.zeros(len(bs))
        for i in range(len(bs)-1):
            x,yy=Jt(1-v,bs[i],bs[i+1]);jv[i]=max(jv[i],x);jv[i+1]=max(jv[i+1],yy)
        for bb,rr,jj in zip(bs,roof,jv):cv+=[v,v];cb+=[bb,bb];cz+=[0,rr];cj+=[jj,jj]
    cv,cb,cz,cj=map(np.array,(cv,cb,cz,cj));H=np.stack([Eexact(y,cv,cb,cz,pots[pi]) for y in Y]);geo[gi,pi]=(cv,cb,cj,H);return geo[gi,pi]
lib=ct.CDLL('./kfull.so');DP=ct.POINTER(ct.c_double)
def job(a):
    gi,j,st,sp,pi,need,scale=a;nm,bands,B,Y,V,Z,cuts,pid,nodes,Wg=groups[gi];cv,cb,cj,H=geometry(gi,pi);om,sig,d1,sh,nu,ze=nodes[j]
    k,lam,aa,d0,PN,AB,dall=coef(j,nm!='R');k-=s*sh;aa+=sh;d2=dall-d1;dW=Wg[0][3];assert -1e-9<=d2<=dW+1e-9 and k>=0
    Bl,Br=B[st:sp],B[st+1:sp+1];m=sp-st;be=np.stack([Bl,Br],1).ravel();T=np.stack(Jt(p,Bl,Br),1).ravel();nuc=nu[2*st:2*sp];zc=ze[2*st:2*sp]
    slope=sum((aP+p*aN)*L0 for aP,aN in PN);lin=sum((aP+p*aN)*C*p for aP,aN in PN)
    assert (nuc[::2]>=nuc[1::2]-1e-15).all() and (np.minimum(zc[::2],zc[1::2])+lam*np.log1p(Bl/p)+C*sum(aP+p*aN for aP,aN in PN)>=om-1e-12).all()
    fixed=lin+slope*be+lam*T-nuc*be-sig;wi=[Wg[np.searchsorted(bands,x,'right')-1] for x in np.repeat(Bl,2)]
    cy=k*h(Y)-d1*G(Y,zs)+corr(Y,k+d1*(Y[1:]<=zs+1e-12));Rm=np.stack([fixed-np.array([np.interp(q,w[5],w[6]) for w in wi])+(dW-d2)*G(q,zs)+zc*(q-s) for q in Y])*1.
    Hc=H-cy[:,None];Lq=np.zeros((len(Y),len(cv)));vi=np.repeat(np.arange(len(V)),len(cv)//len(V))
    for i,q in enumerate(Y):
        rg=sum(A*q+Bs*(1-q) for A,Bs in AB);rate=aa*q+d0*(1-q)+rg*(V[1:]<=.5+1e-12);cr=-aa*q*h(V)+rg*G(V,.5)-corr(V,rate);Lq[i]=cr[vi]-d0*(1-q)*cj
    mix=np.array([np.min(abs(Wg[0][5]-q))<1e-13 for q in Y],np.int32);q0=min((-d0*T-Rm[0]-cy[0]).min(),9) if Y[0]==0 else 9
    P=lambda x:np.ascontiguousarray(x,float).ctypes.data_as(DP);out=np.zeros(4);t0=time.time()
    arrs=[np.ascontiguousarray(x,float) for x in (Y,u(Y),cb,cv,Hc,Lq,Rm+scale,nuc,be)];mi=np.ascontiguousarray(mix)
    bad=lib.run(len(Y),len(cv),m,*[x.ctypes.data_as(DP) for x in arrs],mi.ctypes.data_as(ct.POINTER(ct.c_int)),ct.c_double(om),ct.c_double(s),ct.c_double(need),out.ctypes.data_as(DP))
    return nm,j,st,sp,bad+(q0<need),out[0],q0,int(out[1])+m,int(out[2]),int(out[3])+1,time.time()-t0
if __name__=='__main__':
    need=float(sys.argv[1]);scale=float(sys.argv[2]);jobs=[]
    for gi,g in enumerate(groups):
        B,cuts=g[2],g[6];ix=[int(np.argmin(abs(B-c_))) for c_ in cuts]
        for a,b,pi in zip(ix,ix[1:],g[7]):
            geometry(gi,pi)
            for j in g[8]:
                for st in range(a,b,6):jobs.append((gi,j,st,min(b,st+6),pi,need,scale))
    nR=[(g[0],len(g[3]),len(g[4]),len(g[5]),len(g[2])-1,list(g[8])) for g in groups];print(nR,'jobs',len(jobs),flush=True)
    sm=sum(width[j//2]/2*groups[0][8][max(i for i in groups[0][8] if i<=j)][1] for j in range(2*len(width)));print('mean shift on R',sm)
    tot=bad=0;low=9;res={}
    with Pool(4) as pool:
        for r in pool.imap_unordered(job,jobs):
            tot+=r[7];bad+=r[4];low=min(low,r[5],r[6]);x=res.setdefault(r[:2],[0,0,9,0]);x[0]+=r[7];x[1]+=r[4];x[2]=min(x[2],r[5],r[6]);x[3]+=r[8]
            if len(sys.argv)>3:print(r,flush=True)
    for k_ in sorted(res):print(k_,'cases %d bad %d min accepted slack %.3e plane tests %d'%tuple(res[k_]))
    print('TOTAL cases',tot,'bad',bad,'low',low)
