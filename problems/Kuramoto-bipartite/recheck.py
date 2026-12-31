"""Second check of boxes_*.bin, written separately from check.cpp.   usage: python recheck.py t0 t1 [part parts]
1. The boxes, together with boxes outside the region, tile the slab (the bisection tree is replayed).
2. At each of the 8 vertices both trigonometric polynomials are positive.  Their Fourier coefficients are computed by FFT from the formulas of
   proof.md 4b; positivity uses value - h(|p_X|+|p_Y|) - (h^2/2) sum |c_jk| (|j|+|k|)^2 on square cells of half-width h, refined where needed."""
import numpy as np,sys,time
import search as S
t0,t1=float(sys.argv[1]),float(sys.argv[2]);part,parts=(int(sys.argv[3]),int(sys.argv[4])) if len(sys.argv)>4 else (0,1)
B=np.fromfile(f'boxes_{t0}_{t1}.bin').reshape(-1,27);keys={(tuple(b[:5]),tuple(b[5:10])) for b in B};assert len(keys)==len(B)
if part==0:
    st=[(lo,hi) for _,lo,hi in S.blocks(t0,t1)];used=0
    while st:
        lo,hi=st.pop()
        if (tuple(lo),tuple(hi)) in keys:used+=1;continue
        if S.cut(lo,hi):continue
        assert (hi-lo).max()>1e-9,'hole';st+=S.halves(lo,hi)
    assert used==len(B);print('tiling ok',len(B))
M=16;g=2*np.pi*np.arange(M)/M;X,Y=np.meshgrid(g,g,indexing='ij');J=np.fft.fftfreq(M,1/M)[:,None]*np.ones(M);KK=J.T
use=(abs(J)<=4)&(abs(KK)<=4);jj=J[use];kk=KK[use];wt=(abs(jj)+abs(kk))**2
c=np.cos(X-Y);d=np.sin(X-Y);h1=[np.ones_like(X),np.cos(X),np.sin(X),np.cos(2*X),np.sin(2*X)];h2=[np.cos(Y),np.sin(Y),np.cos(2*Y),np.sin(2*Y)]
u=[np.cos(X),np.sin(X),np.cos(Y),np.sin(Y),(np.cos(2*X)-np.cos(2*Y))/2,(np.sin(2*X)-np.sin(2*Y))/2];sg=[(np.cos(2*X)+np.cos(2*Y))/2,(np.sin(2*X)+np.sin(2*Y))/2]
def positive(P):
    C=np.fft.fft2(P)/M**2;assert abs(C[~use]).max()<1e-9;C=C[use];q=(abs(C)*wt).sum()/2;n=48;h=np.pi/n;a=(2*np.arange(n)+1)*h;x,y=[z.ravel() for z in np.meshgrid(a,a)]
    for _ in range(14):
        e=np.empty(len(x));
        for i in range(0,len(x),20000):
            E=np.exp(1j*(np.outer(x[i:i+20000],jj)+np.outer(y[i:i+20000],kk)))*C;v=E.sum(1).real
            e[i:i+20000]=v-h*(abs((E@(1j*jj)).real)+abs((E@(1j*kk)).real))-q*h*h
            if v.min()<=1e-10:return False
        k=e<=1e-10
        if not k.any():return True
        x,y=x[k],y[k];h/=2;x=np.concatenate([x+s*h for s in(-1,1) for r in(-1,1)]);y=np.concatenate([y+r*h for s in(-1,1) for r in(-1,1)])
    return False
t=time.time();bad=0;n=0
for b in B[part::parts]:
    lo,hi,v=b[:5],b[5:10],b[10:];n+=1
    F=sum(v[6+i]*h1[i] for i in range(5));G=sum(v[11+i]*h2[i] for i in range(4));lin=sum(v[i]*u[i] for i in range(6))-v[15]*sg[0]-v[16]*sg[1]
    Rm=sum(min(v[4+i]*x-x*x/2 for x in(lo[3+i],hi[3+i])) for i in(0,1))-(v[15]**2+v[16]**2)/2
    ok=True
    for A in(lo[0],hi[0]):
        for b1 in(lo[1],hi[1]):
            for b2 in(lo[2],hi[2]):
                tx=4*(np.sin(X)*b1-np.cos(X)*b2);ty=-4*A*np.sin(Y);con=v[0]*A+v[2]*b1+v[3]*b2+A*b1+Rm;com=tx*F+ty*G-lin+con
                ok=ok and positive((1-c)*(2+c)/4-d*(F+G)+com) and positive(.5+com)
    bad+=not ok
print(t0,t1,'part',part,'checked',n,'failed',bad,'seconds',round(time.time()-t))
