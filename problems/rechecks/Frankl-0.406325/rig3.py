# Gram tables of section 8, for all z and all high references (concavity reductions of the note; near-tight values with Arb balls)
import numpy as np,flint
from flint import arb,fmpq,ctx;ctx.prec=160
exec(open('kern.py').read().split("if 'gram' in sys.argv:")[0])
q=lambda a,b=1:arb(fmpq(int(a),int(b)));E3=q(3,2)
P32=lambda x:arb(0) if bool(x==0) else (x.log()*E3).exp()
FF=lambda t:-2*(P32(1-t)+P32(t)).log()
raw=sorted(rd('checks/gram.dat')+rd('checks/struct-gram-extra.dat'));RA=[[q(v,10**11) for v in x] for x in raw];Hi=rd('checks/struct-gram-high.dat')
HS=[q(x[0],10**11) for x in Hi];HU=[q(x[1],10**15) for x in Hi];w1,w2=q(74267,10**5),q(66964,10**5);bad=0
print('Omega norm<=1',bool(w1*w1+w2*w2<=1),'high grid',Hi[0][0],Hi[-1],'max a<=1.8r',all(bool(x[1]<=q(9,5)*x[0]) for x in RA),'min second derivative term: first row',raw[0])
for i in range(1,len(Hi)):assert Hi[i][1]<=Hi[i-1][1] and Hi[i][0]>Hi[i-1][0]
for i in range(2,len(Hi)):assert (Hi[i][1]-Hi[i-1][1])*(Hi[i-1][0]-Hi[i-2][0])<=(Hi[i-1][1]-Hi[i-2][1])*(Hi[i][0]-Hi[i-1][0])
z=[FF(s*s)-4*u for s,u in zip(HS,HU)];bad+=sum(not bool(v>=0) for v in z);print('HH nodes',len(z),'not proven',bad,[v.str(3) for v in z[-2:]])
lo=99;n=0;b1=0;d0=q(4,5)
for x,a_,b_ in RA:
    if bool(x<=q(1,2)):
        V=x*(d0*w2*b_/3).exp()
        for s0 in (q(9,10),q(1)):
            v=1-d0*w1*a_/2-P32(1-x+V*(1-s0))-P32(V*s0);n+=1;b1+=not bool(v>=0);lo=min(lo,float(v.mid()))
print('mixed low',n,'not proven',b1,'min',lo)
lo=99;n=0;b2=0
for x,a_,b_ in RA:
    if not bool(x<=q(1,2)):
        mu=P32(x)/(P32(1-x)+P32(x));c0=w2*b_;den=2-(1-mu)*c0*c0;assert bool(den>0);rhs=(w1*a_+c0*mu)**2/den
        for s0,u in zip(HS,HU):
            v=FF(x*s0)-2*u-rhs;n+=1;b2+=not bool(v>=0);lo=min(lo,float(v.mid()))
print('mixed high (all nodes)',n,'not proven',b2,'min',lo)
# lines
def KL(z,r):
    o=arb(0)
    if not bool(z==0):o+=z*(z/r).log() if bool(r>0) else arb('+inf')
    if not bool(z==1):o+=(1-z)*((1-z)/(1-r)).log() if bool(r<1) else arb('+inf')
    return o
L=rd('checks/struct-gram-lines.dat');i=0;n=0;b3=0;cells=0;fam={'zero':0,'low':0,'ref':0,'high':0};g0=99
def Uhi(s):
    k=min(max(np.searchsorted(hs,float(s.mid()))-1,0),len(hs)-2);
    return HU[k]+(HU[k+1]-HU[k])*(s-HS[k])/(HS[k+1]-HS[k])
import sys
while i<len(L) and n<int((sys.argv+['999'])[1]):
    w,k=L[i];P=L[i+1:i+1+k];i+=k+1;n+=1;l=q(w,10**7);lf=w/1e7;l2=l*l
    if n==1:print('first line nodes',P[0],P[-1])
    assert P[0][0]==0 and P[-1][0]==10**12
    def best_ref(z1,z2,y1,y2):
        f=lambda z:lf*(W1*a+W2*b*z)-lf*lf-1.5*kl(z,r)
        m=np.minimum(f(z1)-y1,f(z2)-y2);j=int(m.argmax());return j
    def lowval(z,zf):   # best r in (0,r0]
        if zf==0:return -l2
        c=lf*W1*a[0]/r[0];x=np.geomspace(min(zf,r[0])*.2,r[0],3000);v=c*x-1.5*kl(zf,x);t=x[v.argmax()]
        for _ in range(2):
            x=np.linspace(t*.98,min(t*1.02,r[0]),1500);v=c*x-1.5*kl(zf,x);t=x[v.argmax()]
        t=arb(float(t)) if t<r[0] else RA[0][0]
        return l*(w1*RA[0][1]*t/RA[0][0]+w2*RA[0][2]*z)-l2-q(3,2)*KL(z,t)
    def highval(z,zf):
        if zf==1:return arb(0) if Hi[-1][0]==10**11 and Hi[-1][1]==0 else None
        o=np.concatenate([np.geomspace(1e-14,.1,3000)]);f=lambda o:np.minimum(lf*lf,np.interp(1-o,hs,hu))-1.5*(xl(zf)+xl(1-zf)-zf*np.log1p(-o)-(1-zf)*np.log(o))
        t=o[f(o).argmax()]
        for _ in range(2):
            o=np.linspace(t*.98,min(.1,t*1.02),1500);t=o[f(o).argmax()]
        cand=[1-arb(float(t))];j=min(np.searchsorted(hs,1-t),len(hs)-1);cand+=[HS[j],HS[max(j-1,0)]];best=None
        for s in cand:
            if bool(s>=1) :continue
            u=Uhi(s) if not any(s is x for x in HS) else HU[HS.index(s)] if False else Uhi(s)
            m_=u if bool(u<=l2) else (l2 if bool(l2<=u) else None)
            if m_ is None:continue
            v=m_-q(3,2)*KL(z,s)
            if best is None or float(v.mid())>float(best.mid()):best=v
        return best
    for (x1,y1),(x2,y2) in zip(P[:-1],P[1:]):
        X1,X2,Y1,Y2=q(x1,10**12),q(x2,10**12),q(y1,10**15),q(y2,10**15);st=[(fmpq(0),fmpq(1),0)]
        while st:
            A,B,dep=st.pop();cells+=1;za,zb=[X2 if t==1 else X1+(X2-X1)*arb(t) for t in (A,B)];ya,yb=[Y2 if t==1 else Y1+(Y2-Y1)*arb(t) for t in (A,B)]
            fa,fb=[(x1+(x2-x1)*float(int(t.p)/int(t.q)))/1e12 for t in (A,B)]
            if bool(-l2>=ya) and bool(-l2>=yb):fam['zero']+=1;continue
            j=best_ref(np.float64(fa),np.float64(fb),float(ya.mid()),float(yb.mid()));R_=RA[j]
            v=[l*(w1*R_[1]+w2*R_[2]*zz)-l2-q(3,2)*KL(zz,R_[0])-yy for zz,yy in ((za,ya),(zb,yb))]
            if all(bool(t>=0) for t in v):fam['ref']+=1;g0=min(g0,*[float(t.mid()) for t in v]);continue
            ok=False;vr=v
            for nm,f in (('low',lowval),('high',highval)):
                if nm=='low' and fb>.05 or nm=='high' and fa<.5:continue
                v=[f(za,fa),f(zb,fb)]
                if None in v:continue
                e0=fa==0 and nm=='low' and fmpq(-w*w,10**14)>=fmpq(y1,10**15)   # exact at z=0
                if (e0 or bool(v[0]>=ya)) and bool(v[1]>=yb):fam[nm]+=1;ok=True;break
            if ok:continue
            if dep>45:
                b3+=1
                if b3<8:print('line',w,'not proven at z in',fa,fb,'best table ref',float(R_[0].mid()),[t.str(4) for t in vr],(v[0]-ya).str(4),(v[1]-yb).str(4))
                break
            M=(A+B)/2;st+=[(A,M,dep+1),(M,B,dep+1)]
print('lines',n,'cells',cells,'not proven',b3,fam,'min gap at discrete ref ends',g0)
