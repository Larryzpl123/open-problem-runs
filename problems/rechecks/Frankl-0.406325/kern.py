# Float recomputation of the section 8 tables (certificate files are read as numbers only)
import numpy as np,sys
R='cert/research/work/E1-open-exploration/'
def rd(f):return [list(map(int,l.split())) for l in open(R+f)]
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
def kl(x,r):
    with np.errstate(all='ignore'):
        return np.where(x>0,xl(x)-x*np.log(r),0)+np.where(x<1,xl(1-x)-(1-x)*np.log1p(-r),0)
W1,W2=.74267,.66964
A=np.array(sorted(rd('checks/gram.dat')+rd('checks/struct-gram-extra.dat')),float)/1e11;r,a,b=A.T
H=np.array(rd('checks/struct-gram-high.dat'),float);hs=H[:,0]/1e11;hu=H[:,1]/1e15
def Fp(t):return -2*np.log((1-t)**1.5+t**1.5)
if 'gram' in sys.argv:
    print('refs',len(r),r.min(),r.max(),'Omega',W1**2+W2**2,'max a/r',(a/r).max())
    t=np.outer(r,r);print('AA min slack',(np.exp(-np.outer(a,a)/2)-(1-t)**1.5-t**1.5*np.exp(np.outer(b,b)/2)).min())
    print('HH min slack',(Fp(hs**2)-4*hu).min(),'U nonincr',(np.diff(hu)<=0).all(),'concave',(np.diff(np.diff(hu)/np.diff(hs))<=1e-9).all())
    s0=np.linspace(.9,1,401);U=np.interp(s0,hs,hu);lo=r<=.5
    m1=9;d0=.8
    for x,y,z in zip(r[lo],a[lo],b[lo]):
        V=x*np.exp(d0*W2*z/3);m1=min(m1,(1-d0*W1*y/2-(1-x+V*(1-s0))**1.5-(V*s0)**1.5).min())
    mu=r**1.5/((1-r)**1.5+r**1.5);c0=W2*b;hi=~lo
    m2=(Fp(np.outer(r[hi],s0))-2*U-((W1*a+c0*mu)**2/(2-(1-mu)*c0**2))[hi][:,None]).min()
    print('mixed low',m1,'mixed high',m2,'den min',(2-(1-mu)*c0**2)[hi].min())
    L=rd('checks/struct-gram-lines.dat');i=0;m=9;n=0
    rr=np.concatenate([np.geomspace(1e-9,r[0],400)[:-1],r]);aa=np.concatenate([a[0]*rr[:399]/r[0],a]);bb=np.concatenate([np.full(399,b[0]),b])
    s0=np.concatenate([1-np.geomspace(1e-9,.1,3000),[1-1e-13]]);U=np.interp(s0,hs,hu);worst=None
    while i<len(L):
        w,k=L[i];P=np.array(L[i+1:i+1+k],float);i+=k+1;n+=1;l=w/1e7
        z=np.unique(np.concatenate([P[:,0]/1e12]+[(P[:-1,0]*(1-u)+P[1:,0]*u)/1e12 for u in (.25,.5,.75)]));z=z[z<1]
        Lz=np.interp(z,P[:,0]/1e12,P[:,1]/1e15)
        v=np.full(len(z),-l*l)
        v=np.maximum(v,(l*(W1*aa+W2*bb*z[:,None])-l*l-1.5*kl(z[:,None],rr)).max(1))
        v=np.maximum(v,(np.minimum(l*l,U)-1.5*kl(z[:,None],s0)).max(1))
        g=(v-Lz);j=g.argmin()
        if g[j]<m:m=g[j];worst=(w,z[j])
    print('lines',n,'min gap value-L',m,'at',worst)
if 'mark' in sys.argv:
    L=rd('next/transport/markdir-lines.dat');Q=rd('next/transport/markdir-anchors.dat');B=rd('next/transport/markdir-bonus.dat')
    i=0;ms=mp=mb=9;n=0;S=2**-.2
    for bo in B:
        w,k,g=L[i];q=np.array(L[i+1:i+1+k],float);X=np.array(Q[i+1:i+1+k],float)/1e18;i+=k+1;n+=1
        z=q[:,0]/1e12;y=q[:,1]/1e15;bonus=np.array(bo[1:])/1e15
        for e in (0,1):
            aa,bb,c,d=X[:,4*e:4*e+4].T
            pr=np.zeros(k);k1=z<1;k2=z>0
            pr[k1]+=(1-z[k1])*np.log(aa[k1]/(1-z[k1]));pr[k2]+=z[k2]*np.log(bb[k2]/z[k2]);pr*=1.55;mp=min(mp,(pr-y).min())
            if e:
                for th,t in zip([0,.9,.97,.99,.997,.999],bonus):
                    ok=np.append(z[1:],2)>th;mb=min(mb,(pr-y-t*z)[ok].min())
            assert (-.8*aa<=c+1e-15).all() and (c<=1.25*aa+1e-15).all() and (-.8*bb<=d+1e-15).all() and (d<=1.25*bb+1e-15).all()
        a_,b_,c_,d_=[np.concatenate([X[:,j],X[:,4+j]]) for j in range(4)];E=np.repeat([0,1],k)
        o=np.outer;Uu=o(a_,a_+b_)+o(b_,a_)+o(c_,c_+d_)+o(d_,c_);V=(o(b_,b_)+o(d_,d_))*S**(E[:,None]+E)
        g=1-Uu**(31/21)-V**(31/21);g[k-1,k-1]=9;g[2*k-1,k-1]=g[k-1,2*k-1]=min(9,1e9);ms=min(ms,g.min())
    print('marked tables',n,'price-L',mp,'bonus',mb,'(8.3) slack',ms)
if 'signed' in sys.argv:
    from fractions import Fraction as F
    import os
    BR=[F(x) for x in '0 .411 .435 .47 .485 .5 .515 .55 .6'.split()];SER=(0,1,2,3,3,4,4,5);DI=[0,150,250,300,375,625,700,850]
    TB={1:[(240,240)],2:[(240,240)]*2,3:[(270,240),(300,280),(350,350)],4:[(400,290),(405,310),(415,355),(410,410)],5:[(1000,0),(1000,0),(975,10),(730,270),(500,500)]}
    def Low(i,j,x,y):
        u,v=(0,0) if i==0 else (DI[i],0) if j==0 else TB[SER[i]][SER[j]-1]
        u,v=F(u,1000),F(v,1000);n=1-x*y;p=[(1-x)*(1-y)/n,x*(1-y)/n,(1-x)*y/n]
        if p[2]>p[1]:p=[p[0],p[2],p[1]]
        rr=[u+v,1-u,1-v]
        return tuple(p),tuple(t if q else F(0) for t,q in zip(rr,p)),(F(0),)*3
    def high(q):
        t=3*(1-q)/2;o=[]
        for c in sorted({F(0),min(q/2,q-t),min(t,q/2,q-t)}):
            bb=q-c;o.append(((1-q,bb,c),(F(int(q<1)),F(0),F(0)),(F(0),1-t/bb,1-t/c if c>t else F(0))))
        return o
    ME=[F(x) for x in '.60 .625 .65 .675 .70 .725 .75 .78 .81 .835 .86 .88 .90 .92 .94 .95 .96 .97 .98 .985 .99 .993 .996 .998 .999 .9995 .99975 .9999 .99995 .99998 .99999 .999995 .999998 .999999 .9999995 .9999998 .9999999 1'.split()]
    z,h=F(0),F(1,2)
    top=[Low(0,0,z,z),Low(4,0,h,z),Low(5,0,h,z),Low(4,4,h,h),Low(5,4,h,h),Low(5,5,h,h),high(F(1))[0]]
    cor=[((2*i+k,2*j+l),Low(i,j,BR[i+k],BR[j+l])) for i in range(8) for j in range(i+1) for k in (0,1) for l in (0,1)]
    hi=[(q,s) for q in ME for s in high(q)]
    S=list(dict.fromkeys(top+[s for _,s in cor]+[s for _,s in hi]));print('sites',len(S))
    p,rr,j1=[np.array([[float(t) for t in s[m]] for s in S]) for m in range(3)]
    mg=mpay=mbeta=mw=9;K=0
    for fn in sorted(os.listdir(R+'next/tilt/nodes')):
        D=rd('next/tilt/nodes/'+fn);be,lm,uu,sc=[t/1e10 for t in D[0][1:]];N=np.array(D[1:],float);assert N.shape==(len(S),10)
        fee=N[:,0]/1e15;Z=N[:,1::3]/1e18;w=N[:,2::3]/1e14;h=N[:,3::3]/1e14;act=p>0;K+=1
        assert (Z[act]>0).all() and (Z[~act]==0).all();mw=min(mw,(w[act]+.8).min(),(1.25-w[act]).min())
        mbeta=min(mbeta,.775*sc*sc/(1+sc*sc*uu*uu/.47)-be)
        with np.errstate(all='ignore'):pay=1.55*np.where(act,p*np.log(np.where(act,Z,1)/np.where(act,p,1)),0).sum(1)
        mpay=min(mpay,(pay-fee).min())
        P1=(16+20*w)/41;P0=1-P1;m=sc*(rr-lm*(1-j1)-uu*w);f1=m+h*(1-P1);f0=m-h*P1
        # row weights: outcome 1 has reference 16/41, outcome 0 has 25/41
        hh=np.zeros((len(S),3,len(S),3))
        for Pq,f,v in ((P1,f1,16/41),(P0,f0,25/41)):
            x=(Z*Pq).ravel();y=f.ravel();hh+=(np.outer(x,x)*np.exp(np.outer(y,y))/v).reshape(hh.shape)
        U=hh[:,0,:,:].sum(2)+hh[:,1:,:,0].sum(1);V=(hh[:,1:,:,1:]**1.25).sum((1,3))
        g=1-U**(31/21)-V**(124/105);g[6,6]=9;mg=min(mg,g.min())
    print('signed tables',K,'(8.3) slack',mg,'price-fee',mpay,'beta margin',mbeta,'w margin',mw,'pure node',N[6])
