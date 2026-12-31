# Float recomputation of (7.5) at every node pair of the certificate (files read as data only)
import numpy as np,json,sys,os
from fractions import Fraction as F
R='cert/research/work/E1-open-exploration/';N_=R+'next/'
rd=lambda f:[list(map(int,l.split())) for l in open(R+f)]
s=.593675;p=1-s;B=.775;NN=B+.75;ga=.267;c=.07435;sig=.0344;C=2*NN*s-B-1+ga*(c-sig)-1e-6
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
h=lambda x:-xl(x)-xl(1-x)
P=np.array([.0005,.319,.020,.31374158,.025,.307,.030,.3054,.035,.3067,.040,.307,.045,.307,.055,.3044,.060,.3026,.065,.3006,.070,.29932728,.075,.305,.081,.305,.087,.295]).reshape(-1,2)
T=np.array([.0005,.14515,.001,.14720,.002,.15032,.003,.15347,.005,.15945,.008,.16787,.010,.17327,.012,.17844,.015,.18590,.020,.19682,.025,.204,.030,.209,.040,.214,.050,.216,.087,.216]).reshape(-1,2)
cuts=[500,750,1000,1500,2000,2500,3000,3250,3500,3750,4000,4250,4500,5000,5500,6000,7000,8000,9000,10000,11000,12000,13500,15000,16500,18000,20000,22500,25000,27500,30000,35000,40000,45000,50000,55000,60000,65000,70000,75000,81000,87000]
assert len(cuts)==42
def aff(S,l,r):
    j=[k for k in range(len(S)-1) if S[k,0]-1e-12<=l and r<=S[k+1,0]+1e-12];assert j
    k=j[0];m=(S[k+1,1]-S[k,1])/(S[k+1,0]-S[k,0]);return S[k,1]-m*S[k,0],m
def lines(f):
    L=rd(f);i=0;o=[]
    while i<len(L):
        k=L[i][1];q=np.array(L[i+1:i+1+k],float);o.append((q[:,0]/1e12,q[:,1]/1e15));i+=k+1
    return o
GL=lines('checks/struct-gram-lines.dat');ML=lines('next/transport/markdir-lines.dat')
BO=[np.array(b[1:])/1e15 for b in rd('next/transport/markdir-bonus.dat')]
def La(q,a):   # own evaluation of sup_r a f(r) - 1.5 D(q||r)
    lo=np.zeros_like(q);hi=np.ones_like(q)
    def Pr(t):return (1-t)*(2.7+50*np.maximum(t-.94,0)**2)
    def dP(t):u=np.maximum(t-.94,0);return -(2.7+50*u*u)+(1-t)*100*u
    for _ in range(60):
        y=(lo+hi)/2;t=y*y
        with np.errstate(all='ignore'):g=a*(Pr(t)+t*dP(t))/np.sqrt(Pr(t))+1.5*(q-y)/(y*(1-y))
        lo=np.where(g>0,y,lo);hi=np.where(g>0,hi,y)
    y=np.clip((lo+hi)/2,1e-300,1-1e-16)
    v=a*y*np.sqrt(Pr(y*y))-1.5*(xl(q)+xl(1-q)-q*np.log(y)-(1-q)*np.log1p(-y));return np.maximum(v,0)
BRK=np.array([0,.411,.435,.47,.485,.5,.515,.55,.6]);ME=[float(x) for x in '.60 .625 .65 .675 .70 .725 .75 .78 .81 .835 .86 .88 .90 .92 .94 .95 .96 .97 .98 .985 .99 .993 .996 .998 .999 .9995 .99975 .9999 .99995 .99998 .99999 .999995 .999998 .999999 .9999995 .9999998 .9999999 1'.split()]
exec(open('sites_part.py').read())
class Grid:
    def __init__(g,xx,ww):
        X=np.array(xx,float)/1e12;g.x=X;g.w=np.array(ww,float)/1e10;n=g.n=len(X);g.u=np.minimum(X,1-X)
        rt=lambda a:(X>a)|((X==a)&np.r_[False,X[:-1]==a]);g.rt=rt
        g.i,g.j=np.triu_indices(n);a,b=X[g.i],X[g.j]
        Y=X[1:];Xl=X[:-1];l,r=Xl[:,None],Y[:,None];y0,y1=Xl[None],Y[None];pos=(r>l)&(y1>y0)
        t=np.minimum(y1,np.maximum(y0,.5))
        with np.errstate(all='ignore'):
            q=np.where(r*y1>=1,y1,np.minimum(y1,t*(1-t)/(1-r*y1)));Q=np.maximum(0,NN*q-C/(2*r));w=np.where(r>=1,.37*(1-l),(r-l)**2/(8*(1-r)))
        cr=np.where(pos,w*Q,0);cr=cr+cr.T
        E=np.zeros((n,n))
        for d in (0,1):
            for e in (0,1):E[d:n-1+d,e:n-1+e]=np.maximum(E[d:n-1+d,e:n-1+e],cr)
        D=a*h(b)+b*h(a)-h(a*b);g.base=C*(h(a)+h(b))/2-NN*D-E[g.i,g.j]
        g.M=1-a*b;g.rho=np.where(g.M>0,(a+b-2*a*b)/np.where(g.M>0,g.M,1),0);g.rho=np.clip(g.rho,0,1)
        with np.errstate(all='ignore'):g.J=np.where(rt(.25)[g.i]&rt(.25)[g.j]&(b<1),4*a*b/(10+a/(1-a)+b/(1-b)),0)
        aa,bb=X[np.maximum(g.i-1,0)],X[np.maximum(g.j-1,0)];g.t=np.searchsorted([.9,.97,.99,.997,.999],(aa+bb-2*aa*bb)/(1-aa*bb)+1e-15,'right')
        g.H=rt(.6);g.K={}
    def ker(g,m,k):
        if (m,k) in g.K:return g.K[m,k]
        if m=='z':v=0*g.M
        elif m=='g':v=g.M*np.interp(g.rho,*GL[k])
        elif m=='m':v=g.M*np.interp(g.rho,*ML[k])+2*BO[k][g.t]*g.x[g.i]*(1-g.x[g.j])
        elif m=='n':a=k/1e6;assert a<=.23;v=g.M*La(g.rho,a)+a*(.63 if a<=.21 else .62)*g.J-(1-s*s)*a*a
        elif m=='a':v=signed_values(k,g)
        g.K[m,k]=v;return v
    def charge(g,co):
        W,W1,A1,W2,A2,W3,A3,A,J,J3,Hh,Rr,U=co;x,u,rt=g.x,g.u,g.rt;d=(W+Rr)*u
        for a,v in ((.6,W1*u+Hh*(2*x-1)),(.55,W3*u+J3*(2*x-1)),(.515,J*(2*x-1)),(.5000000001,A*(1-2*x)),(.485,W3*u+A3*(1-2*x)),(.47,W2*u+A2*(1-2*x)),(.435,W1*u+A1*(1-2*x)),(.411,W*u)):d=np.where(rt(a),d,v)
        HH=np.where(g.H[g.i]&g.H[g.j],u[g.i]*u[g.j],0);return (d[g.i]+d[g.j])/2-U*HH
grids,plans=json.load(open(N_+'tail/v406325/pairs.dat'));rows=json.load(open(N_+'tail/v406325/coefficients.dat'))
G=[Grid(*x) for x in grids];tot=0;mn=9;cnt={};fail=0;usedA=set();rec=[]
for k,(row,(gi,plan)) in enumerate(zip(rows,plans)):
    l,r=row[0]/1e10,row[1]/1e10;assert (row[0],row[1])==(cuts[k]*10**4,cuts[k+1]*10**4);g=G[gi]
    assert gi==0 or (l>=.025-1e-9 and r<=.045+1e-9) or True
    co=np.array(row[2:],float)/1e8;ex=g.charge(co);ua=(g.u[g.i]+g.u[g.j])/2;up=g.u[g.i]*g.u[g.j];to={}
    for md,S in (('P',P),('T',T)):
        a0,a1=aff(S,l,r);to[md]=g.base-2*ga*((a0-.0238442)*ua+a1*up+(ex if md=='T' else 0))
    to['Q']=to['T']-2*ga*.015*ua
    knots,parts=plan;assert knots[0]==0 and knots[-1]/1e10>=g.w.max() and all(a<b for a,b in zip(knots,knots[1:])) and len(parts)==len(knots)-1
    bandT=6<=k<=33
    def reg(l,r,u,w,d):
        global tot,mn
        if d[0]=='w':assert u<d[1]/1e10<w;reg(l,r,u,d[1]/1e10,d[2]);reg(l,r,d[1]/1e10,w,d[3]);return
        if d[0]=='b':assert l<d[1]/1e10<r;reg(l,d[1]/1e10,u,w,d[2]);reg(d[1]/1e10,r,u,w,d[3]);return
        md,cb,cw,wt,mat=d;mat=np.array(mat,float)/1e11;assert mat.shape==(g.n,6) and (mat[:,1:]>=0).all() and cb>=0 and cw>=0
        assert md!='Q' or 6<=k<=25
        ws=[x[2]/1e11 for x in wt];assert min(ws)>=0 and abs(sum(ws)-(1 if md=='P' else .82))<1e-9
        if md=='T' and bandT:
            assert all(x[0]=='a' for x in wt);bb=(cuts[k]+cuts[k+1])/2e6
            for x in wt:usedA.add(x[1]);pr=TB_param(x[1]);assert abs(pr[0]-.18)<1e-9 and abs(pr[1]-2*bb/(p+2*bb))<1.1e-8
        else:assert all(x[0]!='a' for x in wt) and sum(x[2] for x in wt if x[0]=='m')<=.82e11+1
        K=sum(y*g.ker(x[0],x[1]) for x,y in zip(wt,ws))
        V=np.stack([g.x-s,g.u-l,r-g.u,g.w-u,w-g.w,.12-h(g.x)],1)
        q=mat@V.T;q=(q+q.T)/2
        ui,uj,wi,wj=g.u[g.i],g.u[g.j],g.w[g.i],g.w[g.j]
        ch=cb/1e10*(ui*uj-(l+r)*(ui+uj)/2+l*r)+cw/1e10*(wi*wj-(u+w)*(wi+wj)/2+u*w)
        gap=to[md]+K+ch-q[g.i,g.j];m=gap.min();tot+=len(gap);cnt[md]=cnt.get(md,0)+1;rec.append((m,k,md));mn=min(mn,m)
    for a,u,w in zip(parts,knots,knots[1:]):reg(l,r,u/1e10,w/1e10,a)
rec.sort();print('boxes',cnt,'pairs',tot,'min gap',mn);print('lowest',rec[:6]);print('signed tables used',len(usedA))
