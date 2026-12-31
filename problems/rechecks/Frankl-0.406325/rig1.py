# Rigorous recheck (Arb balls, 200 bits) of the tables of sections 8 and 10 whose margins are at rounding level.
# Entries with a double-precision slack above 1e-9 are accepted (rounding error of those formulas is below 1e-12);
# all others are recomputed with balls. The data are used as exact decimals.
import numpy as np,re,sys,json
import flint;from flint import arb,fmpq,ctx;ctx.prec=200
src=open('kern.py').read();exec(src.split("if 'gram' in sys.argv:")[0])
Q=lambda a,b=1:arb(fmpq(int(a),int(b)))
def pos(x):  # proven >= 0
    return bool(x>=0)
bad=0;E3=Q(3,2)
def P(x,e):return arb(0) if bool(x==0) else (x.log()*e).exp()
# 1. Gram AA
ra=np.array(sorted(rd('checks/gram.dat')+rd('checks/struct-gram-extra.dat')),dtype=object)
t=np.outer(r,r);g=np.exp(-np.outer(a,a)/2)-(1-t)**1.5-t**1.5*np.exp(np.outer(b,b)/2)
I=np.argwhere(g<1e-9);m=None
for i,j in I:
    ri,ai,bi=[Q(v,10**11) for v in ra[i]];rj,aj,bj=[Q(v,10**11) for v in ra[j]];T=ri*rj
    v=(-ai*aj/2).exp()-P(1-T,E3)-P(T,E3)*(bi*bj/2).exp();bad+=not pos(v);m=v if m is None or float(v.mid())<float(m.mid()) else m
print('Gram AA: near-tight entries',len(I),'not proven',bad,'min',m.str(5));tot=bad
# 2. marked tables
L=rd('next/transport/markdir-lines.dat');A_=rd('next/transport/markdir-anchors.dat');B=rd('next/transport/markdir-bonus.dat')
i=0;bp=bb=bs=0;n=0;mp=ms=1.;ne=0;e21=Q(31,21);S1=(arb(2).log()*Q(-1,5)).exp()
def plog(q,x):return arb(0) if bool(q==0) else q*(x/q).log()
for bo in B:
    k=L[i][1];q=L[i+1:i+1+k];X=A_[i+1:i+1+k];i+=k+1;n+=1
    zf=np.array([v[0] for v in q],float)
    for e in (0,1):
        for u in range(k):
            z,y=Q(q[u][0],10**12),Q(q[u][1],10**15);aa,bb_=[Q(X[u][4*e+c],10**18) for c in (0,1)]
            pr=(plog(1-z,aa)+plog(z,bb_))*Q(155,100);v=pr-y
            if not pos(v):bp+=1;mp=min(mp,float(v.mid()))
            if e:
                nz=q[u+1][0] if u+1<k else 2*10**12
                for th,tt in zip([0,900,970,990,997,999],bo[1:]):
                    if nz>th*10**9:
                        v=pr-y-Q(tt,10**15)*z
                        if not pos(v):bb+=1;mp=min(mp,float(v.mid()))
    Xf=np.array(X,float)/1e18;a0,b0,c0,d0=[np.concatenate([Xf[:,j],Xf[:,4+j]]) for j in range(4)];E=np.repeat([0,1],k);o=np.outer;S=2**-.2
    U=o(a0,a0+b0)+o(b0,a0)+o(c0,c0+d0)+o(d0,c0);V=(o(b0,b0)+o(d0,d0))*S**(E[:,None]+E);g=1-U**(31/21)-V**(31/21)
    g[k-1,k-1]=9;g[2*k-1,k-1]=g[k-1,2*k-1]=9
    get=lambda w:[Q(X[w%k][4*(w//k)+j],10**18) for j in range(4)]
    for u,w in np.argwhere(np.triu(g<1e-9)):
        a1,b1,c1,d1=get(u);a2,b2,c2,d2=get(w);U_=a1*(a2+b2)+b1*a2+c1*(c2+d2)+d1*c2;V_=b1*b2+d1*d2
        for _ in range(int(E[u]+E[w])):V_=V_*S1
        v=1-P(U_,e21)-P(V_,e21);ne+=1;ms=min(ms,float(v.mid()))
        if not pos(v):bs+=1
print('marked tables',n,'(8.3) near-tight',ne,'not proven',bs,'min',ms,'| prices not proven',bp,'bonus not proven',bb,'worst',mp)
# 3. signed tables
import io,contextlib
sg=src.split("if 'signed' in sys.argv:")[1];sg='\n'.join(l[4:] for l in sg.split('\n'))
exec(sg.split("p,rr,j1=[np.array")[0]);bp=0;mp=1.;eq=0
for fn in sorted(os.listdir(R+'next/tilt/nodes')):
    D=rd('next/tilt/nodes/'+fn)[1:]
    for s_,row in zip(S,D):
        pay=arb(0)
        for c in range(3):
            pf=s_[0][c]
            if pf>0:pq=Q(pf.numerator,pf.denominator);pay+=pq*(Q(row[1+3*c],10**18)/pq).log()
        v=pay*Q(155,100)-Q(row[0],10**15)
        if not pos(v):bp+=1;mp=min(mp,float(v.mid()));print(fn,s_[0],v.str(5))
print('signed prices not proven',bp,'worst',mp)
