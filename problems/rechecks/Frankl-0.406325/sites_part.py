from fractions import Fraction as F
_BR=[F(x) for x in '0 .411 .435 .47 .485 .5 .515 .55 .6'.split()]
_ns={'F':F}
exec(open('kern.py').read().split("if 'signed' in sys.argv:\n    from fractions import Fraction as F\n    import os\n")[1].split("    p,rr,j1=")[0].replace('\n    ','\n').lstrip().replace("print('sites',len(S))",""),_ns)
S,cor,high=_ns['S'],_ns['cor'],_ns['high']
_S={s_:i for i,s_ in enumerate(S)};_c={}
def table(k):
    if k not in _c:
        D=rd(f'next/tilt/nodes/{k}.dat');pr=np.array([d[0] for d in D[1:]])/1e15
        L=np.zeros((16,16))
        for (i,j),s_ in cor:
            x=float(_BR[i//2+i%2]);y=float(_BR[j//2+j%2]);L[i,j]=L[j,i]=pr[_S[s_]]*(1-x*y)
        HV=[]
        for q in map(F,'.60 .625 .65 .675 .70 .725 .75 .78 .81 .835 .86 .88 .90 .92 .94 .95 .96 .97 .98 .985 .99 .993 .996 .998 .999 .9995 .99975 .9999 .99995 .99998 .99999 .999995 .999998 .999999 .9999995 .9999998 .9999999 1'.split()):
            t=3*(1-q)/2;cm=min(q/2,q-t);dd={s_[0][2]:pr[_S[s_]] for s_ in high(q)};HV.append([dd[F(0)],dd[min(cm,t)],dd[cm]])
        _c[k]=([t/1e10 for t in D[0][1:]],L,np.array(HV))
    return _c[k]
def TB_param(k):return table(k)[0]
def signed_values(k,g):
    _,L,HV=table(k);x,y=g.x[g.i],g.x[g.j];M=g.M;q=np.clip(g.rho,.6,1);qs=np.array(ME)
    cc=np.where(M>0,(np.minimum(x,y)-x*y)/np.where(M>0,M,1),0);t=1.5*(1-q);m=np.minimum(q/2,q-t);a=np.minimum(m,t)
    z0,z1,z2=[np.interp(q,qs,HV[:,e]) for e in range(3)]
    with np.errstate(all='ignore'):v=np.where(cc<=a,np.where(a>0,z0+(z1-z0)*cc/np.where(a>0,a,1),z0),z1+(z2-z1)*(cc-t)/np.where(m>t,m-t,1))
    v=M*v;hi=g.H[g.i]|g.H[g.j]
    n=g.n;W=np.zeros((2,n,16))
    for i,x_ in enumerate(g.x):
        if g.H[i]:continue
        cells=(4,5) if x_==.5 else (max([c for c in range(8) if g.rt(BRK[c])[i] or c==0]),)*2
        for e,c in enumerate(cells):
            f=(x_-BRK[c])/(BRK[c+1]-BRK[c]);W[e,i,2*c]=1-f;W[e,i,2*c+1]=f
    low=np.min([W[e]@L@W[f].T for e in (0,1) for f in (0,1)],0)[g.i,g.j]
    return np.where(hi,v,low)
