# end-to-end test of the leaves: random couplings obeying force balance (all harmonics up to 3), in the gauge of the search.
# Compares the true Phi with the number the leaf certificate gives at the actual (A,B,R); the difference must equal |Sigma-c|^2/2.
import numpy as np,glob,time,sys,search as bb
from scipy.optimize import linprog
Lf=np.concatenate([np.fromfile(f).reshape(-1,27) for f in glob.glob('boxes_*.bin')])
rg=np.random.default_rng(int(sys.argv[1]));N=24;g=2*np.pi*np.arange(N)/N;t0=time.time();n=0;wd=0;mn=9;mc=9;nol=0
while time.time()-t0<40:
    X,Y=[a.ravel() for a in np.meshgrid(g+rg.uniform(0,1),g+rg.uniform(0,1),indexing='ij')];M=len(X)
    A=np.exp(rg.uniform(np.log(float(sys.argv[2])),np.log(.2588)));B=A*rg.uniform(.1,1)*np.exp(1j*rg.uniform(.3,np.pi))
    c=np.cos(X-Y);s=np.sin(X-Y);e=np.exp(1j*X);f=np.exp(1j*Y);tx=4*(e*np.conj(B)).imag;ty=4*(A*np.conj(f)).imag;rows=[];b=[]
    def add(u,v,val):
        for z in((np.real(u),np.real(v),np.real(val)),(np.imag(u),np.imag(v),np.imag(val))):rows.append(np.r_[z[0],z[1]]);b.append(z[2])
    one=np.ones(M)+0j;add(one,one,1);add(e,e,A);add(f,f,B)
    for k in(0,1,2,3):add((s-tx)*e**k,-tx*e**k,0);add((s-ty)*f**k,-ty*f**k,0)
    K=.25*(1-c)*(2+c)
    o=linprog(np.r_[K,.5*np.ones(M)]*rg.choice([1,.3])+rg.normal(size=2*M)*rg.choice([.002,.02,.1]),A_eq=np.array(rows),b_eq=b,bounds=(0,None),method='highs')
    if o.status:continue
    w=o.x[:M];v=o.x[M:];S=(w+v)@(e*e);T=(w+v)@(f*f);R=(S-T)/2;Sg=(S+T)/2;Phi=.5*(S*T.conj()).real+(A*np.conj(B)).real+w@K+.5*v.sum()
    if abs(R)>=bb.rstar(A):mn=min(mn,Phi);continue
    p=np.array([A,B.real,B.imag,R.real,R.imag]);i=np.flatnonzero(((Lf[:,:5]<=p)&(p<=Lf[:,5:10])).all(1))
    if len(i)==0:nol+=1;continue
    m=Lf[i[0],10:];a0,a1=bb.values(m,bb.feats(X,Y),np.array([[A],[B.real],[B.imag]]))
    cert=w@a0[:,0]+v@a1[:,0]+m[0]*p[0]+m[2]*p[1]+m[3]*p[2]+m[4]*p[3]+m[5]*p[4]+A*B.real-abs(R)**2/2-(m[15]**2+m[16]**2)/2
    n+=1;wd=max(wd,abs(Phi-cert-abs(Sg-m[15]-1j*m[16])**2/2));mn=min(mn,Phi);mc=min(mc,cert)
print('tested',n,'no leaf',nol,'max identity error %.1e'%wd,'min Phi %.4f'%mn,'min certificate value %.2e'%mc)
