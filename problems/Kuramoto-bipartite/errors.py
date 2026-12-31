"""Error budget of proof.md, section 5e, on q-intervals.  usage: python errors.py qmax qmin ratio   (e.g. 0.018 0.001 1.05)
N = weighted mean of tau^2, v = mean of max(cos 3h,0)(1 - cos chi), mu = unpaired mass.  Every bound increases in all quantities, so on each cell
upper bounds are taken at the upper corner and the reserves at the lower corner.  Prints the worst value of (reserves - Err)/q^4; proof.md needs more than -3.5."""
import numpy as np, sys
e1,e2,E1B=.27,.8,.6;RHO=E1B/e1;T=.035
c=2/np.sqrt(3)*(1+1e-12)
E0=.001
for _ in range(400):E0=2*T**2+(2*T+c*E0)**2
E0*=1+1e-9
def B(q1,q2,N,v,mu,it=40):
    e=np.full(np.shape(N),E0);p=np.full(np.shape(N),T);S=np.full(np.shape(N),.16)
    cap=np.sqrt(max(0,T*T-q1*q1))
    for _ in range(it):
        s0=2*q2*q2*(1+np.minimum(1,S+2*e+mu))
        X=np.sqrt(s0*N/RHO)+5*q2*N
        Es=np.minimum(np.minimum(e,s0+2*X+N),(e/3+.83*N)/.93)
        M1=np.minimum(1,p+mu+Es)
        s3=np.minimum(Es,2*q2*s0+6*q2*X+6*q2*N+(1+2*q2)*N)
        s3r=2*q2*s0+6*q2*X+(6*q2+.5)*N;r=np.minimum(c*e,4*s3r+mu)
        V=np.minimum(3*np.sqrt(Es)+mu,12*q2*p+5.56*s3+3*np.sqrt(2.5*v*Es)+120*N+mu)
        W=np.minimum(q2+V*p,np.sqrt(q2*q2+p*p));R=2*W+r
        S=np.minimum(np.minimum(np.sqrt(2*q2*q2+R*R),(R*p+mu+s3)/q1),.16)
        G=q2*q2*(1+3*M1)+2*X+N+2*q2*s3
        z1=np.minimum(2,np.sqrt(2.5*v)+200*N)
        dl=np.minimum(1,mu+4.5*Es+v)
        p1=(R*q2+Es)/(1-S)
        p2=(q2*q2*(1+z1+mu+3*M1+2*dl)+2*(V*p+mu*q2)*q2+r*q2+2*X+N+2*q2*s3)/(1-S)
        p=np.minimum(np.minimum(p1,p2),max(cap,1e-300));e=np.minimum(e,2*q2*q2+R*R)
    return e,Es,s3,r,V,R,S,p,dl
def margin(q1,q2,n=60,nm=24):
    # largest possible values, from the bounds with N=v=mu maximal
    e=B(q1,q2,np.array(4.),np.array(2.),np.array(E0),400)[0]
    e=float(e);Nmax=2.23*(2*e+8*q2*q2);mumax=e
    N=np.r_[0,np.geomspace(1e-3*q1**4,Nmax,n)];v=np.r_[0,np.geomspace(1e-4*q1*q1,2,n)];mu=np.r_[0,np.geomspace(1e-3*q1**4,mumax,nm)]
    Lo=np.meshgrid(N[:-1],v[:-1],mu[:-1],indexing='ij');N,v,m=np.meshgrid(N[1:],v[1:],mu[1:],indexing='ij')
    e,Es,s3,r,V,R,S,p,dl=B(q1,q2,N,v,m);w=V*p;k=6;q=q2
    err=2*q*q*dl*dl+18*q**4*(p+2*m)+.5*r*r+k*q*q*(S*p+2*w*q+r*q)+8*q*w*p+4*q*r*p+4*q*w+2*w*w+2*w*r+m*(12*q**4+8*q*q*p+4*q*q+4*q*w+2*q*q+2*q*r)
    lhs=e1*Lo[0]+4*q1*q1*e2*Lo[1]+(.5-4*q2)*Lo[2]
    return ((lhs-err)/q1**4).min(),Nmax/q1**2
if __name__=="__main__":
    q=float(sys.argv[1]);qe=float(sys.argv[2]);rt=float(sys.argv[3]);w=9;n=0
    while q>qe:
        g,nm=margin(q/rt,q);n+=1
        if g<w:w=g;arg=(q/rt,q,nm)
        q/=rt
    print('q in [%g,%s] intervals %d worst reserves-Err over q^4 = %.3f at'%(q,sys.argv[1],n,w),arg)
