import numpy as np
exec(open('kern.py').read().split("if 'gram' in sys.argv:")[0])
L=rd('checks/struct-gram-lines.dat');i=0;ml=mh=9;gr=(5**.5-1)/2
def tern(f,lo,hi,it=90):
    for _ in range(it):
        a_=hi-gr*(hi-lo);b_=lo+gr*(hi-lo);c=f(a_)>=f(b_);hi=np.where(c,b_,hi);lo=np.where(c,lo,a_)
    return f((lo+hi)/2)
while i<len(L):
    w,k=L[i];P=np.array(L[i+1:i+1+k],float);i+=k+1;l=w/1e7;X=P[:,0]/1e12
    z=np.unique(np.concatenate([X]+[X[:-1]*(1-u)+X[1:]*u for u in np.arange(1,20)/20]+[np.geomspace(1e-9,3e-3,300)]));z=z[(z<1)&(z>0)];Y=np.interp(z,X,P[:,1]/1e15)
    v=(l*(W1*a+W2*b*z[:,None])-l*l-1.5*kl(z[:,None],r)).max(1)
    v=np.maximum(v,tern(lambda t:l*(W1*a[0]*t/r[0]+W2*b[0]*z)-l*l-1.5*kl(z,t),np.full(len(z),1e-13),np.full(len(z),r[0])))
    # high part: maximize over s0 in log(1-s0), several starts since min() is concave in s0
    v2=tern(lambda y:np.minimum(l*l,np.interp(1-np.exp(y),hs,hu))-1.5*kl(z,1-np.exp(y)),np.full(len(z),-34.),np.full(len(z),np.log(.1)))
    g=np.maximum(v,v2)-Y;lo=z<.5;ml=min(ml,g[lo].min());mh=min(mh,g[~lo].min())
print('Gram lines, continuous references: min gap z<.5: %.3e, z>=.5: %.3e'%(ml,mh))
