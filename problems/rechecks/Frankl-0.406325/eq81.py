# (8.1): sum_j h(d+t w_j) >= 3h(d)+(1-d)h(v)+.62 t H(w), t=(1-d)v ; random plus local search
import numpy as np
rng=np.random.default_rng(3)
def xl(x):x=np.asarray(x,float);return np.where(x>0,x*np.log(np.where(x>0,x,1)),0.)
h=lambda x:-xl(x)-xl(1-x)
def f(z):
    d,v=[1/(1+np.exp(-z[:,i])) for i in (0,1)];w=np.exp(z[:,2:]);w/=w.sum(1)[:,None];t=(1-d)*v
    return (h(d[:,None]+t[:,None]*w).sum(1)-3*h(d)-(1-d)*h(v)+.62*t*xl(w).sum(1))/t
z=rng.normal(size=(400000,6))*rng.choice([.3,1,4,8],size=(400000,1));z[::5,3:]=z[::5,3:4];z[1::5,2:]*=.01;z[:,:2]=np.clip(z[:,:2],-11,11);v=f(z);print('random min',v.min())
i=np.argsort(v)[:20000];z,v=z[i],v[i];sc=np.full(len(v),.5)
for _ in range(1500):
    y=z+rng.normal(size=z.shape)*sc[:,None];a=f(y);k=(a<v)&(y[:,:2].min(1)>-11)&(abs(y[:,:2]).max(1)<11);z[k],v[k]=y[k],a[k];sc=np.where(k,sc*1.1,np.maximum(sc*.98,1e-4))
print('search min (divided by t)',v.min(),z[v.argmin()].round(3))
