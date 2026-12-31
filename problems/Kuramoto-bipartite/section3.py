"""Section 3 of proof.md: for every t in {0, 0.001, ..., 0.26} and r in [rstar(t), 0.99], some kappa makes (kappa r - tau - r^2)/2 - t(1 - r) positive.
For fixed kappa this is concave in r, so both ends of each r-cell are enough.  tau is bounded from above: grid maximum + (step^2/8) * max second derivative."""
import numpy as np
from search import _RS
ph=np.linspace(0,np.pi/2,400001);s=np.sin(ph)**2;ks=np.linspace(.6,1.3,71)
tau=np.array([(np.sin(2*ph)*(k-.5+s)-s*(3-2*s)).max() for k in ks])+1e-8
bad=0
for t,rs in zip(np.linspace(0,.26,261),_RS):
    r=np.linspace(rs,.99,3000);F=(ks[:,None]*r-tau[:,None]-r*r)/2-t*(1-r)
    bad+=not(((F[:,1:]>1e-9)&(F[:,:-1]>1e-9)).any(0).all() and (.99-.25)/2>t)
print('values of t',len(_RS),'failed',bad,'rstar increasing',bool(np.all(np.diff(_RS)>=0)),'rstar(0.01), (0.035)',_RS[10],_RS[35])
