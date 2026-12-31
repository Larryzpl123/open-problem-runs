"""Numerical double check of the pointwise inequalities proved in proof.md, section 5e: smallest value of right side minus left side on a grid."""
import numpy as np
g=np.linspace(-1,1,4001);out={}
def rec(k,x):out[k]=min(out.get(k,9),float(x.min()))
for q in [1e-4,.001,.003,.007,.012,.02,.028,.035]:
    sgs=np.r_[g,np.linspace(-6*q,6*q,4001)]
    for a in np.linspace(-1,1,81):
        s0=2*q*a;t=sgs-s0;at=abs(t);w=np.where(at<=.4,.6/.27,1.);N=w*t*t;c=np.sqrt(1-sgs**2);S=sgs**2;m3=abs(sgs)**3
        rec('2s^2/3<=.07s+.83N',(.07*S+.83*N-2*S*S/3)[at>=0])
        rec('|sg|^3',(2*q*s0*s0+6*q*abs(s0*t)+6*q*t*t+(1+2*q)*t*t-m3))
        rec('|sg|^3 g',2*q*s0*s0+6*q*abs(s0*t)+(6*q+.5)*N-m3*c)
        rec('|s g-sg0^2|',2*abs(s0*t)+t*t+2*q*m3-abs(S*c-s0*s0))
        c3=np.cos(3*np.arcsin(sgs));bad=c3<.8
        rec('cos3h<.8 => 120N>=2',120*N[bad]-2);rec('1-cos3h<=4.5s',4.5*S-(1-c3))
        rec('|3sg(1-g)-4sg^3|<=2.5|sg|^3',2.5*m3-abs(3*sgs*(1-c)-4*S*sgs))
for k,v in out.items():print('%-32s %.3e'%(k,v))
