import numpy as np
rng=np.random.default_rng(1);s=.593675;p=1-s
ed=[0,.411,.435,.47,.485,.5,.515,.55,.6];idx=[0,1,2,3,3,4,4,5,-1];d=[0,.15,.25,.30,.375,.375,.30,.15,0]
tab={1:[(240,240)],2:[(240,240),(240,240)],3:[(270,240),(300,280),(350,350)],4:[(400,290),(405,310),(415,355),(410,410)],5:[(1000,0),(1000,0),(975,10),(730,270),(500,500)]}
cl=lambda x:np.searchsorted(ed,x,'right')-1
def rep(x,y):
    a,b=cl(x),cl(y);sw=b>a
    if sw:a,b=b,a
    if a==8:R=(1,0,0)
    else:
        i,j=idx[a],idx[b]
        if i==0:uu,v=0,0
        elif j==0:uu,v=(d[a] if a<=4 else 1-d[a]),0
        else:uu,v=[t/1000 for t in tab[i][j-1]]
        R=(uu+v,1-uu,1-v)
    return (R[0],R[2],R[1]) if sw else R
J1=lambda x:max(x-.6,0)/(.4*x) if x>0 else 0
w1=w2=w3=w4=9
for it in range(60000):
    n=rng.integers(2,6);tiny=rng.random()<.4
    q=np.where(rng.random(n)<.5,10**rng.uniform(-4,-1,n),1-10**rng.uniform(-4,-1,n));q[0]=10**rng.uniform(-5,-1.3);q[1]=1-10**rng.uniform(-5,-1.3)
    for k in range(2,n):
        if rng.random()<.7:q[k]=rng.uniform(.38,.65)
    w=np.zeros(n);w[2:]=rng.dirichlet(np.ones(n-2))*10**rng.uniform(-4,-1) if n>2 else 0
    rem=1-w.sum();a=(s-w@q-rem*q[0])/(q[1]-q[0]);w[1]=a;w[0]=rem-a
    if (w<0).any():continue
    uu=np.minimum(q,1-q);b=w@uu
    if b>.087:continue
    E=Ej=0
    for i in range(n):
        for j in range(n):
            x,y=q[i],q[j];R=rep(x,y);W=w[i]*w[j]
            assert 0<=min(R) and max(R)<=1+1e-12 and R[1]<=1-J1(x)+1e-12 and R[2]<=1-J1(y)+1e-12,(x,y,R)
            E+=W*((1-x)*(1-y)*R[0]+x*(1-y)*R[1]+(1-x)*y*R[2]);Ej+=W*(x*(1-y)*J1(x)+(1-x)*y*J1(y))
    cs=np.array([cl(x) for x in q]);bH=w[cs==8]@uu[cs==8];de=[w[cs==k]@np.abs(2*q[cs==k]-1) for k in range(9)]
    z0=1.435;Ds=[0]+[d[k]*p+z0*max(.355-d[k],0)*b for k in range(1,5)]+[.375*p+.355*b,.30*p+.431*b,.15*p+.35*b,0]
    up=2*p*b-2*b*bH+bH**2+2*sum(Ds[k]*de[k] for k in range(1,8));w1=min(w1,(up-E)/b)
    w2=min(w2,1-abs(Ej-2*p*(s-b-de[5]-de[6]-de[7]-bH/2)) )
    w4=min(w4,z0*b-sum(w[(cs>=1)&(cs<=6)]*(1-q[(cs>=1)&(cs<=6)])))
    if b<=.0005:w3=min(w3,(E-2*(p-b)*b)/b,(p*(p+3*b)-(1-s*s-Ej)*1)/1)
print('ER upper slack/b',w1,'EJ1 equality ok',w2,'tiny bounds',w3,'class pairing',w4)
