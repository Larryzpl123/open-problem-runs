import math,random,mpmath as m
m.mp.prec=200;w=0
for _ in range(200000):
    x=random.choice([random.uniform(1e-9,2),1+random.uniform(-1e-6,1e-6),10**random.uniform(-15,1)]);y=random.uniform(-60,5)*random.random()
    a=m.log(x);b=m.exp(y)
    if a: w=max(w,abs((math.log(x)-a)/a))
    w=max(w,abs((math.exp(y)-b)/b))
print("worst relative error of libm exp/log",float(w))
