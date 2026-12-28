from sympy import cyclotomic_poly, isprime, n_order, factorint
from sympy.abc import x
bad=0;cnt=0
for n in range(3,301):
    v=abs(int(cyclotomic_poly(n,x).subs(x,n)))
    for k in range(1,60):
        p=k*n+1
        if not isprime(p): continue
        divides = v%p==0
        crit = (pow(n,n,p)==1 and n_order(n,p)==n)
        if divides!=crit: bad+=1
        if divides: cnt+=1
        if (v%(p*p)==0) != (crit and pow(n,n,p*p)==1): bad+=1
    # also: no prime factor p | n
    for q in factorint(n):
        if v%q==0: bad+=1
print("mismatches",bad,"divisor events",cnt)
