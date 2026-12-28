# Independent check: enumerate all perfect powers m^e (e>=2, any m) up to B, find pairs differing by 2 whose bases are prime powers -> test with sympy
import sys
from sympy import perfect_power, isprime
from sympy import integer_nthroot
B=int(float(sys.argv[1]))
S=set()
e=2
while 2**e<=B+2:
    m=2
    while True:
        x=m**e
        if x>B+2: break
        S.add(x); m+=1
    e+=1
res=[]
for x in sorted(S):
    if x+2 in S:
        pp1=perfect_power(x); pp2=perfect_power(x+2)
        # check prime-power: base of perfect_power might be composite power itself; use factorint
        from sympy import factorint
        f1=factorint(x); f2=factorint(x+2)
        if len(f1)==1 and len(f2)==1: res.append((x,f1,x+2,f2))
        else: print("perfect powers but not prime powers:",x,f1,x+2,f2)
print("bound",B,"num perfect powers",len(S),"prime-power pairs:",res)
