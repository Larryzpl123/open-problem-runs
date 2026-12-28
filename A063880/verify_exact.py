import sys
from fractions import Fraction as F
from sympy import isprime
bad=0
for line in sys.stdin:
    if not line.startswith('cand'): print(line.strip()); continue
    parts=line.split()[1:]; r=F(1); P=1
    for t in parts:
        p,e=map(int,t.split('^')); assert isprime(p); r*=F(sum(p**i for i in range(e+1)),p**e+1); P*=p**e
    if r==2: print("EXACT", ' '.join(parts), "P=",P, "P mod 216 =",P%216, "v2=",(P&-P).bit_length()-1)
