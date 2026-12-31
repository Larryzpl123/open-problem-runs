"""Checks certificates.txt with integers only:  python3 verify.py

A line "n J R ; steps ; i s l sg ; z" stands for a perfect vector u (integers divided by D = 2^J, obtained
from (1) by the refinements of Lemma 1 in proof.md) and an integer vector w with |w|^2 = n and w.u = R/D."""
import sys
from math import gcd,isqrt
from collections import Counter
def le_sq(p,q,n):  # p + q*sqrt(n) >= 0 ?
    if p>=0 and q>=0: return True
    if p<0 and q<0: return False
    return p*p>=q*q*n if p>=0 else q*q*n>=p*p
def ok(n,D,R):
    # n - sqrt(n) R/D <= 2 - sqrt2, i.e. (n-2)D + D sqrt2 <= R sqrt n ; square twice
    if n<2: return True
    a=(n-2)*D; # (a + D sqrt2)^2 = a^2+2D^2 + 2aD sqrt2 <= R^2 n
    x=R*R*n-a*a-2*D*D
    return R>0 and x>=0 and x*x>=8*a*a*D*D
def run(line):
    A,B,C_,E=[t.split() for t in line.split(';')]
    n,J,R=map(int,A); D=1<<J; m=Counter({D:1})
    for t in B:
        a_,b_,sg,j_=map(int,t.split(','))
        v=sorted(m,reverse=True); k=len(v); a=v[a_%k]; q=b_%(k+1); b=0 if q==k else v[q]
        if a==b and m[a]<2: b=0
        if sg: b=-b
        d=a-b; assert d!=0
        tz=(d&-d).bit_length()-1; assert tz>0
        j=1+(j_-1)%tz; c=d>>j; cnt=(2<<j)-2
        s0=sum(x*x*y for x,y in m.items())
        m[a]-=1
        if b: m[abs(b)]-=1
        for x in (a-c,b+c):
            if x: m[abs(x)]+=1
        m[abs(c)]+=cnt
        m=+m
        assert sum(x*x*y for x,y in m.items())==s0==D*D
    v=sorted(m,reverse=True); i,s,l,sg=map(int,C_); z=list(map(int,E)); assert len(z)==len(v)
    w=[] # (weight, value, mult)
    for q,x in enumerate(v):
        if q==i:
            w.append((z[q]+1,x,s)); w.append((z[q],x,m[x]-s))
        elif q==l:
            w.append((z[q]+sg,x,1)); w.append((z[q],x,m[x]-1))
        else: w.append((z[q],x,m[x]))
    w=[t for t in w if t[2]>0]
    assert all(t[2]>0 for t in w) and sum(a*a*c for a,_,c in w)==n
    assert sum(a*b*c for a,b,c in w)==R
    g=0
    for a,_,_ in w: g=gcd(g,abs(a))
    assert g&(g-1)==0 and g
    return n,D,R
seen=set()
for line in open('certificates.txt'):
    n,D,R=run(line)
    assert ok(n,D,R),n
    seen.add(n)
missing=[n for n in range(2,2001) if n not in seen]
print("valid certificates:",len(seen),"  missing n in 2..2000:",missing)
