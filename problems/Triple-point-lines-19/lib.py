"""Exact arithmetic in Z[s,t] and in the plane."""
from flint import fmpz_mpoly_ctx, Ordering
C=fmpz_mpoly_ctx.get(('s','t'),Ordering.lex); s,t=C.gens(); ONE=C.constant(1); ZERO=C.constant(0)
def key(f): return tuple(f.terms())
def facs(d):
    o={}
    for f,e in d.factor()[1]:
        if f.leading_coefficient()<0: f=-f
        o[key(f)]=f
    return o
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def norm(v):
    g=ZERO
    for x in v: g=g.gcd(x)
    if g==0: return None
    return tuple(x//g for x in v) if g!=1 else tuple(v)
