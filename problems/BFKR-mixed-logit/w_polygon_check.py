"""Theorem 18 and Corollary 19: the 2-adic Newton polygon of W_n in w = (1 - 2x)^2 = 1 - 4s, on v(w) > 0.
(a) Theorem 18's hull formula against Corollary 19's digit formula, all 2 <= n < 8000.
(b) Both against the actual w-polygon of W_n, 2 <= n < 200.
Pure Python 3, about 1 min."""
import sys, os
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _W import W
from fractions import Fraction as Fr
from collections import Counter
from math import comb
s = lambda k: bin(k).count('1')
def v2(a):
    c = 0
    while a % 2 == 0: a //= 2; c += 1
    return c
def hull(pts):
    h = []
    for q in pts:
        while len(h) >= 2 and (h[-1][1]-h[-2][1])*(q[0]-h[-2][0]) >= (q[1]-h[-2][1])*(h[-1][0]-h[-2][0]): h.pop()
        h.append(q)
    return h
def decreasing_part(h):
    c = Counter()
    for a, b in zip(h, h[1:]):
        if b[1] < a[1]: c[Fr(a[1]-b[1], b[0]-a[0])] += b[0]-a[0]
    return c
def thm18(n):
    """#roots w with v(w) = 2(lam - 1) = half the length of the slope -lam segment, lam > 1."""
    pts = [(k, -k + s(k) - v2(n+k+1)) for k in range(4*n + 64) if (n + k) % 2 == 1]
    c = Counter()
    for a, b in zip(hull(pts), hull(pts)[1:]):
        lam = Fr(a[1]-b[1], b[0]-a[0])
        if lam > 1: c[2*(lam-1)] += (b[0]-a[0]) // 2
    return c
def cor19(n):
    """M = ceil((n+1)/2) rounded to the pair (n odd: (n+1)/2, n even: (n+2)/2); D = 2^r - M with 2^(r-1) < M <= 2^r.
    Lower hull of the staircase: start (0, -#trailing 0s of D), then per run of 1s of D (low to high): right by its value, down by the 0s above it."""
    M = (n + 1) // 2 if n % 2 else (n + 2) // 2
    r = (M - 1).bit_length(); D = 2**r - M
    pts = []; x = 0; y = 0; e = 0
    while e < r:
        if D >> e & 1:
            pts.append((x, y)); x += 1 << e
        else:
            y -= 1
        e += 1
    pts.append((x, y))
    # keep the lowest point at each abscissa
    low = {}
    for p in pts: low[p[0]] = min(low.get(p[0], 0), p[1])
    return decreasing_part(hull(sorted(low.items())))
def actual(n):
    c = W(n); d = len(c) - 1; co = [0]*(d+1)
    for j, a in enumerate(c):               # s = (1 - w)/4
        f = a * 4**(d-j)
        for i in range(j+1): co[i] += f * comb(j, i) * (-1)**i
    return decreasing_part(hull([(i, v2(x)) for i, x in enumerate(co) if x]))
bad_a = [n for n in range(2, 8000) if thm18(n) != cor19(n)]
print('(a) Theorem 18 vs Corollary 19, 2 <= n < 8000, mismatches:', bad_a)
bad_b = [n for n in range(2, 200) if not (actual(n) == thm18(n) == cor19(n))]
print('(b) actual w-polygon vs both, 2 <= n < 200, mismatches:', bad_b)
