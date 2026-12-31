"""Conjecture C: 2-adic Newton polygon of the gamma-polynomial Gamma_n(t) of the Eulerian polynomial,
A_n(u) = sum_j gamma_{n,j} u^j (1+u)^(n-1-2j), for odd n. Pure Python."""
from fractions import Fraction as F
from collections import Counter
NMAX = 401
def v2(a):
    a = abs(a); c = 0
    while a % 2 == 0: a //= 2; c += 1
    return c
s = lambda x: bin(x).count('1')
# gamma recursion: gamma_{n+1,j} = (j+1) gamma_{n,j} + 2(n+1-2j) gamma_{n,j-1}   (checked against the definition for n < 40)
G = {1: [1]}
for n in range(1, NMAX):
    g = G[n]; L = n // 2 + 1
    G[n+1] = [(j+1)*(g[j] if j < len(g) else 0) + (2*(n+1-2*j)*g[j-1] if 1 <= j <= len(g) else 0) for j in range(L)]
    while G[n+1] and G[n+1][-1] == 0: G[n+1].pop()
def hull(pts):
    h = []
    for p in pts:
        while len(h) >= 2 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1]) - (h[-1][1]-h[-2][1])*(p[0]-h[-2][0]) <= 0: h.pop()
        h.append(p)
    return h
def slopes(h):
    c = Counter()
    for a, b in zip(h, h[1:]): c[F(b[1]-a[1], b[0]-a[0])] += b[0]-a[0]
    return c
def predicted(n):
    r = n.bit_length() - 1; nn = n - 2**r
    pts = [(0, 0)]
    for j in range(r):                       # low part (proved, = Theorem 1)
        if nn >> j & 1:
            m = nn % 2**(j+1); pts.append((m, 2*m - s(m)))
    D = (2**r - 1 - nn) // 2                 # bulk: runs of 1s of D, top run first, slope 2 + gap/R
    runs = []; j = 0
    while j < r:
        if D >> j & 1:
            a = j
            while j < r and D >> j & 1: j += 1
            R = sum(1 << i for i in range(a, j)); gap = 0
            while j < r and not D >> j & 1: gap += 1; j += 1
            runs.append((R, gap))
        else: j += 1
    for R, gap in reversed(runs):
        pts.append((pts[-1][0] + R, pts[-1][1] + 2*R + gap))
    return slopes(hull(pts))
bad = [n for n in range(3, NMAX, 2) if slopes(hull([(j, v2(x)) for j, x in enumerate(G[n])])) != predicted(n)]
print('odd n <', NMAX, 'mismatches:', bad)
