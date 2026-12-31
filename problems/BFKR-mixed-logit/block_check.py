"""Theorem 20 and Corollary 21. (a) The number of roots of W_n with v(w) > 0 (from Corollary 19, and from the actual
w-polygon for n < 200) equals D(n) = 2^R - floor(n/2) - 1. (b) For m < 4100 not a power of 2, no n != m, m+1 passes the
2-adic necessary conditions for W_m | W_n (Theorem 16 digits, Proposition 13 for odd m, containment of the v(w) > 0 pattern).
Pure Python 3, a few seconds."""
import sys, os
sys.set_int_max_str_digits(0)
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
__file__ = os.path.join(here, 'w_polygon_check.py')
exec(open(__file__).read().split('bad_a')[0])
def D(n):
    M = n // 2 + 1; R = (M - 1).bit_length(); return 2**R - M
print('(a) count != D(n), 2 <= n < 5000:', [n for n in range(2, 5000) if sum(cor19(n).values()) != D(n)],
      '; actual, n < 200:', [n for n in range(2, 200) if sum(actual(n).values()) != D(n)])
v = lambda x: (x & -x).bit_length() - 1
f = lambda k: k + 1 - v(k + 1)
contained = lambda a, b: all(b.get(k, 0) >= c for k, c in a.items())
surv = []
for m in range(3, 4100):
    if m & (m - 1) == 0: continue
    r = m.bit_length() - 1; digs = [j for j in range(1, r) if m >> j & 1]; pm = cor19(m)
    for n in range(m + 2, 2 * m + 2):
        if m % 2 and (n % 2 == 0 or f(n) != f(m)): continue
        if any(n >> j != m >> j for j in digs): continue
        if contained(pm, cor19(n)): surv.append((m, n))
print('(b) surviving pairs (m, n), m < 4100, m+2 <= n <= 2m+1:', surv)
