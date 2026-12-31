"""Checks for the 2-adic Newton polygon of P_n (BFKR mixed-logit conjecture).
Pure Python 3 (sympy only for checks 1 and 6)."""
from math import factorial, comb
import sympy as sp

NMAX = 400
def v2(a):
    a = abs(a); c = 0
    while a % 2 == 0: a //= 2; c += 1
    return c
s = lambda x: bin(x).count('1')

# Stirling numbers of the second kind, rows 0..NMAX+1
S = {1: [0, 1]}
for N in range(2, NMAX + 2):
    p = S[N - 1]
    S[N] = [0] + [(p[k] * k if k < len(p) else 0) + p[k - 1] for k in range(1, N + 1)]

# 1. P_n = sum_k (-1)^(k-1) (k-1)! S(n+1,k) x^k
x = sp.symbols('x'); P = x
for n in range(1, 16):
    P = sp.expand(x * (1 - x) * sp.diff(P, x))
    assert sp.expand(P - sum((-1)**(k-1) * factorial(k-1) * S[n+1][k] * x**k for k in range(1, n + 2))) == 0
print('1. coefficient formula: ok for n <= 15')

# 2. Adelberg's shifted almost-minimum-zero estimate, all 1 <= k <= N <= NMAX
for N in range(1, NMAX + 1):
    for k in range(1, N + 1):
        assert v2(S[N][k]) >= s(k-1) - s(N-1) + s((N-1) & (N-k))
print('2. shifted AMZ estimate: ok for N <=', NMAX)

def hull(pts):
    h = []
    for p in pts:
        while len(h) >= 2 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1]) - (h[-1][1]-h[-2][1])*(p[0]-h[-2][0]) <= 0:
            h.pop()
        h.append(p)
    return h

def predicted(n):
    r = n.bit_length() - 1
    V = [(0, 0), (1, 0)]
    for j in range(r):
        if n >> j & 1:
            m = n % 2**(j+1)
            V.append((1 + 2*m, 2*m - s(m)))
    if V[-1][0] != n: V.append((n, n - s(n)))
    return V

# 3. Newton polygon of P_n(x)/x equals the predicted one
for n in range(1, NMAX):
    pts = [(k, v2(factorial(k) * S[n+1][k+1])) for k in range(n + 1)]
    h = hull(pts)
    # drop collinear points from hull for comparison
    assert h == predicted(n), n
print('3. Newton polygon of P_n/x matches prediction: ok for n <', NMAX)

# 4. bit inequality F(k) >= L_e(k) used in the proof
for n in range(2, NMAX + 1):
    r = n.bit_length() - 1
    for k in range(0, n + 1):
        F = k - s(n) + s(n & (n - k))
        assert F >= k - s(n)
        for e in range(1, r + 1):
            q = 2**e; m = n % q
            assert F >= k - 1 - s(m) - (k - 1 - 2*m) // q
print('4. bit inequality: ok for n <=', NMAX)

# 5. parity formula S(n,k) = C(n - floor(k/2) - 1, ceil(k/2) - 1) mod 2
for N in range(1, NMAX + 1):
    for k in range(1, N + 1):
        assert S[N][k] % 2 == comb(N - k//2 - 1, (k+1)//2 - 1) % 2
print('5. parity formula: ok for N <=', NMAX)

# 6. W_{2^r+1} = -1/2[(1-3w)E_r + 2w(1-w)E_r'] with E_r = W_{2^r}, w = 1-4s
sv, w = sp.symbols('s w')
W = {1: sp.Integer(1)}
for n in range(1, 2**7 + 1):
    W[n+1] = sp.expand(sp.diff(sv*W[n], sv) if n % 2 else (1-6*sv)*W[n] + sv*(1-4*sv)*sp.diff(W[n], sv))
for r in range(2, 8):
    E = sp.expand(W[2**r].subs(sv, (1-w)/4)); G = sp.expand(W[2**r+1].subs(sv, (1-w)/4))
    assert sp.expand(G + sp.Rational(1, 2)*((1-3*w)*E + 2*w*(1-w)*sp.diff(E, w))) == 0
print('6. W_{2^r+1} identity: ok for r <= 7')

# 7. p-adic bound v_p(k! S(n+1,k+1)) >= (k - s_p(n))/(p-1), all k, n <= 200, p = 3,5,7,11
def vp(a, p):
    a = abs(a); c = 0
    while a % p == 0: a //= p; c += 1
    return c
def sp_(x, p):
    c = 0
    while x: c += x % p; x //= p
    return c
for p in (3, 5, 7, 11):
    for n in range(1, 201):
        for k in range(n + 1):
            assert (p - 1) * vp(factorial(k) * S[n+1][k+1], p) >= k - sp_(n, p)
print('7. p-adic lower bound: ok for n <= 200, p in 3,5,7,11')

# 8. if p >= 5 and (p-1) | (n-1): p divides k! S(n+1,k+1) for 2 <= k <= n
for p in (5, 7, 11, 13):
    for n in range(p, NMAX, p - 1):
        assert all(vp(factorial(k) * S[n+1][k+1], p) >= 1 for k in range(2, n + 1)), (p, n)
print('8. divisibility for (p-1) | (n-1): ok for n <', NMAX, ', p in 5,7,11,13')

# 9. e_0 = -2^{1-n} tau_{n+1}, e_1 = (4 e_0 - 2^{-n} tau_{n+3})/3 for E_r = W_{2^r}((1-w)/4), r <= 6
tt = sp.symbols('t')
th = sp.series(sp.tanh(tt), tt, 0, 72).removeO()
tau = lambda m: sp.factorial(m) * th.coeff(tt, m)
for r in range(2, 7):
    n = 2**r; E = sp.Poly(sp.expand(W[n].subs(sv, (1-w)/4)), w)
    e0, e1 = E.coeff_monomial(1), E.coeff_monomial(w)
    assert e0 == -sp.Integer(2)**(1-n) * tau(n+1) and e1 == (4*e0 - sp.Integer(2)**(-n) * tau(n+3)) / 3
    if r >= 3: assert v2(int(e1)) == 1
print('9. e_0, e_1 formulas and v(e_1) = 1: ok for r <= 6')

# 10. Newton polygon of 2 W_{2^r+2} in w has vertices (0,1), (L-1,0), (L+1,0), r = 3..6
for r in range(3, 7):
    L = 2**(r-1) - 1
    H = sp.Poly(sp.expand(2 * W[2**r + 2].subs(sv, (1-w)/4)), w)
    c = [int(H.coeff_monomial(w**k)) for k in range(L + 2)]
    assert v2(c[0]) == 1 and v2(c[L-1]) == 0 and v2(c[L+1]) == 0 and all(v2(c[k]) >= 1 for k in range(1, L-1))
print('10. W_{2^r+2} Newton polygon in w: ok for r <= 6')

# 11. even n with (p-1) | (n-2): coefficients k = 0,1,2 are p-units, p divides the rest
for p in (5, 7, 11, 13, 17):
    for n in range(p + 1, NMAX, p - 1):
        c = [factorial(k) * S[n+1][k+1] for k in range(n + 1)]
        assert all(vp(c[k], p) == 0 for k in range(3)) and all(vp(c[k], p) >= 1 for k in range(3, n + 1)), (p, n)
print('11. divisibility for (p-1) | (n-2): ok for n <', NMAX, ', p in 5,7,11,13,17')

# 12. Newton polygon of 4 W_{2^r+3} in w has vertices (0,1), (L-1,0), (L+2,0), r = 3..6
for r in range(3, 7):
    L = 2**(r-1) - 1
    K = sp.Poly(sp.expand(4 * W[2**r + 3].subs(sv, (1-w)/4)), w)
    c = [int(K.coeff_monomial(w**k)) for k in range(L + 3)]
    assert v2(c[0]) == 1 and v2(c[L-1]) == 0 and v2(c[L+2]) == 0 and all(v2(c[k]) >= 1 for k in range(1, L-1))
print('12. W_{2^r+3} Newton polygon in w: ok for r <= 6')
