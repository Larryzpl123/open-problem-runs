"""Exact symbolic checks for the n^(2/3) lower bound (see two_thirds_bound.md). Needs sympy. Integers and rationals only.

Shows, for every real B >= 50 and every 0 <= e <= E(B) = n(B+2) - n(B) - 1:
 (1) f(z) = -det[[z-R, 1],[s^T, 0]] has all its roots in Re z > 0 (Lienard-Chipart criterion for f(-z));
 (2) (R + (10/B^2) I) x = 1 has a solution with all entries positive.
Method: put B = 50 + y and e = E w/(1+w), clear denominators, and check that every coefficient in y, w is positive.
"""
import sympy as sp
B, z, e, w, y = sp.symbols('B z e w y')
K, c = 6, 4*(B-1)
# classes: v, b0, b1, b2, p, r
R = sp.Matrix([[8*B, c, c, c, B, 0],
               [2, 0, 0, 0, 2, 2],
               [2*B, 0, 0, 0, 0, 2],
               [2*B**2, 0, 0, 0, 0, 0],
               [0, B**3, 0, 0, 0, 0],
               [B**2, 0, 0, 2*B, B, 0]])
s = sp.Matrix([2*B**3, 4*B**3 + e, 4*B**2, 4*B, 2*B, 2])
nB = 6*B**3 + 4*B**2 + 6*B + 2
assert sp.expand(sum(s) - nB - e) == 0
E = sp.expand(nB.subs(B, B+2) - nB - 1)

def positive(q):
    P = sp.Poly(sp.expand(q), e); d = P.degree()
    ex = sum(cf*E**k*w**k*(1+w)**(d-k) for (k,), cf in P.terms())
    Q = sp.Poly(sp.expand(ex.subs(B, 50+y)), w, y)
    # the w^d coefficient is q at the endpoint e = E, so it must be present
    return Q.degree(w) == d and all(v > 0 for v in Q.coeffs())

M = (z*sp.eye(K)-R).row_join(sp.ones(K, 1)).col_join(s.T.row_join(sp.zeros(1, 1)))
p = sp.Poly(sp.expand(-M.det(method='berkowitz')), z).all_coeffs()
assert len(p) == 6
a = [sp.expand((-1)**i*q) for i, q in enumerate(p)]     # f(-z), up to sign
def hurwitz(k):
    return sp.Matrix(k, k, lambda i, j: a[2*(j+1)-(i+1)] if 0 <= 2*(j+1)-(i+1) <= 5 else 0).det(method='berkowitz')
print('coefficients of f(-z) positive:', [positive(q) for q in a])
print('Hurwitz determinants 2, 4 positive:', [positive(hurwitz(k)) for k in (2, 4)])

A = R + 10/B**2*sp.eye(K)
def clear(q): return sp.expand(sp.cancel(sp.together(q*B**12)))
det = clear(A.det(method='berkowitz')); sg = sp.sign(sp.LC(det, B))
num = [clear(A[:, :i].row_join(sp.ones(K, 1)).row_join(A[:, i+1:]).det(method='berkowitz')) for i in range(K)]
print('fixed point positive:', [positive(sg*q) for q in [det]+num])
