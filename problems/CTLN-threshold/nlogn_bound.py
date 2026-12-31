"""Exact symbolic checks for the n/log n lower bound (see nlogn_bound.md). Needs sympy. Integers and rationals only.

Shows, for all real k >= 12, M >= 4k^3, 17/4 (k-1) <= H <= 17/2 (k-1) and 0 <= e <= 5M:
 (1) f(z) = -det[[z-R', 1'],[s'^T, 0]] has all its roots in Re z > 0 (Hurwitz criterion for f(-z), degree 4);
 (2) (R' + b I) x = 1' with b = 64(k-1)/(3M) has a solution that gives positive activities.
Method: k = 12+K, M = 4k^3+m, H = (k-1)(17/4 + 17/2 Y)/(1+Y), e = 5M W/(1+W) with K, m, Y, W >= 0.
After clearing denominators every coefficient must be >= 0, and the parts that give strictness are checked too.
"""
import sympy as sp
M, k, H, e, z = sp.symbols('M k H e z')
K, m, Y, W = sp.symbols('K m Y W')
E = M/2                                        # 2^k
# coordinates: v, alpha, gamma (class b_i has value alpha + gamma 2^i), p, r
R = sp.Matrix([[H, 4*k, 4*(E-1), 2, 0],
               [0, 0, 0, 0, 8],
               [2, 0, 0, 0, 0],
               [0, M/4, M/4, 0, 0],
               [M, 2*k+M/4, 2*(E-1)+M/4, 0, 0]])
s = sp.Matrix([M, 4*M-8+e, 2*M*k+e, 16, 8])
one = sp.Matrix([1, 1, 0, 1, 1])

def positive(q):
    """q polynomial in M,k,H,e: strictly positive on the closed region?"""
    P = sp.Poly(sp.expand(q), H, e); dH, de = P.degree(H), P.degree(e); ex = 0
    for (i, j), c in P.terms():
        ex += c*((k-1)*(sp.Rational(17, 4)+sp.Rational(17, 2)*Y))**i*(1+Y)**(dH-i)*(5*M*W)**j*(1+W)**(de-j)
    ex = sp.expand(sp.expand(ex).subs(M, 4*k**3+m)); ex = sp.Poly(sp.expand(ex.subs(k, 12+K)), K, m, Y, W)
    if not all(c > 0 for c in ex.coeffs()): return False
    # strict on the closed region, including Y = infinity and W = infinity: the monomials 1, Y^dH, W^de, Y^dH W^de occur
    d = ex.as_dict()
    return all((0, 0, i, j) in d for i in {0, dH} for j in {0, de})

if __name__ == '__main__':
    A = (z*sp.eye(5)-R).row_join(one).col_join(s.T.row_join(sp.zeros(1, 1)))
    p = sp.Poly(sp.expand(-A.det(method='berkowitz')), z).all_coeffs()
    assert len(p) == 5
    a = [sp.expand((-1)**i*c) for i, c in enumerate(p)]
    print('coefficients of f(-z) positive:', [positive(c) for c in a])
    print('third Hurwitz determinant positive:', positive(a[1]*a[2]*a[3]-a[0]*a[3]**2-a[1]**2*a[4]))
    b = 64*(k-1)/(3*M); C = R + b*sp.eye(5)
    def clear(q): return sp.expand(sp.cancel(sp.together(q*M**5*3**5)))
    det = clear(C.det(method='berkowitz'))
    x = [clear(C[:, :i].row_join(one).row_join(C[:, i+1:]).det(method='berkowitz')) for i in range(5)]
    act = {'v': x[0], 'b_0': x[1]+x[2], 'b_(k-1)': 2*x[1]+E*x[2], 'p': x[3], 'r': x[4]}   # b_(k-1): alpha + gamma 2^(k-1), times 2
    sg = 1 if positive(det) else -1
    print('sign of det:', sg, positive(sg*det))
    for nm, q in act.items(): print('activity of', nm, 'positive:', positive(sg*q))
