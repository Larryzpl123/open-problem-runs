"""Exact and numerical checks for proof.md. Needs numpy, scipy, sympy."""
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import least_squares

def is_strict(H, k):
    n = H.shape[0]
    return all(H[i, i] == 0 for i in range(n)) and all(
        (H[i, j] > 0) if j < k else (H[i, j] < 0)
        for i in range(n) for j in range(n) if i != j)

# 1. exact base cases, n = 4
R = sp.Rational
N41 = sp.Matrix([[0,-5,-1,-1],[5,0,-2,-2],[2,-2,0,-6],[1,-6,-2,0]])
N42 = sp.Matrix([[0,2,-2,-1],[4,0,-6,-5],[1,2,0,-4],[R(1,3),R(1,3),-2,0]])
for N, k in ((N41, 1), (N42, 2)):
    assert is_strict(N, k) and N**4 == sp.zeros(4) and N**3 != sp.zeros(4)
print("n=4 base cases: ok")

# 2. exact base case of type (3,2), n = 5, k = 2 (rank 3, N^2 != 0, N^3 = 0)
def base32():
    pts = [(3,4),(3,-3),(1,-3),(-1,1),(4,0)]; x, y = [-2,2,2], [2,1,1]
    s = [1,1,-1,-1,-1]; a = sp.symbols('a:10')
    U = sp.Matrix([[1,*p] for p in pts])
    W = sp.Matrix([[-p[0]*a[2*j]-p[1]*a[2*j+1], a[2*j], a[2*j+1]] for j, p in enumerate(pts)])
    E = U.T*sp.diag(*s)*W - sp.Matrix(x)*sp.Matrix([y])
    sol = sp.solve(list(E), a, dict=True)[0]
    free = [v for v in a if v not in sol]
    G = (U*W.T).subs(sol)
    ent = [G[i,j] for i in range(5) for j in range(5) if i != j]
    f = sp.lambdify(free, ent)
    for d in (1, 2, 3, 4, 6, 8, 12):
        for z in itertools.product(range(-4*d, 4*d+1), repeat=len(free)):
            if min(f(*[t/d for t in z])) > 1e-9:
                H = (G*sp.diag(*s)).subs(dict(zip(free, [R(t, d) for t in z])))
                return H
N52 = base32()
assert is_strict(N52, 2) and N52.rank() == 3 and N52**2 != sp.zeros(5) and N52**3 == sp.zeros(5)
print("n=5, k=2, type (3,2): ok", N52.tolist())

# 2b. exact base case of type (4,1), n = 5, k = 1
N51 = sp.Matrix([[0,R(-517,95),R(-731,76),R(-549,190),R(-161,20)],[R(7,6),0,R(-7,12),R(-10,3),R(-21,4)],
 [R(145,8),R(-523,20),0,R(-51,40),R(-7,10)],[R(103,10),R(-208,5),R(-689,20),0,R(-49,4)],
 [R(2933,120),R(-14739,380),R(-1927,570),R(-125,456),0]])
assert is_strict(N51, 1) and N51.rank() == 3 and N51**3 != sp.zeros(5) and N51**4 == sp.zeros(5)
print("n=5, k=1, type (4,1): ok")

# 2c. explicit families: k = 2 with two eigenvalues, k = 1 with an eigenvalue of multiplicity n-2
def signs_ok(H, k):
    n = len(H); s = np.r_[np.ones(k), -np.ones(n-k)]
    return abs(np.diag(H)).max() < 1e-9 and (H*s)[~np.eye(n, dtype=bool)].min() > 1e-9
def two_values(n, l):
    d = l/n; N = n-2; p = 1-d; q, r0 = divmod(N, l-1)
    if q*l <= n: return None
    sizes = [q+(i < r0) for i in range(l-1)]
    z = np.concatenate([np.full(t, np.sqrt((d-1/t)/(1-2*d))) for t in sizes])
    W = (1-2*d)*np.outer(z, z); i = 0
    for t in sizes: W[i:i+t, i:i+t] += 1/t; i += t
    y = np.sqrt(p*(1-2*d))*z
    return np.block([[np.array([[d,-p],[-p,d]]), np.vstack([y,y])], [-np.c_[y,y], W]])
cnt = 0
for n in range(7, 40):
    for l in range(3, (n-1)//2+1):
        Q = two_values(n, l)
        if Q is None: continue
        assert abs(Q@Q-Q).max() < 1e-10 and abs(np.trace(Q)-l) < 1e-9 and signs_ok(np.eye(n)-Q*n/l, 2); cnt += 1
print("k=2, two eigenvalues:", cnt, "explicit cases ok")
def one_exc(n, det):
    N = n-1; e = np.full(N, .05); x = np.ones(N); x[0] = 0; a = (e*x).sum(); w = det-(1+a)*(N-a)
    if w < 0: F = (1-(x*(1-e*x)).sum())/2; e[0] = w/F-e[1:].sum()
    else: F = w/e.sum()
    s = F+(x*(1-e*x)).sum()
    return np.eye(n) + np.vstack([[1,0], np.c_[x,np.ones(N)]])@np.vstack([[-1,s], -np.c_[e,1-e*x]]).T
for n in range(4, 12):
    for det in (-500,-50,-3,-.1,0,1,n*n/4,20,100,500):
        H = one_exc(n, det); t = np.trace(H@H)   # eigenvalues 1^(n-2), 1+x, 1+y with x+y=-n, xy=det
        assert signs_ok(H, 1) and np.linalg.matrix_rank(H-np.eye(n), 1e-8) == 2 and abs(t-(n-2+2-2*n+n*n-2*det)) < 1e-6*max(1,abs(det))
print("k=1, eigenvalue of multiplicity n-2: ok")

# 3. the ring matrices: square zero, rank 3, strict signs
def ring(k, m):
    th = np.r_[2*np.pi*np.arange(k)/k, np.pi/(k*m) + 2*np.pi*np.arange(m)/m]
    return (1-np.cos(th[:,None]-th[None,:]))*np.r_[np.ones(k)/k, -np.ones(m)/m]
for k in range(3, 13):
    for m in range(3, 13):
        H = ring(k, m); n = k+m; off = ~np.eye(n, dtype=bool)
        assert abs(H@H).max() < 1e-12 and np.linalg.matrix_rank(H, 1e-9) == 3
        assert (H*np.r_[np.ones(k), -np.ones(m)])[off].min() > 1e-6
print("ring matrices, 3 <= k, n-k <= 12: ok")

# 4. Theorem 2 on derogatory targets: Newton continuation from the ring matrix.
#    Solve f(H) = 0 for f the (cubic or quadratic) minimal polynomial, traces fixing multiplicities.
def realise(mult, k, eps):
    vals = np.array([v for v, m in mult for _ in range(m)], float); n = len(vals)
    vals = eps*vals; H0 = ring(k, n-k); off = ~np.eye(n, dtype=bool)
    roots = sorted({eps*v for v, _ in mult})
    def f(x):
        H = H0.copy(); H[off] = x; P = np.eye(n)
        for r in roots: P = P@(H-r*np.eye(n))
        t = [np.trace(np.linalg.matrix_power(H, j))-sum(vals**j) for j in range(1, len(roots)+1)]
        return np.r_[P.ravel(), t]
    r = least_squares(f, H0[off], xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=2000)
    H = H0.copy(); H[off] = r.x
    strict = ((H*np.r_[np.ones(k), -np.ones(n-k)])[off]).min()
    return r.cost, strict
tests = [([(1,3),(-1,3)],3), ([(3,4),(-4,3)],3), ([(3,4),(-4,3)],4), ([(3,5),(-5,3)],3),
         ([(3,5),(-5,3)],4), ([(3,5),(-5,3)],5), ([(1,4),(2,2),(-8,1)],4), ([(0,4),(1,2),(-2,1)],3)]
for mult, k in tests:
    best = min((realise(mult, k, e) + (e,) for e in (.02, .005, .001)), key=lambda t: (t[1] <= 0, t[0]))
    print("  eigenvalue^mult", mult, "k =", k, "residual %.1e  smallest |weight| %.2e  (scale %g)" % best)

# Theorem 3(d), sufficiency: exact checks for k = 2 and two eigenvalues
import json, os
from fractions import Fraction as Fr

def check_projection(Q, p, l):
    n = len(Q); cols = list(zip(*Q))
    assert all(Q[i][i] == p for i in range(n)) and n*p == l
    assert all((Q[i][j] < 0) if j < 2 else (Q[i][j] > 0) for i in range(n) for j in range(n) if i != j)
    assert all(sum(a*b for a, b in zip(Q[i], cols[j])) == Q[i][j] for i in range(n) for j in range(n))

cert = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates.json")))
for n in (7, 9):
    c = cert["%d,3" % n]; s = [1, 1] + c["groups"]; idx = [i for i, x in enumerate(s) for _ in range(x)]
    U = [[Fr(x) for x in row] for row in c["U"]]; V = [[Fr(x) for x in row] for row in c["V"]]
    check_projection([[sum(a*b for a, b in zip(U[i], V[j]))/s[j] for j in idx] for i in idx], Fr(3, n), 3)

def construct(m, l):
    """The projection of the proof for m > l >= 4, with explicit small parameters."""
    n = m+l; p = Fr(l, n); c = 1-p; r = n-l-2; t = (1-2*p)/(10*l); arms = []
    for size in ((l-1)//2, (l-2)//2):
        u = [t*(1-2*p)/(10*n)]; b = [100/(t*u[0])]
        while len(u) < size: u.append(u[-1]*t/10); b.append(100*b[-1]/t**2)
        arms.append((u, b))
    xi = t*min(arms[0][0] + arms[1][0])/(1000*n*max(arms[0][1] + arms[1][1])); mu = xi**2
    pts = []; h = []                                  # points (x, w); functionals (constant, x, w)
    for (u, b), other, sg in ((arms[0], arms[1][0], 1), (arms[1], arms[0][0], -1)):
        S = p + sum(x*(2*y+t)/2 for x, y in zip(u, b)) + sum((2-x)*t/2 for x in other) + (2+xi)*mu/2
        B = S/xi - mu/2
        pts.append((sg*(1+xi), xi-(mu+c)/B)); h.append((B+mu, -sg*B, B))
        for x, y in zip(u, b):
            k = t/y; pts.append((sg*(1-x), k-x)); h.append((y+t, -sg*y, (c+y*x+t)/(x-k)))
    X = [[Fr(1), Fr(1)] + [Fr(0)]*r, [Fr(1), Fr(-1)] + [Fr(0)]*r] + [[Fr(1), x] + [w]*r for x, w in pts] \
        + [[Fr(0)]*(2+k) + [Fr(1)] + [Fr(0)]*(r-1-k) for k in range(r)]
    H = [[a, b] + [g/r]*r for a, b, g in h]; N = len(pts)
    Y = []
    for sg in (1, -1):
        f = [(1+sg*x)/2 for x, w in pts]
        Y.append([(Fr(1, 2) if a == 0 else Fr(sg, 2) if a == 1 else 0) + sum(f[q]*H[q][a] for q in range(N)) for a in range(r+2)])
    Y += [[-x for x in row] for row in H]
    Y += [[(1 if a == 2+k else 0) + sum(pts[q][1]*H[q][a] for q in range(N)) for a in range(r+2)] for k in range(r)]
    return [[(i == j) - sum(a*b for a, b in zip(X[i], Y[j])) for j in range(n)] for i in range(n)], p

pairs = [(5, 4), (6, 4), (9, 4), (20, 4), (6, 5), (7, 6), (8, 7), (15, 7), (9, 8), (12, 9)]
for m, l in pairs: check_projection(*construct(m, l), l)
print("k=2, two eigenvalues: certificates for n = 7, 9 ok; construction exact for (m,l) in", pairs)
