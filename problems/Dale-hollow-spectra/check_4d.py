"""Checks for Theorem 4(d) (one excitatory neuron, three real roots with negative sum, q >= 2).
Builds the matrix of the proof, then splits neuron T. mpmath with 1500 digits, so not an exact check."""
from mpmath import mp, mpf, matrix, eye
mp.dps = 1500
F = mpf
P10 = lambda k: F(10)**k

def base(a, b, c, nb, s):
    """Matrix of size s+m+4 with zero diagonal except at the last neuron T."""
    D = c-a-b; m = 0 if b > 0 else nb-1; bm = max(-b, F(0)); eps = D/10; dim = 3+m
    assert D > 0 and a > 0 and m <= s
    t = P10(-8); d = t/(8*(bm+1)); u = [P10(-20)]; bb = [P10(80)]
    while len(u) < s: u.append(u[-1]*P10(-20)); bb.append(bb[-1]*P10(60))
    th = [P10(-60)/bb[l] for l in range(m)]; o = [th[l]*bb[l]*(1+d) for l in range(m)]
    N = P10(150)*max(bb) if m else F(0); R = P10(300)*max([N]+bb)
    xi = 1/(R*R*P10(60)); mu = xi**2; z = (1+xi/2)*mu + sum((1-x/2)*t for x in u)
    H0 = F(1) if a != 1 else F(2)
    rho = [-H0, (H0+eps)/R, F(-1)]; L = [F(0)]*3
    for _ in range(60):
        s1 = -(a+z) - (m*L[0]*H0/(a-b) if m else 0); s2 = (b-a-s1+eps)/R
        if m: L[0] = -N*(rho[1]-s2)/(s1+H0)
    if m: L[1] = (s1+H0)*L[0]/(rho[1]-s2); L[2] = rho[1]*L[1]-H0*L[0]
    sp = [s1, s2, F(-1)]; p = [F(1), R, eps]; K0 = matrix(dim, dim)
    for i in range(3):
        for j in range(3): K0[i, j] = (a if i == j else 0) + p[i]*sp[j] - (m/(a-b)*L[i]*rho[j] if m else 0)
        for l in range(m): K0[i, 3+l] = L[i]; K0[3+l, i] = rho[i]
    for l in range(m): K0[3+l, 3+l] = b
    k = [t/x for x in bb]; B = (K0[1, 1]+sum(x*(2*y+t)/2 for x, y in zip(u, bb)))/xi - mu/2
    eta = xi-(mu+c-sum(o))/B
    P = [[1+xi/2, -xi/2, eta]+[-o[l]/B for l in range(m)]]; h = [[mu, 2*B+mu, B]+[B]*m]
    for j in range(s):
        P.append([1-u[j]/2, u[j]/2, -(u[j]-k[j])]+[th[j] if l == j else F(0) for l in range(m)])
        cj = c+(bm+o[j] if j < m else 0)
        h.append([t, 2*bb[j]+t, (cj+bb[j]*u[j]+t)/(u[j]-k[j])]+[(bm+o[j])/th[j] if l == j else bb[j] for l in range(m)])
    top = [[(c if i == j else 0)+K0[i, j]+sum(P[r][i]*h[r][j] for r in range(s+1)) for j in range(dim)] for i in range(dim)]
    E = lambda i: [F(int(i == j)) for j in range(dim)]
    X = [E(0), E(1)]+P+[E(3+l) for l in range(m)]+[E(2)]
    Y = [top[0], top[1]]+[[-v for v in hh] for hh in h]+top[3:]+[top[2]]
    n = len(X)
    return matrix([[sum(x*y for x, y in zip(X[i], Y[j]))-(c if i == j else 0) for j in range(n)] for i in range(n)])

def split_last(H, a, w):
    """Replace the last neuron by len(w) copies: same row, column of H - aI times the weights w."""
    n = H.rows-1; N = n+len(w); G = matrix(N, N); w = [F(1)]*n+w
    for i in range(N):
        for j in range(N): G[i, j] = (H[min(i, n), min(j, n)]-(a if min(i, n) == min(j, n) else 0))*w[j]+(a if i == j else 0)
    return G

def case(a, b, na, nb, q):
    a, b = F(a), F(b); run(a, b, (na*a+nb*b)/q, na, nb, q)

def run(a, b, c, na, nb, q):
    H = base(a, b, c, nb, q-1); ra = na-2; rb = nb-1 if b > 0 else 0; d = ra*a+rb*b; n0 = H.rows
    tol = P10(-700); assert abs(H[n0-1, n0-1]+d) < tol
    if ra: H = split_last(H, a, [a/(a+d)]*ra+[1-ra*a/(a+d)])
    if rb: H = split_last(H, b, [F(1)/(rb+1)]*(rb+1))
    n = H.rows; assert n == na+nb+q
    I = eye(n); size = max(abs(v) for v in H)
    assert all((H[i, j] > 0) if j == 0 else (H[i, j] < 0) for i in range(n) for j in range(n) if i != j)
    assert max(abs(H[i, i]) for i in range(n)) < tol
    assert max(abs(v) for v in (H-a*I)*(H-b*I)*(H+c*I)) < tol*size**3
    tr2 = sum(H[i, j]*H[j, i] for i in range(n) for j in range(n)); assert abs(tr2-(na*a*a+nb*b*b+q*c*c)) < tol*size**2
    if a == b or b == -c: assert max(abs(v) for v in (H-a*I)*(H+c*I)) > 1
    print("1500 digits: eigenvalues", *[mp.nstr(v, 4) for v in (a, b, -c)], "multiplicities", (na, nb, q), "ok", flush=True)

for a in ((1, 2, 5, 3, 2), (1, 1, 3, 2, 2), (2, "0.5", 7, 2, 3), (3, -1, 5, 1, 2), (3, -1, 7, 3, 3), (1, -1, 9, 3, 4), (5, 0, 3, 2, 2), (1, "-0.3", 6, 2, 4)):
    case(*a)
for a, na, q in ((1, 5, 2), (2, 4, 3)):   # double root -c: one Jordan block, multiplicity q+1
    c = F(na*a)/(q+1); run(F(a), -c, c, na, 1, q)
