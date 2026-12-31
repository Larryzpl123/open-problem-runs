"""Numerical check (60 digits) of the construction in proof.md.
For each allowed list: build A in S(C_n), check pattern, spectrum, and that the
SSP system {X symmetric, zero on the diagonal and on cycle edges, AX = XA} has only X = 0."""
from mpmath import mp, mpf, matrix, sqrt, eye, diag, norm, svd_r, nstr
import random, itertools
mp.dps = 60

def construct(lam, eps):
    """lam descending; eps = sign of B. Needs lam_i > lam_{i+1} for i odd (eps=1) / even (eps=-1)."""
    n = len(lam); lam = [mpf(x) for x in lam]
    P = lambda t: mp.fprod(t - x for x in lam)
    mu = [lam[i] if lam[i] == lam[i+1] else lam[i+1] + (lam[i]-lam[i+1])*mpf(random.randint(30, 70))/100 for i in range(n-1)]
    dQ = [mp.fprod(mu[i]-mu[j] for j in range(n-1) if j != i) for i in range(n-1)]
    B = eps*min(abs(P(m)) for i, m in enumerate(mu) if lam[i] != lam[i+1])/8
    f = []
    for i in range(n-1):
        h = sqrt(abs(P(mu[i])/dQ[i])); r = sqrt(h*h - 4*B/dQ[i])
        f.append((h + r)/2)
    b1 = sqrt(sum(x*x for x in f)); q = [x/b1 for x in f]; V = [q]; a = [sum(lam)-sum(mu)]; b = [b1]
    for k in range(n-1):                       # Lanczos with full reorthogonalization
        v = [m*x for m, x in zip(mu, V[-1])]; a.append(sum(x*y for x, y in zip(v, V[-1])))
        if k == n-2: break
        for _ in range(2):
            for u in V:
                c = sum(x*y for x, y in zip(u, v)); v = [x-c*y for x, y in zip(v, u)]
        t = sqrt(sum(x*x for x in v)); b.append(t); V.append([x/t for x in v])
    b.append(B/mp.fprod(b))
    A = matrix(n, n)
    for i in range(n):
        A[i, i] = a[i]; j = (i+1) % n; A[i, j] = A[j, i] = b[i]
    return A

def nullity(A):
    n = A.rows; pairs = [(i, j) for i in range(n) for j in range(i+2, n) if (i, j) != (0, n-1)]
    if not pairs: return 0, mpf(1)
    rows = [(i, j) for i in range(n) for j in range(i+1, n)]; M = matrix(len(rows), len(pairs))
    for c, (i, j) in enumerate(pairs):
        X = matrix(n, n); X[i, j] = X[j, i] = 1; C = A*X - X*A
        for r, (k, l) in enumerate(rows): M[r, c] = C[k, l]
    s = svd_r(M, compute_uv=False); s = [x for x in s]
    return sum(x < mpf(10)**-30*max(s) for x in s), min(s)/max(s)

def allowed(n, eps):
    free = [i for i in range(1, n) if (i % 2 == 0) == (eps == 1)]   # positions where equality is allowed
    for r in range(len(free)+1):
        for D in itertools.combinations(free, r): yield D

if __name__ == "__main__":
    random.seed(1)
    for n in range(3, 8):
        cnt = 0; worst = mpf(1); err = mpf(0)
        for eps in (1, -1):
            for D in allowed(n, eps):
                x = [mpf(random.randint(0, 50))/10]
                for i in range(1, n): x.append(x[-1] if i in D else x[-1] - mpf(random.randint(3, 20))/10)
                A = construct(x, eps)
                assert mp.sign(mp.fprod(A[i, (i+1) % n] for i in range(n))) == eps
                e = sorted(mp.eigsy(A, eigvals_only=True), reverse=True); err = max(err, max(abs(u-v) for u, v in zip(e, x)))
                k, s = nullity(A); assert k == 0, (n, eps, D); worst = min(worst, s); cnt += 1
        assert err < mpf(10)**-20
        print("n =", n, "lists tested:", cnt, "all SSP; smallest relative singular value", nstr(worst, 3), "; spectrum error", nstr(err, 2), flush=True)
