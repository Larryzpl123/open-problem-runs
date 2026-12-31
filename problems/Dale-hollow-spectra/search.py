"""Numerical search: admissible H (zero diagonal, k excitatory columns, strict signs)
with prescribed real eigenvalues and semisimple structure.
Unknowns are the logarithms of the off-diagonal |H_ij|, so the signs hold automatically.
Solves prod(H - c_i) = 0 together with tr H^2, tr H^3 by damped least squares.
Run: python3 search.py [seconds per case]"""
import sys, time
import numpy as np

def search(spec, k, seconds, eps=1e-3):
    vals = np.array([c for c, m in spec], float); mult = np.array([m for c, m in spec])
    n = mult.sum(); I = np.eye(n)
    assert abs(vals @ mult) < 1e-12
    S = np.ones((n, n)); S[:, k:] = -1; off = ~np.eye(n, dtype=bool)
    idx = np.where(off.ravel())[0]; sg = S[off]; c0 = abs(vals).max() / n
    def build(x):
        H = np.zeros((n, n)); H[off] = sg * c0 * (eps + np.exp(x)); return H
    def res(H):
        R = I
        for c in vals: R = R @ (H - c * I)
        return np.concatenate([R.ravel(), [np.trace(H @ H) - mult @ vals**2, np.trace(H @ H @ H) - mult @ vals**3]])
    def jac(H):
        J = 0
        for a in range(len(vals)):
            L = I; R = I
            for c in vals[:a]: L = L @ (H - c * I)
            for c in vals[a + 1:]: R = R @ (H - c * I)
            J = J + np.kron(L, R.T)
        return np.vstack([J, 2 * H.T.ravel(), 3 * (H @ H).T.ravel()])[:, idx]
    t0 = time.time(); seed = 0; best = np.inf
    while time.time() - t0 < seconds:
        rng = np.random.default_rng(seed); seed += 1
        x = rng.normal(0, 1.2, len(idx)); mu = 0.1; H = build(x); r = res(H); f = r @ r
        for it in range(300):
            J = jac(H) * (sg * c0 * np.exp(x)); A = J @ J.T
            for _ in range(8):
                d = np.clip(-J.T @ np.linalg.solve(A + mu * np.eye(len(r)), r), -2, 2)
                H2 = build(x + d); r2 = res(H2); g = r2 @ r2
                if g < f: break
                mu *= 4
            else: break
            rel = (f - g) / f; x, H, r, f = x + d, H2, r2, g; mu = max(mu / 4, 1e-13)
            if f < 1e-22 or (it > 60 and rel < 1e-4): break
        best = min(best, f)
        if f < 1e-20 and (H[off] * sg > 0).all():
            return f"realized, seed {seed - 1}, residual {f:.1e}, smallest |weight| {abs(H[off]).min():.1e}"
    return f"not found in {seed} starts, best residual {best:.1e}"

def chain(top, extra, seconds):
    """k = 2, multiplicities (m, l) with m - l = extra, l = 3, ..., top.
    Works with the projection Q (rank l, constant diagonal l/n, off-diagonal signs
    opposite to H); then H is a positive multiple of (l/n) I - Q.
    Each case starts from the previous one plus two new inhibitory neurons."""
    B = None
    for l in range(3, top + 1):
        m = l + extra; n = m + l; I = np.eye(n); eps = 1e-3 / n
        S = np.ones((n, n)); S[:, :2] = -1; off = ~np.eye(n, dtype=bool)
        idx = np.where(off.ravel())[0]; sg = S[off]; t0 = time.time(); seed = 0; found = None
        def build(x):
            Q = I * l / n; Q[off] = sg * (eps + np.exp(x)); return Q
        while found is None and time.time() - t0 < seconds:
            rng = np.random.default_rng(seed); seed += 1
            X = np.log(0.1 if B is None else 0.05) + rng.normal(0, 1.5, (n, n))
            if B is not None:
                b = len(B); X[:b, :b] = np.log(np.abs(B) + 1e-3) + rng.normal(0, 0.3, (b, b))
                X[b, b + 1] = X[b + 1, b] = np.log(0.45)
            x = X[off]; Q = build(x); r = (Q @ Q - Q).ravel(); f = r @ r; mu = 0.03
            for it in range(400):
                J = (np.kron(I, Q.T) + np.kron(Q, I) - np.eye(n * n))[:, idx] * (sg * np.exp(x)); A = J @ J.T
                for _ in range(8):
                    d = np.clip(-J.T @ np.linalg.solve(A + mu * np.eye(n * n), r), -1.5, 1.5)
                    Q2 = build(x + d); r2 = (Q2 @ Q2 - Q2).ravel(); g = r2 @ r2
                    if g < f: break
                    mu *= 4
                else: break
                rel = (f - g) / f; x, Q, r, f = x + d, Q2, r2, g; mu = max(mu / 4, 1e-14)
                if f < 1e-22: found = Q; break
                if it > 40 and rel < 3e-3: break
        if found is None:
            print("  m, l =", (m, l), "not found in", seed, "starts"); return
        B = found
        print("  m, l =", (m, l), f"realized, seed {seed - 1}, residual {f:.1e}, smallest |entry| {abs(B[off]).min():.1e}", flush=True)

if __name__ == "__main__":
    T = float(sys.argv[1]) if len(sys.argv) > 1 else 10
    print("k = 1, n = 5, eigenvalues 1,1,a,a,-2-2a")
    for a in (-0.9, -0.75, -0.6, -0.5, -0.4, -0.3, -0.2, -0.1, 0.1, 0.25, 0.5, 0.75, 3):
        print("  a =", a, search([(1, 2), (a, 2), (-2 - 2 * a, 1)], 1, T), flush=True)
    print("k = 1, n = 5, eigenvalues -1,-1,a,a,2-2a (excluded by Theorem 4(b))")
    for a in (-0.9, -0.5, -0.2):
        print("  a =", a, search([(-1, 2), (a, 2), (2 - 2 * a, 1)], 1, min(T, 5)), flush=True)
    print("k = 2, eigenvalues l (m times) and -m (l times), up to scale")
    for extra, top in ((1, 9), (2, 8), (3, 8)):
        chain(top, extra, 3 * T)
