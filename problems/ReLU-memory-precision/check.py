"""Checks for README.md. Exact rationals, except the eigenvalues (mpmath, 600 digits). Needs mpmath.

1. Theorem 1: counts the stable states of the folding network for small n.
2. Theorem 2: builds the ring of blocks, counts its stable states, and repeats with random 2 % errors.
3. Theorem 4: spectral radius for layers of width w.
4. Theorem 3: the constant, and the winner-take-all example.
5. Theorem 5: the count for 320 excitatory and 80 inhibitory neurons.
"""
import random
from fractions import Fraction as Fr
from math import comb, log2
import mpmath as mp
mp.mp.dps = 600


def solve(A, y):
    n = len(A); M = [list(r) + [v] for r, v in zip(A, y)]
    for i in range(n):
        p = next((k for k in range(i, n) if M[k][i] != 0), None)
        if p is None: return None
        M[i], M[p] = M[p], M[i]
        M[i] = [v / M[i][i] for v in M[i]]
        for k in range(n):
            if k != i and M[k][i] != 0:
                f = M[k][i]; M[k] = [a - f * b for a, b in zip(M[k], M[i])]
    return [r[-1] for r in M]


def stable_states(W, b):
    """All supports of linearly stable fixed points of x' = -x + [Wx+b]_+."""
    n = len(b); out = []
    for s in range(2 ** n):
        S = [i for i in range(n) if s >> i & 1]
        x = solve([[(i == j) - W[i][j] for j in S] for i in S], [b[i] for i in S]) if S else []
        if x is None or any(v <= 0 for v in x): continue
        if any(sum(W[i][j] * v for j, v in zip(S, x)) + b[i] >= 0 for i in range(n) if i not in S): continue
        if S:
            J = mp.matrix([[mp.mpf((W[i][j] - (i == j)).numerator) / (W[i][j] - (i == j)).denominator for j in S] for i in S])
            ev = [J[0, 0]] if len(S) == 1 else mp.eig(J, left=False, right=False)
            if max(mp.re(e) for e in ev) >= 0: continue
        out.append(s)
    return out


def folding(n, R=10 ** 4):
    """Theorem 1. Neurons x_1..x_k, t with k = n-1."""
    k = n - 1; W = [[Fr(0)] * n for _ in range(n)]; b = [Fr(0)] * n
    T = [Fr(0)] * n; T[k] = Fr(1)
    for j in range(k):
        r = Fr(R) ** (k - j)
        W[j] = [r * v for v in T]; W[j][j] += 1 - r; b[j] = -r / 2
        T = [2 * v for v in T]; T[j] -= 4
    e = Fr(3, 2 ** k); W[k] = [e * v for v in T]; W[k][k] += 1; b[k] = -e / 2
    return W, b


def ring(r, L, R):
    """Theorem 2. L blocks of r neurons and one slow neuron y (last index)."""
    n = r * L + 1; W = [[Fr(0)] * n for _ in range(n)]; b = [Fr(0)] * n
    sigma = [None, Fr(1)]
    for i in range(2, r + 1): sigma.append(sigma[-1] * 2 ** (i + 3))
    M = 2 ** (r + 2) * sigma[r]; m = 4 * M
    seen = {n - 1: Fr(1)}                                # z of the first block is y
    for l in range(L):
        for i in range(1, r + 1):
            j = l * r + i - 1; rate = Fr(R) ** (n - 1 - j)
            for h, v in seen.items(): W[j][h] += rate * 2 ** (i + 1) * v
            for h in range(1, i): W[j][l * r + h - 1] -= rate * m / sigma[i - 1]
            W[j][j] += 1 - rate; b[j] = -2 * rate
        seen = {l * r + h: 2 * m / M for h in range(r)}
    for h, v in seen.items(): W[-1][h] = v
    return W, b


def noisy(W, b, eta, rng):
    f = lambda v: v * (1 + rng.choice((-1, 1)) * eta)
    return [[f(v) for v in row] for row in W], [f(v) for v in b]


def width(w):
    size = [comb(w, k) for k in range(w + 1)]; M = [[mp.mpf(0)] * (w + 1) for _ in range(w + 1)]
    for a in range(w + 1):
        left = sum(size[:a + 1])
        for k in range(w, -1, -1):
            t = min(left, size[k]); M[a][k] = mp.mpf(t) / 2 ** w; left -= t
    v = [mp.mpf(1)] * (w + 1)
    for _ in range(400):
        u = [sum(x * y for x, y in zip(row, v)) for row in M]; lam = max(u); v = [x / lam for x in u]
    return float(1 + mp.log(lam, 2) / w)


if __name__ == "__main__":
    print("1. folding network, n: stable states, 2^(n-2)+1")
    for n in range(2, 7):
        print("  ", n, len(stable_states(*folding(n))), 2 ** (n - 2) + 1)
    print("2. ring of blocks, every weight and bias off by 2 % with random signs: states without the one at y = 0, predicted ((2^r-1)^L-1)/2")
    rng = random.Random(1); eta = Fr(1, 50)
    for r, L, runs in ((2, 1, 40), (3, 1, 40), (4, 1, 20), (2, 2, 20), (2, 3, 2), (3, 2, 2)):
        W, b = ring(r, L, 10 ** 40); base = stable_states(W, b)
        same = all(stable_states(*noisy(W, b, eta, rng)) == base for _ in range(runs))
        print("   r =", r, "L =", L, "n =", r * L + 1, "states", len(base), "predicted", ((2 ** r - 1) ** L - 1) // 2, "same active sets in", runs, "noisy copies:", same)
    print("3. layers of width w: bits per neuron at most")
    for w in (1, 2, 3, 4, 8, 16, 64): print("  ", w, "%.3f" % width(w), " w*(1-rate) = %.3f" % (w * (1 - width(w))))
    h = lambda t: -t * log2(t) - (1 - t) * log2(1 - t)
    print("4. constant %.4f" % max(t * (1 - h(t)) for t in [i / 1000 for i in range(1, 500)]))
    for K in (2, 4, 6, 8, 10):
        cnt = 0; marg = Fr(1)
        for s in range(2 ** K):
            k = bin(s).count("1"); ms = []
            for i in range(K):
                on = s >> i & 1; T = k - on; u = Fr(K - 1, 2) - T
                ms.append((u if on else -u) / (T + Fr(K - 1, 2)))
            if min(ms) > 0: cnt += 1; marg = min(marg, min(ms))
        print("   winner-take-all K =", K, "states", cnt, "=", comb(K, K // 2), "margin", marg)
    print("5. no E-E synapses, 320 E and 80 I: at most %.1f bits" % log2(sum(comb(400, j) for j in range(81))))
