"""Checks for sections 6 and 8 of proofs.md. Python 3, no packages, a few seconds.
Sets are bit masks. Sections 6: exact fractions. Section 8 (Conjecture T): floating point."""
from fractions import Fraction as Q
from itertools import combinations
from math import log
import random

def T(F, n, w):
    F = list(F); N = len(F); V = 0
    f = [sum(x >> i & 1 for x in F) for i in range(n)]
    for x in F: V |= x
    top = lambda d: max(f[i] for i in range(n) if d >> i & 1)
    return N - 1 - sum(1 / (top(x ^ y) + w) for x, y in combinations(F, 2)) - sum(w / (top(V & ~x) + w) for x in F if x != V)

def family(n, generators):                       # union-closed, with the empty set
    S = {0}
    for _ in range(generators):
        g = random.randrange(1, 1 << n); S |= {g | s for s in S}
    return S

def partitions(l):
    if not l: yield []; return
    for p in partitions(l[1:]):
        yield [l[0]] + p
        for i in range(len(p)): yield p[:i] + [p[i] | l[0]] + p[i+1:]

def stacks_of_power_sets(n):
    out = set()
    def build(rest, F, V):
        if len(F) > 1: out.add(frozenset(F))
        for s in range(1, len(rest) + 1):
            for c in combinations(rest, s):
                for p in partitions(list(c)):
                    S = {V}
                    for a in p: S |= {x | a for x in S}
                    build([x for x in rest if x not in c], F | S, V | sum(c))
    points = [1 << i for i in range(n)]
    for s in range(n + 1):                       # points that lie in all members
        for c in combinations(points, s): build([x for x in points if x not in c], {sum(c)}, sum(c))
    return out

def conjecture_T(F, n):                          # smallest value of sum of mu over k members minus k^2/(2N)
    N = len(F); f = [sum(x >> i & 1 for x in F) for i in range(n)]
    order = sorted(range(n), key=lambda i: -f[i]); mu = []
    for X in F:
        agree, m = list(F), 0
        for i in order:
            rest = [Y for Y in agree if not (X ^ Y) >> i & 1]
            m += log(len(agree) / len(rest)) * f[i] / N; agree = rest
        mu.append(m / log(N))
    mu.sort(); s, worst = 0, 1
    for k, m in enumerate(mu, 1): s += m; worst = min(worst, s - k * k / (2 * N))
    return worst

if __name__ == "__main__":
    random.seed(1)
    for _ in range(400):
        A, B = family(3, random.randint(1, 4)), family(3, random.randint(1, 4)); a, b = len(A), len(B)
        w = Q(random.randint(0, 40), random.choice([1, 2, 3, 7])); V = 0
        for x in A: V |= x
        assert T({x | y << 3 for x in A for y in B}, 6, w) >= b * T(A, 3, w / b) + T(B, 3, w / a)
        assert T(A | {V | y << 3 for y in B}, 6, w) == T(A, 3, b + w - 1) + T(B, 3, w)
    print("product and stack rules: 400 pairs of families")
    S = stacks_of_power_sets(5)
    assert all(T(F, 5, Q(0)) == 0 and T(F, 5, Q(3, 2)) == 0 for F in random.sample(sorted(map(sorted, S)), 300))
    print("stacks of power sets on five points:", len(S)); assert len(S) == 4732
    A = {0, 1, 2, 3, 5, 7}
    for k in range(1, 5): assert T(A | {7 | y << 3 for y in range(1 << k)}, 3 + k, Q(0)) == Q(1, 2**k + 2)
    print("no fixed gap: 1/(2^k + 2) for k = 1, ..., 4")
    worst = min(conjecture_T(sorted(family(n, random.randint(2, 7))), n) for n in (4, 5, 6) for _ in range(100))
    print("Conjecture T, 300 families, smallest value:", round(worst, 6)); assert worst > -1e-9
