#!/usr/bin/env python3
"""Checks for pair_entropy.md. Standard library only.
Members are bit masks; the empty set is not listed, but T counts it."""
import random
from itertools import combinations
from math import isqrt, log2, sqrt

G = (1 + sqrt(5)) / 2


def closure(gens):
    fam = set()
    for g in gens:
        if g:
            fam |= {g | y for y in fam} | {g}
    return fam


def largest(fam, avoid=0, inside=-1):
    u = 0
    for x in fam:
        if not x & avoid and not x & ~inside:
            u |= x
    return u


def breadth_at_most_3(fam):
    irr = [x for x in fam if largest(fam - {x}, inside=x) != x]
    for a, b, c, d in combinations(irr, 4):
        if a & ~(b | c | d) and b & ~(a | c | d) and c & ~(a | b | d) and d & ~(a | b | c):
            return False
    return True


def analyse(name, gens, n, rule):
    """For every best pair print the points s chosen by the rule and their paid members."""
    fam = closure(gens)
    col = {}
    for i in range(n):
        col.setdefault(frozenset(x for x in fam if x >> i & 1), i)
    col.pop(frozenset(), None)
    pts = sorted(col.values())
    key = {}
    for p, q in combinations(pts, 2):
        m = 1 << p | 1 << q
        key[p, q] = (1 + sum(not x & m for x in fam), -sum(x & m == m for x in fam))
    best = min(key.values())
    top = max(sum(x >> i & 1 for x in fam) for i in pts)
    print(f"{name}: members {len(fam)}, points {len(pts)}, breadth <= 3: "
          f"{breadth_at_most_3(fam)}, |T| = {best[0]}, |D| = {-best[1]}, largest frequency {top}")
    for (p, q), v in key.items():
        if v != best:
            continue
        m = 1 << p | 1 << q
        T = [x for x in fam if not x & m]
        D = [x for x in fam if x & m == m]
        rows = []
        for s in pts:
            if s in (p, q):
                continue
            sides = [{x for x in fam if x & m == 1 << c and not x >> s & 1} for c in (p, q)]
            paid = [len({largest(X, inside=d) for d in D if d >> s & 1} - {0}) for X in sides]
            value = {"D^s smallest": -sum(not d >> s & 1 for d in D),
                     "A^s + B^s largest": len(sides[0]) + len(sides[1]),
                     "T_s largest": sum(t >> s & 1 for t in T)}[rule]
            rows.append((value, s, paid))
        chosen = [(abs(v), s, paid) for v, s, paid in rows if v == max(r[0] for r in rows)]
        print(f"   pair {(p, q)}, rule '{rule}': " + "; ".join(
            f"s = {s} (value {v}) has {a} + {b} paid members" for v, s, (a, b) in chosen)
            + f"; most paid members over all s: {max(sum(r[2]) for r in rows)}")


E7 = [256, 388, 391, 19, 404, 416, 417, 301, 303, 179, 54, 188, 316, 199, 231, 237, 243, 504]
E8 = [256, 2, 262, 22, 288, 55, 312, 316, 317, 63, 64, 65, 335, 81, 95, 361, 121, 125, 191]
E9 = [6, 8, 765, 22, 32, 288, 309, 370, 72, 73, 74, 591, 86, 87, 599, 861, 369, 989, 478]


def excluded(n, t):
    """Does Theorem G exclude the value |T| = t for N = n?"""
    m = n / 2 - t + 1
    if m <= 1 or t < 2:
        return t < 2
    eps = (t - 2) / m
    return eps < 1 - 1 / G and m ** (1 / G - G * eps) >= t


def h(x):
    return 0.0 if x <= 0 or x >= 1 else -x * log2(x) - (1 - x) * log2(1 - x)


def main():
    analyse("E7", E7, 9, "D^s smallest")
    analyse("E8", E8, 9, "A^s + B^s largest")
    analyse("E9", E9, 10, "T_s largest")

    row = []
    for n in (100, 358, 1000, 5000, 10000, 100000):
        t = 1
        while excluded(n, t + 1):
            t += 1
        row.append((n, t))
    print("table (N, largest |T| excluded):", row)
    bad = [n for n in range(4, 10001) if not excluded(n, isqrt(n + 1))]
    print("with |T|^2 <= N + 1: excluded for every N from", max(bad) + 1, "to 10000")

    grid = [i / 400 for i in range(1, 400)]
    print("smallest h(xy)/(x h(y) + y h(x)) on a grid:",
          round(min(h(x * y) / (x * h(y) + y * h(x)) for x in grid for y in grid), 5),
          " g/2 =", round(G / 2, 5))

    rng = random.Random(1)
    tests, worst = 0, 9.0
    while tests < 5000:
        n = rng.randint(3, 7)
        fams = []
        for _ in range(2):
            fam = closure([rng.randrange(1, 1 << n) for _ in range(rng.randint(2, 5))])
            fams.append(fam | {0} if rng.random() < .5 else fam)
        x, y = fams
        if min(len(x), len(y)) < 2:
            continue
        eps = max(0, max(sum(a >> i & 1 for a in x) / len(x) + sum(b >> i & 1 for b in y) / len(y)
                         for i in range(n)) - 1)
        if eps >= 1 - 1 / G:
            continue
        joins = len({a | b for a in x for b in y})
        bound = (len(x) * len(y)) ** (G / 2 * (1 - 1 / G - eps))
        worst = min(worst, joins / bound)
        tests += 1
    print(f"Lemma 3 on {tests} random pairs: smallest |X v Y| / bound = {worst:.3f}")


if __name__ == "__main__":
    main()
