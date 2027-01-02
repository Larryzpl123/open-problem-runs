#!/usr/bin/env python3
"""Examples for pair_tools.md: statements about the best pair that are false.
Every number printed is computed from the definitions. Standard library only.
Members are bit masks; the empty set is not listed, but T counts it."""
from itertools import combinations


def rotate(mask, n, step):
    for _ in range(step):
        mask = ((mask << 1) | (mask >> (n - 1))) & ((1 << n) - 1)
    return mask


def orbit(reps, n, step=1):
    out = set()
    for g in reps:
        while g not in out:
            out.add(g)
            g = rotate(g, n, step)
    return out


def closure(gens):
    fam = set()
    for g in gens:
        if g:
            fam |= {g | y for y in fam} | {g}
    return fam


def largest(fam, avoid=0, inside=-1):
    """Union of the members that avoid `avoid` and lie inside `inside`."""
    u = 0
    for x in fam:
        if not x & avoid and not x & ~inside:
            u |= x
    return u


def breadth_at_most_3(fam):
    irr = [x for x in fam if largest(fam - {x}, inside=x) != x]
    for a, b, c in combinations(irr, 3):
        pa, pb, pc, u = a & ~(b | c), b & ~(a | c), c & ~(a | b), a | b | c
        if pa and pb and pc:
            for d in irr:
                if d & ~u and pa & ~d and pb & ~d and pc & ~d:
                    return False
    return True


def analyse(name, gens, n, third=None):
    fam = closure(gens)
    col = {}
    for i in range(n):
        col.setdefault(frozenset(x for x in fam if x >> i & 1), i)
    col.pop(frozenset(), None)
    pts = sorted(col.values())
    pairs = []
    for p, q in combinations(pts, 2):
        m = 1 << p | 1 << q
        t = 1 + sum(1 for x in fam if not x & m)
        d = sum(1 for x in fam if x & m == m)
        pairs.append((t, -d, p, q))
    t, d, p, q = min(pairs)
    d = -d
    m = 1 << p | 1 << q
    T = {x for x in fam if not x & m} | {0}
    D = {x for x in fam if x & m == m}
    phi = {largest(T, inside=x) for x in D}
    f = max(sum(1 for x in fam if x >> i & 1) for i in pts)
    worst = min(-e for s, e, _, _ in pairs if s == t)
    ties = sum(1 for s, e, _, _ in pairs if (s, e) == (t, -d))
    print(f"{name}: members {len(fam)}, points {len(pts)}, "
          f"breadth <= 3: {breadth_at_most_3(fam)}, largest frequency {f}")
    print(f"   best pair {(p, q)} (of {ties}): |T| = {t}, |D| = {d}; smallest |D| among "
          f"the pairs with this |T|: {worst}; members of T not of the form "
          f"phi(d): {len(T - phi)}")
    if third is not None:
        s = 1 << third
        pay = []
        for c, o in ((p, q), (q, p)):
            X = {x for x in fam if x >> c & 1 and not x >> o & 1 and not x & s}
            pay.append(len({largest(X, inside=x) for x in D if x & s} & X))
        M = {i: largest(fam, avoid=1 << i) for i in pts}
        low = all(M[i] & ~M[third] or i == third for i in pts)
        print(f"   s = {third}: M_s minimal: {low}, |T_s| = "
              f"{sum(1 for x in T if x & s)}, paid members {pay[0]} + {pay[1]}")
    return fam


def main():
    analyse("E1", HAND, 8)
    analyse("E2", orbit([59, 89, 104, 120, 43], 7), 7)
    analyse("E3", orbit(E3, 14), 14)
    analyse("E4", orbit([1211, 1898, 1977, 1890, 2015, 1741, 2047], 11), 11, 6)
    analyse("E5", E5, 10)
    analyse("E6", E6, 12)


# E1: points a b p q c d r s = bits 0..7
a, b, P, Q, c, d, r, s = (1 << i for i in range(8))
HAND = [a, b, P | c | d, P | c | d | r, P | c | d | r | s,
        Q | r | s | a, Q | r | s | b, Q | r | s | a | c, Q | r | s | a | d,
        Q | r | s | b | c, Q | r | s | b | d]
E3 = [1775, 2029, 2047, 3423, 3931, 3967, 4091, 6139, 7647]  # with rotations
E5 = [645, 627, 80, 2, 901, 121, 827, 64, 517, 112, 5, 514, 949, 819, 4, 249,
      551, 883, 562, 626, 113, 117, 581, 546]


def block_rotations(gens):
    """Rotate the three blocks of four points at the same time."""
    out = set()
    for g in gens:
        for _ in range(4):
            out.add(g)
            g = sum(rotate(g >> 4 * i & 15, 4, 1) << 4 * i for i in range(3))
    return out


E6 = block_rotations([0x1, 0x56F, 0x554, 0x5D4, 0x5D1, 0x55A])

if __name__ == "__main__":
    main()
