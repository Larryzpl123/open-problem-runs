"""Test of Theorem 12 (breadth_two_pairs.md) on small and random families.

A set is an integer whose bits are its points. Families are stored without the
empty set. Standard library only.
"""
import random
from itertools import combinations


def breadth_at_most_2(family):
    """No three members with private points."""
    return not any(x & ~(y | z) and y & ~(x | z) and z & ~(x | y)
                   for x, y, z in combinations(family, 3))


def add(family, g):
    """Union closure of family + {g}, for a union-closed family."""
    return family | {g} | {x | g for x in family}


def test(family, n):
    """Check both parts. Returns None if a point is common to all members."""
    common = (1 << n) - 1
    for x in family:
        common &= x
    if common:
        return None
    m = len(family)
    f = [sum(x >> i & 1 for x in family) for i in range(n)]
    partners = {i: [] for i in range(n)}
    for i, j in combinations(range(n), 2):
        if all(x & (1 << i | 1 << j) for x in family):
            partners[i].append(j)
            partners[j].append(i)
    # part 1
    best = max(f[i] + f[j] for i in range(n) for j in partners[i])
    assert 3 * best >= 4 * m, family
    # part 2
    for a in range(n):
        if not partners[a]:
            continue
        top = max(f[b] for b in partners[a])
        assert 2 * top >= m + 1, (family, a)
        for b in partners[a]:
            if f[b] == top:
                only_a = sum(1 for x in family if x >> a & 1 and not x >> b & 1)
                both = sum(1 for x in family if x >> a & 1 and x >> b & 1)
                assert both >= only_a, (family, a, b)
    return 3 * best == 4 * m


def exhaustive(n):
    seen = {frozenset()}
    stack = [frozenset()]
    tested = equal = 0
    while stack:
        family = stack.pop()
        if family:
            r = test(family, n)
            if r is not None:
                tested += 1
                equal += r
        for g in range(1, 1 << n):
            if g not in family:
                new = frozenset(add(family, g))
                if new not in seen and breadth_at_most_2(new):
                    seen.add(new)
                    stack.append(new)
    print(f"{n} points: {len(seen) - 1} families of breadth <= 2, "
          f"{tested} without a common point, equality in {equal}")


def sampled(count, seed):
    rng = random.Random(seed)
    tested = largest = 0
    while tested < count:
        n = rng.randint(5, 9)
        family = frozenset()
        failures = 0
        while failures < 20 and len(family) < 60:
            g = rng.randrange(1, 1 << n)
            if family and rng.random() < 0.6:
                g = rng.choice(sorted(family)) ^ (1 << rng.randrange(n))
            if g == 0 or g in family:
                failures += 1
                continue
            new = frozenset(add(family, g))
            if len(new) > 80 or not breadth_at_most_2(new):
                failures += 1
                continue
            family, failures = new, 0
            if test(family, n) is not None:
                tested += 1
                largest = max(largest, len(family))
    print(f"random: {tested} families, up to {largest} nonempty members")


def examples(limit):
    for k in range(1, limit + 1):
        family = frozenset(t | ((1 << i) - 1) << 2
                           for t in (1, 2, 3) for i in range(k))
        assert len(family) == 3 * k
        assert all(x | y in family for x in family for y in family)
        assert breadth_at_most_2(family)
        assert test(family, k + 1) is True
    print(f"examples with equality: m = 3, 6, ..., {3 * limit}")


if __name__ == "__main__":
    for points in (2, 3, 4):
        exhaustive(points)
    sampled(20000, 1)
    examples(8)
    print("ALL CHECKS PASSED")
