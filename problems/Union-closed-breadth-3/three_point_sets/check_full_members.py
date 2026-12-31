#!/usr/bin/env python3
"""Random tests of Lemma 1 and Theorem 2 of full_members.md. Standard library only, exact integers."""
import random
from collections import Counter


def close(gens):
    F = {0}
    for g in gens:
        F |= {x | g for x in F}
    return F


def private(parts):
    """one private point for each part, or None if the parts are not independent"""
    out = []
    for i, x in enumerate(parts):
        rest = 0
        for k, y in enumerate(parts):
            if k != i:
                rest |= y
        own = x & ~rest
        if not own:
            return None
        out.append(own)
    return out


def main():
    rng = random.Random(7)
    families = pairs = 0
    seen = Counter()
    tight = 0
    while families < 1500:
        k = rng.randint(3, 8)
        dens = rng.choice((0.25, 0.4, 0.6))
        gens = {sum(1 << p for p in range(k) if rng.random() < dens) for _ in range(rng.randint(2, 9))} - {0}
        if not gens:
            continue
        F = [x for x in close(gens) if x]
        # the rank is reached by a minimal cover with join-irreducible members, and these are among the generators
        gens = sorted(gens)
        rep = {}
        for mask in range(1, 1 << len(gens)):
            parts = [g for i, g in enumerate(gens) if mask >> i & 1]
            own = private(parts)
            if own is None:
                continue
            m = 0
            for x in parts:
                m |= x
            if len(parts) > len(rep.get(m, ())):
                # one random private point for each part
                rep[m] = [rng.choice([p for p in range(k) if o >> p & 1]) for o in own]
        assert set(rep) == set(F)
        b = max(len(t) for t in rep.values())
        for m, t in rep.items():
            for m2, t2 in rep.items():
                assert sum(not m2 >> p & 1 for p in t) + sum(not m >> p & 1 for p in t2) <= b
                pairs += 1
        for r in range(1, b + 1):
            G = [m for m, t in rep.items() if len(t) >= r]
            top = max(sum(m >> p & 1 for m in G) for p in range(k))
            # top >= (1 - b/(2r)) g + b/(2r), multiplied by 2r
            assert 2 * r * top >= (2 * r - b) * len(G) + b
            tight += r == b and len(G) > 1 and 2 * top == len(G) + 1
        seen[b] += 1
        families += 1
    print('%d families (by breadth: %s), %d pairs of members, no failure' % (families, dict(sorted(seen.items())), pairs))
    print('families with g > 1 and equality for full members:', tight)
    print('all checks passed')


if __name__ == '__main__':
    main()
