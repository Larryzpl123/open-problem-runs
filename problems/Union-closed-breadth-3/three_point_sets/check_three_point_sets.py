#!/usr/bin/env python3
"""Checks for three_point_sets.md: the two example families, and random tests of Lemma 1 and Theorem 3.
Standard library only, exact integers. The proofs in the text do not depend on this program,
except where the text says "checked by the program"."""
import random
from itertools import combinations, permutations


def close(gens):
    F = {0}
    for g in gens:
        F |= {x | g for x in F}
    return F


class Family:
    def __init__(self, gens, names):
        self.names = names
        self.members = [x for x in close(gens) if x]
        self.N = len(self.members) + 1
        self.all = (1 << len(self.members)) - 1
        # col[p] = set of the nonempty members that contain the point p, as a bit mask
        self.col = [sum(1 << i for i, x in enumerate(self.members) if x >> p & 1) for p in range(len(names))]

    def breadth_at_most_3(self):
        """breadth >= 4 iff there are four points and, for each of them, a member containing it and not the other three"""
        c = self.col
        for q in combinations(range(len(c)), 4):
            a, b, d, e = (c[p] for p in q)
            if a & ~(b | d | e) and b & ~(a | d | e) and d & ~(a | b | e) and e & ~(a | b | d):
                return False
        return True

    def two_points_suffice(self):
        return any(a | b == self.all for a, b in combinations(self.col, 2))

    def triples(self):
        """all three-point sets that meet every nonempty member"""
        for t in combinations(range(len(self.col)), 3):
            if self.col[t[0]] | self.col[t[1]] | self.col[t[2]] == self.all:
                yield t

    def counts(self, t):
        a, b, c = (self.col[p] for p in t)
        d = [(a & ~b & ~c).bit_count(), (b & ~a & ~c).bit_count(), (c & ~a & ~b).bit_count()]
        # pair[j] = members containing the two points other than t[j], and not t[j]
        pair = [(b & c & ~a).bit_count(), (a & c & ~b).bit_count(), (a & b & ~c).bit_count()]
        return d, pair, (a & b & c).bit_count()

    def freq(self, p):
        return self.col[p].bit_count()


def bits(names):
    index = {s: 1 << i for i, s in enumerate(names)}
    return lambda *t: sum(index[s] for s in t)


def three_chains(n):
    P = [['%s%d' % (s, i) for i in range(1, n + 1)] for s in 'xyz']
    names = ['c1', 'c2', 'c3'] + P[0] + P[1] + P[2]
    S = bits(names)
    gens = []
    for c, base, first, second in (('c1', 2, 0, 1), ('c2', 1, 0, 2), ('c3', 0, 1, 2)):
        gens += [S(c, *P[base], *P[first][:i]) for i in range(n + 1)]
        gens += [S(c, *P[base], *P[first], *P[second][:i]) for i in range(1, n + 1)]
    return Family(gens, names)


def grid(a):
    p = ['p%d' % i for i in range(1, a)]
    q = ['q%d' % i for i in range(1, a)]
    s = ['s%d' % i for i in range(1, a * (a - 1) + 1)]
    names = ['c1', 'c2', 'c3'] + p + q + s
    S = bits(names)
    gens = [S('c1', *p[:i]) for i in range(a)] + [S('c1', *q[:i]) for i in range(a)]
    gens += [S('c2', *p, *q, *s), S('c3', *p, *q, *s)]
    gens += [S('c2', 'c3', *s[:i]) for i in range(len(s) + 1)]
    return Family(gens, names)


def main():
    print('Example A (three chains)')
    for n in range(1, 7):
        F = three_chains(n)
        d, pair, n3 = F.counts((0, 1, 2))
        least = min(sum(F.counts(t)[0]) for t in F.triples())
        assert F.breadth_at_most_3() and not F.two_points_suffice()
        assert F.N == 9 * n + 8 and d == [2 * n + 1] * 3 and pair == [n + 1] * 3 and n3 == 1
        assert [F.freq(i) for i in range(3)] == [4 * n + 4] * 3
        print('  n = %d: N = %d, n1 = %d, smallest n1 over all three-point sets = %d' % (n, F.N, sum(d), least))
        assert least < sum(d)

    print('Example B (grid)')
    for a in range(3, 7):
        F = grid(a)
        rows = []
        for t in F.triples():
            d, pair, n3 = F.counts(t)
            rows.append((sum(d), -n3, sum(pair), t))
        rows.sort()
        n1, m3, n2, t = rows[0]
        ties = [r for r in rows if r[0] == n1]
        assert F.breadth_at_most_3() and not F.two_points_suffice()
        assert t == (0, 1, 2) and all(r[1] > m3 for r in rows[1:] if r[0] == n1)
        assert n2 < n1
        print('  a = %d: N = %d, n1 = %d, n2 = %d, n3 = %d; sets with this n1: %d, of them with n2 < n1: %d'
              % (a, F.N, n1, n2, -m3, len(ties), sum(r[2] < r[0] for r in ties)))

    print('Random tests of Lemma 1 and Theorem 3')
    rng = random.Random(1)
    lemma = theorem = 0
    while theorem < 300:
        k = rng.randint(5, 8)
        gens = [1 << rng.randrange(3) | rng.getrandbits(k) & rng.getrandbits(k) << 1 for _ in range(rng.randint(4, 8))]
        F = Family(gens, [str(i) for i in range(max(gens).bit_length())])
        if F.two_points_suffice():
            continue
        T = [(sum(F.counts(t)[0]), t) for t in F.triples()]
        if not T:
            continue
        least = min(T)[0]
        for n1, t in T:
            d, pair, n3 = F.counts(t)
            nonempty = F.N - 1
            for j in range(3):
                i, m = (x for x in range(3) if x != j)
                assert F.freq(t[i]) + F.freq(t[m]) == nonempty + pair[j] + n3 - d[j] and pair[j] >= 1
            lemma += 1
            if n1 > least:
                continue
            for i, j, m in permutations(range(3)):
                if i > m:
                    continue
                ci, cj, cm = (F.col[t[x]] for x in (i, j, m))
                Dj, Di, Dm = cj & ~ci & ~cm, ci & ~cj & ~cm, cm & ~ci & ~cj
                for p in range(len(F.col)):
                    c = F.col[p]
                    if p == t[j] or Dj & ~c:
                        continue
                    if (ci & cj & ~cm & c).bit_count() + (cj & cm & ~ci & c).bit_count() \
                            >= (Di & ~c).bit_count() + (Dm & ~c).bit_count():
                        assert 2 * max(F.freq(x) for x in t) >= F.N
                        theorem += 1
    print('  Lemma 1: %d sets, Theorem 3: %d cases, no failure' % (lemma, theorem))
    print('all checks passed')


if __name__ == '__main__':
    main()
