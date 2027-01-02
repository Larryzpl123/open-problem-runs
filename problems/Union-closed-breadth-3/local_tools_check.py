"""Exact checks of local_tools.md on random union-closed families. The proofs do not use them.
Written by Claude (Anthropic) under the direction of Peilin Larry Zhong. Standard library only, runs in a few seconds."""
import random
from fractions import Fraction as Q
from itertools import combinations

pc = lambda x: bin(x).count('1')

def family(n, k):
    S = set()
    for _ in range(k):
        x = random.randrange(1, 1 << n) & (random.randrange(1 << n) | random.randrange(1 << n))
        if x:
            S |= {x | y for y in S} | {x}
    return sorted(S)

def lemma1(tries):
    strong = tight = weak = 0
    for _ in range(tries):
        n = random.choice((5, 6, 7)); D = family(n, random.randrange(3, 7)); N = len(D)
        for W in D:
            pts = [1 << i for i in range(n) if W >> i & 1]
            for i, c in enumerate(pts):
                for e in pts[i:]:
                    I = [x for x in D if not x & (c | e)]
                    if len({x | W for x in I}) < len(I): continue
                    s = sum(bool(x & c) + bool(x & e) for x in D)
                    if any(x | W == W for x in I): assert s >= N; weak += 1
                    else: assert s >= N + 1; strong += 1; tight += s == N + 1
    print('Lemma 1:', strong, 'cases with N\'+1, equality in', tight, '; ', weak, 'cases with N\'')

def lemma2(tries):
    used = 0
    for _ in range(tries):
        n = random.choice((5, 6, 7)); D = family(n, random.randrange(3, 7)); N = len(D)
        if not D: continue
        V = random.choice(D); ins = [i for i in range(n) if V >> i & 1]; out = [i for i in range(n) if not V >> i & 1]
        w = [0] * n; m = 4; k = random.randrange(m + 1) if out else m          # total weight 2 in units of 2/m
        for _ in range(k): w[random.choice(ins)] += 1
        for _ in range(m - k): w[random.choice(out)] += 1
        wt = lambda x: Q(2 * sum(w[i] for i in range(n) if x >> i & 1), m)
        nu = wt(V); mu = 2 - nu; A = [x for x in D if not x & V]; img = {x | V for x in A} | {V}
        fib = {}
        for x in D:
            if x & V and x not in img: fib[x & ~V] = fib.get(x & ~V, 0) + wt(x) - 1
        surplus = nu - 1 + sum(2 * wt(x) - mu for x in A)
        assert sum(wt(x) - 1 for x in D) == surplus + sum(fib.values())       # the identity in the proof
        if surplus > 0 and all(v >= 0 for v in fib.values()):
            used += 1; assert max(2 * sum(x >> i & 1 for x in D) for i in range(n)) > N
    print('Lemma 2: identity checked; hypotheses satisfied in', used, 'cases')

def theorem3(tries):
    cnt = eq1 = eq2 = 0
    for _ in range(tries):
        n, k = random.choice(((5, 4), (6, 4), (7, 5), (8, 5))); D = family(n, k); d = len(D)
        if d < 2: continue
        T = D[0]
        for x in D: T |= x
        B = {}
        for w in D:
            if w == T: continue
            pts = [1 << i for i in range(n) if T >> i & 1 and not w >> i & 1]
            for z in (1, 2):
                o = [sum(t) for t in combinations(pts, z) if all(u & sum(t) or u | w == w for u in D)]
                if o: B[w] = (random.choice(o), z); break
            else: break
        if len(B) < d - 1: continue                                            # some |B_w| > 2
        cnt += 1
        lam = lambda s: sum(pc(b & s) * (2 // z) for b, z in B.values())       # 2(d-1) times lambda(s)
        a = sum(lam(u) for u in D); assert a >= d * (d - 1); eq1 += a == d * (d - 1)
        for _ in range(6):
            s = random.randrange(1 << n); j = len({x | s for x in D})
            assert lam(s) - (d - 1) >= -(j - 1); eq2 += lam(s) - (d - 1) == -(j - 1)
    print('Theorem 3:', cnt, 'families; equality in part 1:', eq1, ', in part 2:', eq2)

if __name__ == '__main__':
    random.seed(1); lemma1(10000); lemma2(40000); theorem3(15000); print('all checks passed')
