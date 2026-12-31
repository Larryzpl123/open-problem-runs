"""Check of the proof of Theorem 3 in README.md: in the lattice of subsemigroups (empty one included) of a finite semigroup S,
the element chosen by the proof generates a join-irreducible subsemigroup and lies in at most half of the subsemigroups.
Also checks, for each choice, that T -> T & m is injective on the T containing x and y, and that m is closed and misses x, y."""
from itertools import product, combinations
from math import gcd
import random
def subs(n, M):
    def cl(mask):
        el = [i for i in range(n) if mask >> i & 1]; k = 0
        while k < len(el):
            a = el[k]; k += 1
            for b in el[:k]:
                for c in (M[a][b], M[b][a]):
                    if not mask >> c & 1: mask |= 1 << c; el.append(c)
        return mask
    seen = {0}; st = [0]
    while st:
        T = st.pop()
        for a in range(n):
            if not T >> a & 1:
                U = cl(T | 1 << a)
                if U not in seen: seen.add(U); st.append(U)
    return seen, cl
def order_info(M, x):
    p = [x]
    while True:
        y = M[p[-1]][x]
        if y in p: return p.index(y), len(p) - p.index(y)      # index-1, period
        p.append(y)
def primepower(k):
    if k == 1: return True
    q = next(d for d in range(2, k+1) if k % d == 0)
    while k % q == 0: k //= q
    return k == 1
def classes(n, M):
    R = [frozenset([a] + M[a]) for a in range(n)]
    L = [frozenset([a] + [M[b][a] for b in range(n)]) for a in range(n)]
    J = [frozenset(R[a] | {M[b][c] for b in range(n) for c in R[a]}) for a in range(n)]
    return R, L, J
def check(n, M, stat):
    F, cl = subs(n, M); N = len(F); R, L, Jd = classes(n, M); full = (1 << n) - 1
    cnt = [sum(T >> a & 1 for T in F) for a in range(n)]
    for J in {frozenset(b for b in range(n) if Jd[b] == Jd[a]) for a in range(n) if not any(Jd[a] < Jd[b] for b in range(n))}:
        low = full & ~sum(1 << a for a in J)
        pairs = []                                               # (x, y, m)
        if not any(M[a][a] == a for a in J):
            pairs = [(x, x, full & ~(1 << x)) for x in J]; kind = "non-regular"
        else:
            nR, nL = len({R[a] for a in J}), len({L[a] for a in J})
            good = lambda x: M[x][x] not in J or M[x][x] == x
            if nR > 1 and nL > 1:
                kind = "both >1"
                for x in J:
                    for y in J:
                        if R[x] != R[y] and L[x] != L[y] and M[x][y] in J and M[y][x] in J and good(x) and good(y):
                            pairs.append((x, y, full & ~sum(1 << t for t in J if R[t] == R[x] or L[t] == L[y])))
            else:
                e = next(a for a in J if M[a][a] == a)
                G = [a for a in J if R[a] == R[e] and L[a] == L[e]]
                if len(G) == 1: kind = "zero band"; pairs = [(x, x, full & ~(1 << x)) for x in J]
                else:
                    kind = "group type"
                    inv = {g: next(h for h in G if M[g][h] == e) for g in G}
                    subsG = [T for T in F if T and all(T >> a & 1 == 0 or a in G for a in range(n))]
                    normal = [T for T in subsG if T >> e & 1 and T != sum(1 << g for g in G) and all(T >> M[M[g][h]][inv[g]] & 1 for g in G for h in G if T >> h & 1)]
                    normal = [T for T in normal if not any(T != U and T & U == T for U in normal)]
                    E = [a for a in J if M[a][a] == a]
                    for Nn in normal:
                        m = low
                        for t in J:
                            g = M[M[e][t]][e]                     # projection of J onto G
                            if Nn >> g & 1: m |= 1 << t
                        cand = [t for t in J if not m >> t & 1 and primepower(order_info(M, t)[1])]
                        for x in cand:
                            for y in cand:
                                H = cl(1 << M[M[e][x]][e] | 1 << M[M[e][y]][e] | Nn)
                                if H == sum(1 << g for g in G): pairs.append((x, y, m))
        assert pairs, ("no choice", M)
        stat[kind] = stat.get(kind, 0) + 1
        for x, y, m in (pairs if len(pairs) < 9 else random.sample(pairs, 8)):
            assert m in F and not m >> x & 1 and not m >> y & 1
            C = [T for T in F if T >> x & 1 and T >> y & 1]
            assert len({T & m for T in C}) == len(C)
            assert 2 * min(cnt[x], cnt[y]) <= N
            for z in (x, y):
                P = [T for T in F if T & cl(1 << z) == T and T != cl(1 << z)]
                assert max(P, key=lambda T: bin(T).count("1")) in P and any(all(U & V == U for U in P) for V in P)
    return N
def all_semigroups(n):
    cells = list(product(range(n), repeat=2)); M = [[-1]*n for _ in range(n)]
    def ok():
        for a, b, c in product(range(n), repeat=3):
            ab, bc = M[a][b], M[b][c]
            if ab >= 0 and bc >= 0 and M[ab][c] >= 0 and M[a][bc] >= 0 and M[ab][c] != M[a][bc]: return False
        return True
    def rec(k):
        if k == len(cells): yield [r[:] for r in M]; return
        a, b = cells[k]
        for v in range(n):
            M[a][b] = v
            if ok(): yield from rec(k+1)
        M[a][b] = -1
    yield from rec(0)
def generated(gens, mul):
    el = list(gens); idx = {g: i for i, g in enumerate(el)}; k = 0
    while k < len(el):
        for g in gens:
            c = mul(el[k], g)
            if c not in idx: idx[c] = len(el); el.append(c)
        k += 1
    return len(el), [[idx[mul(a, b)] for b in el] for a in el]
if __name__ == "__main__":
    stat = {}
    for n in (1, 2, 3, 4):
        c = 0
        for M in all_semigroups(n): check(n, M, stat); c += 1
        print("order", n, "labelled semigroups", c, stat)
    random.seed(1); comp = lambda f, g: tuple(g[i] for i in f); stat = {}; done = big = 0
    while done < 300:
        d = random.choice((3, 4, 4, 5)); g = [tuple(random.randrange(d) for _ in range(d)) for _ in range(random.choice((1, 2, 2, 3)))]
        if random.random() < .5: p = list(range(d)); random.shuffle(p); g[0] = tuple(p)
        n, M = generated(list(dict.fromkeys(g)), comp)
        if n > 14: continue
        big = max(big, check(n, M, stat)); done += 1
    print("random transformation semigroups", done, stat, "largest lattice", big)
    # rectangular, left/right group and Rees matrix types
    stat = {}
    S3 = [(0,1,2),(1,0,2),(0,2,1),(2,1,0),(1,2,0),(2,0,1)]
    Z = lambda k: ([(i,) for i in range(k)], lambda a, b: ((a[0]+b[0]) % k,))
    for (G, mu) in (Z(1), Z(2), Z(3), Z(4), Z(6), (S3, comp)):
        for I, Lam in ((1,1),(2,1),(1,2),(2,2),(3,2),(3,1)):
            if len(G)*I*Lam > 14: continue
            for _ in range(6):
                P = {(l, i): random.choice([None] + G) for l in range(Lam) for i in range(I)}
                if any(all(P[l,i] is None for i in range(I)) for l in range(Lam)) or any(all(P[l,i] is None for l in range(Lam)) for i in range(I)): continue
                El = [(i, g, l) for i in range(I) for g in G for l in range(Lam)] + [0]
                def mul(a, b):
                    if a == 0 or b == 0 or P[a[2], b[0]] is None: return 0
                    return (a[0], mu(mu(a[1], P[a[2], b[0]]), b[1]), b[2])
                ix = {a: k for k, a in enumerate(El)}
                check(len(El), [[ix[mul(a, b)] for b in El] for a in El], stat)
    print("Rees matrix semigroups with zero", stat)
