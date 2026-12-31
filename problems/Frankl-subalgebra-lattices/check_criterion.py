"""How many small lattices have a 'good triple' (a, b, m)?  a, b join-irreducible, neither below m, and T -> T & m injective on T >= a v b.
Lattices are given as intersection-closed families on [n] containing [n]; also: Frankl itself is checked."""
import random
def test(L):
    L = sorted(L); JI = []
    bot = L[0]
    for A in L: bot &= A
    for a in L:
        if a == bot: continue
        P = [T for T in L if T & a == T and T != a]
        if any(all(T & U == T for T in P) for U in P): JI.append(a)
    up = {a: frozenset(T for T in L if T & a == a) for a in JI}; N = len(L)
    fr = any(2*len(up[a]) <= N for a in JI); kind = None
    for i, a in enumerate(JI):
        for b in JI[i:]:
            C = up[a] & up[b]
            for m in L:
                if m & a != a and m & b != b and len({T & m for T in C}) == len(C):
                    if a == b: return fr, 1
                    kind = 2
    return fr, kind
def moore(n):
    full = 2**n - 1; seen = {frozenset([full])}; st = list(seen)
    while st:
        F = st.pop()
        for A in range(full):
            if A not in F:
                G = set(F); G.add(A); G |= {A & B for B in F}; G = frozenset(G)
                if G not in seen: seen.add(G); st.append(G)
    return seen
if __name__ == "__main__":
    for n in (2, 3, 4):
        r = {}
        for F in moore(n):
            if len(F) > 1: k = test(F); r[k] = r.get(k, 0) + 1
        print("n =", n, "(Frankl, generators needed or None):", r)
    random.seed(3); r = {}
    for _ in range(4000):
        n = random.choice((6, 7, 8)); F = {2**n - 1}
        for _ in range(random.randint(4, 11)):
            A = random.randrange(2**n); F |= {A} | {A & B for B in F}
        k = test(F); r[k] = r.get(k, 0) + 1
        if k[1] is None and (r[k] == 1): print("no good triple, size", len(F), sorted(bin(A)[2:].zfill(n) for A in F))
    print("random families on 6 to 8 points:", r)
    def closure(gen, n):                                   # union-closed family, then complements
        F = {0}
        for g in gen: F |= {A | g for A in F}
        return {2**n - 1 & ~A for A in F}
    def cyclic(n, S): return {sum(1 << (x + b) % n for x in S) for b in range(n)}
    affine = {sum(1 << (a*x + b) % 11 for x in (1, 3, 4, 5, 7, 9)) for a in (1, 3, 4, 5, 9) for b in range(11)}
    for name, F, size in (("Z/11, affine images of {1,3,4,5,7,9}", closure(affine, 11), 343),
                          ("Z/10, translates of {0,1,3}", closure(cyclic(10, (0, 1, 3)), 10), 192),
                          ("lines of PG(2,3)", closure(cyclic(13, (0, 1, 3, 9)), 13), 704)):
        assert len(F) == size and test(F) == (True, None)
        print(name, "-", size, "members: Frankl holds, no good triple")
