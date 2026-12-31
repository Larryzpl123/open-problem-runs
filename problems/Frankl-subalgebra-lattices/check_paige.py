"""Subloops of the Paige loop M(2) (120 elements, norm-1 Zorn vector matrices over F2): count, frequencies, generation by two elements,
and a search for good triples (a, b, m) with m a maximal subloop."""
from itertools import product
V = list(product((0,1), repeat=3)); dot = lambda u, v: sum(a*b for a, b in zip(u, v)) % 2
cr = lambda u, v: ((u[1]*v[2]+u[2]*v[1]) % 2, (u[2]*v[0]+u[0]*v[2]) % 2, (u[0]*v[1]+u[1]*v[0]) % 2)
add = lambda *w: tuple(sum(c) % 2 for c in zip(*w)); sc = lambda a, u: tuple(a*x for x in u)
E = [(a, u, v, b) for a in (0,1) for b in (0,1) for u in V for v in V if (a*b + dot(u, v)) % 2]
def mul(x, y):
    a, u, v, b = x; c, w, z, d = y
    return ((a*c + dot(u, z)) % 2, add(sc(a, w), sc(d, u), cr(v, z)), add(sc(c, v), sc(b, z), cr(u, w)), (dot(v, w) + b*d) % 2)
ix = {e: i for i, e in enumerate(E)}; n = len(E); M = [[ix[mul(x, y)] for y in E] for x in E]; one = next(i for i in range(n) if all(M[i][j] == j for j in range(n)))
assert n == 120 and all(sorted(r) == list(range(n)) for r in M) and any(M[M[a][b]][c] != M[a][M[b][c]] for a in range(20) for b in range(20) for c in range(20))
def close(mask):
    el = [i for i in range(n) if mask >> i & 1]; k = 0
    while k < len(el):
        a = el[k]; k += 1
        for b in el[:k]:
            for c in (M[a][b], M[b][a]):
                if not mask >> c & 1: mask |= 1 << c; el.append(c)
    return mask
def main():
    L = {1 << one}; st = list(L); memo = {}
    while st:
        T = st.pop(); left = ((1 << n) - 1) & ~T
        while left:
            a = (left & -left).bit_length() - 1; U = close(T | 1 << a); left &= ~U if False else ~(1 << a)
            if U not in L: L.add(U); st.append(U)
    full = (1 << n) - 1; cyc = sorted({close(1 << a) for a in range(n)} - {1 << one})
    up = {a: [T for T in L if T & a == a] for a in cyc}
    print("subloops", len(L), "shares by order", sorted({(bin(a).count("1"), len(up[a])) for a in cyc}))
    print("largest 2-generated subloop", max(bin(close(a | b)).count("1") for a in cyc[:3] + cyc[-3:] for b in cyc))
    mx = [m for m in L if m != full and not any(m != T != full and m & T == m for T in L)]
    good = {1: 0, 2: 0}
    for a in cyc[:1] + cyc[-1:]:
        for b in cyc:
            C = [T for T in up[a] if T & b == b]
            for m in mx:
                if m & a != a and m & b != b and len({T & m for T in C}) == len(C): good[1 if a == b else 2] += 1
    print("maximal subloops", len(mx), "good triples found with a sample a:", good)
main()
