"""Independent check of the finite part of proof.md.  Standard library only, exact arithmetic.

    python3 check.py

Reads states.txt (certificates) and realizations.txt (vertex lists of polytopes).
Bit masks: neuron i (0..5) is the bit 1<<i.  A state is (H, E, Om, X) as in proof.md.
"""
import ast, os, sys, time
from fractions import Fraction as Fr
from math import gcd, lcm
from itertools import combinations, permutations
from collections import Counter
from functools import reduce
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__))
sys.setrecursionlimit(10000)
bits = lambda w: [i for i in range(6) if w >> i & 1]
size = lambda w: bin(w).count('1')

# ---------------------------------------------------------------- complexes
def faces(H, E=()):
    D = {0}
    for f in list(H) + list(E):
        b = bits(f)
        for r in range(1, len(b) + 1):
            for c in combinations(b, r): D.add(sum(1 << i for i in c))
    return D
def link(H, v): return [f & ~(1 << v) for f in H if f >> v & 1]
def component(edges, start):
    c = start; grow = True
    while grow:
        grow = False
        for e in edges:
            if e & c and e & ~c: c |= e; grow = True
    return c
def is_tree(edges):
    if not edges: return False
    vs = 0
    for e in edges: vs |= e
    return size(vs) == len(edges) + 1 and component(edges, edges[0]) == vs
def relation(H, Om, P, K, Q):
    """Lemma 1: some v in Om lies in P, K, Q, and K\\v separates P\\v from Q\\v in L_v"""
    if K == P or K == Q or P == Q: return False
    for v in Om:
        if P >> v & 1 and K >> v & 1 and Q >> v & 1:
            L = link(H, v); k = K & ~(1 << v); rest = [e for e in L if e != k]
            a, b = [1 << i for i in bits(k)]
            ca, cb = component(rest, a), component(rest, b)
            p, q = P & ~(1 << v), Q & ~(1 << v)
            if (p & ca == p and q & cb == q) or (p & cb == p and q & ca == q): return True
    return False
def straight(H, Om, W):
    return all(f in H for f in W) and all(relation(H, Om, *W[i:i + 3]) for i in range(len(W) - 2))

# ---------------------------------------------------------------- isomorphism
PERM = [[sum(1 << p[i] for i in bits(w)) for w in range(64)] for p in permutations(range(6))]
_canon = {}
def canonH(H):
    H = tuple(sorted(H))
    if H not in _canon:
        best = min(tuple(sorted(m[h] for h in H)) for m in PERM)
        _canon[H] = best, [m for m in PERM if tuple(sorted(m[h] for h in H)) == best]
    return _canon[H]
def canon(H, E, Om, X):
    k, ms = canonH(H); o = sum(1 << v for v in Om)
    return min((k, tuple(sorted(m[e] for e in E)), m[o], tuple(sorted(m[x] for x in X))) for m in ms)

# ---------------------------------------------------------------- obstructions
W = lambda names: [sum(1 << 'abcdef'.index(c) for c in s) for s in names]
def separated_pairs(cyclic, S, T):
    """four points a,b,a',b' in cyclic order with a,a' over S and b,b' over T"""
    n = len(cyclic); s = [f & S == S for f in cyclic]; t = [f & T == T for f in cyclic]
    for i, j, k, l in combinations(range(n), 4):
        if s[i] and t[j] and s[k] and t[l] or t[i] and s[j] and t[k] and s[l]: return True
    return False
def interleavings(m, n):
    """strictly increasing positions for m and n interior points on a common segment"""
    def go(i, j, pos, a, b):
        if i == m and j == n: yield tuple(a), tuple(b), pos; return
        if i < m: yield from go(i + 1, j, pos + 1, a + [pos], b)
        if j < n: yield from go(i, j + 1, pos + 1, a, b + [pos])
        if i < m and j < n: yield from go(i + 1, j + 1, pos + 1, a + [pos], b + [pos])
    yield from go(0, 0, 1, [], [])
def line_impossible(D, p, q):
    for a, b, end in interleavings(len(p) - 2, len(q) - 2):
        pts = list(zip((0,) + a + (end,), p)) + list(zip((0,) + b + (end,), q))
        rng = {}
        for x, f in pts:
            for i in bits(f):
                lo, hi = rng.get(i, (x, x)); rng[i] = min(lo, x), max(hi, x)
        ok = True
        for y in range(2 * end + 1):               # positions and gaps between them
            if sum(1 << i for i, (lo, hi) in rng.items() if 2 * lo <= y <= 2 * hi) not in D: ok = False; break
        if ok: return False
    return True
def check_obstruction(H, E, Om, X, rule, data, pair):
    D = faces(H, E); S = lambda w: straight(H, Om, w)
    if rule == 'cycle':
        w = W(data); n = len(w)
        return n >= 3 and all(f in H for f in w) and all(relation(H, Om, w[i - 1], w[i], w[(i + 1) % n]) for i in range(n))
    if rule == 'one corner':
        w = W(data); return len(w) > 2 and w[0] == w[-1] and S(w)
    if rule == 'line':
        p, q = W(data[0]), W(data[1])
        return p[0] == q[0] and p[-1] == q[-1] and p[0] != p[-1] and S(p) and S(q) and line_impossible(D, p, q)
    if rule == 'triangle':
        A, e1, B, e2, C, e3, s, t = data
        w = [W([A] + e1 + [B]), W([B] + e2 + [C]), W([C] + e3 + [A])]; s, t = W([s, t])
        return len({w[0][0], w[1][0], w[2][0]}) == 3 and all(map(S, w)) and s in D and t in D and s | t not in D \
            and separated_pairs(w[0][:-1] + w[1][:-1] + w[2][:-1], s, t)
    if rule == 'tetrahedron':
        (A, S_, U, V, u, w, x), walks = W(data[:7]), [W(z) for z in data[7:]]
        av, su, as_ = walks
        return len({A, S_, U, V}) == 4 and all(map(S, walks)) and (av[0], av[-1], su[0], su[-1], as_[0], as_[-1]) == (A, V, S_, U, A, S_) \
            and u in av[1:-1] and w in su[1:-1] and x in as_[1:-1] and (u & w) | (x & U & V) not in D and u & w and x & U & V
    if rule == 'descent':
        K, A, e1, B, e2, _, e3 = data; K, A, B = W([K, A, B]); e1, e2, e3 = W(e1), W(e2), W(e3)
        w = [[A] + e1 + [B], [B] + e2 + [K], [K] + e3 + [A]]
        r, s = [1 << i for i in bits(pair)]
        if len({K, A, B}) < 3 or not all(map(S, w)) or K in e1: return False
        if not any((K | 1 << v) not in D for v in bits(A & B)): return False
        if pair in X or [f for f in H if f & pair == pair] != [K] or pair in E: return False
        cyc = w[0] + e2 + [r] + e3, w[0] + e2 + [s] + e3      # Z is used for one of the two labels only
        return any(separated_pairs(c, r, s) for c in cyc)
    return False

# ---------------------------------------------------------------- polytopes
def rank(rows):
    rows = [list(r) for r in rows]; k = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(k, len(rows)) if rows[i][c]), None)
        if p is None: continue
        rows[k], rows[p] = rows[p], rows[k]
        for i in range(k + 1, len(rows)):
            if rows[i][c]:
                q = Fr(rows[i][c]) / rows[k][c]; rows[i] = [x - q * y for x, y in zip(rows[i], rows[k])]
        k += 1
    return k
def dim(P): return rank([[x - y for x, y in zip(p, P[0])] for p in P[1:]]) if len(P) > 1 else len(P) - 1
def normal(pts, d):
    """hyperplane (n, c) with n.x = c through d affinely independent points of R^d, else None"""
    M = [[x - y for x, y in zip(p, pts[0])] for p in pts[1:]]
    n = [(-1) ** j * det([[r[i] for i in range(d) if i != j] for r in M]) for j in range(d)]
    return (n, sum(a * b for a, b in zip(n, pts[0]))) if any(n) else None
def det(M):
    if not M: return 1
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j + 1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
val = lambda h, p: sum(a * b for a, b in zip(h[0], p)) - h[1]
def halfspaces(P, d):
    """facets n.x <= c of a d-dimensional polytope given by points"""
    out = []; done = set()
    for idx in combinations(range(len(P)), d):
        if any(set(idx) <= s for s in done): continue
        h = normal([P[i] for i in idx], d)
        if h is None: continue
        v = [val(h, p) for p in P]
        if max(v) > 0 and min(v) < 0: continue
        g = gcd(h[1], *h[0]) * (-1 if max(v) > 0 else 1); h = [a // g for a in h[0]], h[1] // g
        done.add(frozenset(i for i, x in enumerate(v) if x == 0)); out.append(h)
    return out
def polytope(P, d):
    """(vertices, facets) of the hull of P; vertices = {point: set of indices of tight facets}"""
    hs = halfspaces(P, d); V = {}
    for p in P:
        t = frozenset(i for i, h in enumerate(hs) if val(h, p) == 0)
        if t and rank([hs[i][0] for i in t]) == d: V[p] = t
    return V, hs
def cut(P, hs, h, d):
    """intersect the polytope (P, hs) with val(h, .) <= 0.  New vertices lie on edges, and p, q span an edge
    exactly when the constraints tight at both have rank d - 1."""
    v = {p: val(h, p) for p in P}; k = len(hs)
    if max(v.values()) < 0: return P, hs
    out = {p: P[p] | {k} if v[p] == 0 else P[p] for p in P if v[p] <= 0}
    pos = [p for p in P if v[p] > 0]
    for p in P:
        if v[p] < 0:
            for q in pos:
                t = P[p] & P[q]
                if len(t) >= d - 1 and rank([hs[i][0] for i in t]) == d - 1:
                    l = Fr(v[p]) / (v[p] - v[q])
                    out[tuple(a + l * (b - a) for a, b in zip(p, q))] = t | {k}
    return out, hs + [h]
def meet(As, d):
    """vertices of the intersection of polytopes (vertices, facets)"""
    P, hs = As[0]
    for _, H in As[1:]:
        for h in H:
            P, hs = cut(P, hs, h, d)
            if not P: return []
    return list(P)
def covered(A, sets, d):
    """is the polytope A contained in the union of the polytopes with facet lists in sets? (True is a proof)"""
    todo = [(A, sets)]
    while todo:
        (P, hs), sets = todo.pop()
        if not P: continue
        left = []; c = None; done = False
        for H in sets:
            k = None; out = False; inside = True
            for h in H:
                v = [val(h, p) for p in P]
                if max(v) > 0:
                    inside = False
                    if min(v) >= 0: out = True; break      # A meets this set only in its boundary
                    k = k or h
            if inside: done = True; break
            if not out: left.append(H); c = c or k
        if done: continue
        if c is None: return False
        for h in (c, ([-a for a in c[0]], -c[1])): todo.append((cut(P, hs, h, d), left))
    return True
def load_realization(d, V):
    """vertex lists, scaled to integer coordinates"""
    V = {int(v): [tuple(map(Fr, p)) for p in q] for v, q in V.items()}
    l = lcm(*(x.denominator for q in V.values() for p in q for x in p))
    return {v: [tuple(int(x * l) for x in p) for p in q] for v, q in V.items()}
def realizes(d, A, H, E, Om, X):
    """every word is a facet, a pair in two facets, an element of E or X, or a single vertex outside Om;
    every triangle region has nonempty interior"""
    D = faces(H, E); vs = sorted(A)
    if set(vs) != {i for f in H for i in bits(f)}: return False
    for r in range(2, 5):
        for c in combinations(vs, r):
            w = sum(1 << i for i in c)
            if w not in D and all(w & ~(1 << i) in D for i in c) and meet([A[i] for i in c], d): return False
    for f in H:
        P = meet([A[i] for i in bits(f)], d)
        if not P or dim(P) < d: return False
    for a, b in combinations(vs, 2):
        w = 1 << a | 1 << b; over = [f for f in H if f & w == w]
        if len(over) == 1 and w not in X:
            c = bits(over[0] & ~w)[0]
            if any(val(h, p) > 0 for p in meet([A[a], A[b]], d) for h in A[c][1]): return False
    return all(covered(A[v], [A[u][1] for u in vs if u != v], d) for v in Om)

def check_realization(job):
    (d, V), states, i = job; V = load_realization(d, V)
    if any(dim(V[v]) != d for v in V): return i, 'a set without interior'
    A = {v: polytope(V[v], d) for v in V}
    return i, next((s for s in states if not realizes(d, A, *s)), None)

# ---------------------------------------------------------------- main
def main():
    t0 = time.time()
    with open(os.path.join(here, 'realizations.txt')) as f: R = [ast.literal_eval(l) for l in f]
    cert = {}
    for l in open(os.path.join(here, 'states.txt')):
        c = ast.literal_eval(l); cert[canon(*c[1:5])] = c
    print(len(cert), 'certificates,', len(R), 'realizations', '%.0fs' % (time.time() - t0), flush=True)
    todo = {}; count = Counter(); seen = set(); usedR = set()
    def fail(m, c): sys.exit('FAIL %s: %r' % (m, c))
    def check_parts(c):
        _, H, E, Om, X, parts = c
        if sorted(f for p in parts for f in p[0]) != sorted(H): fail('parts', c)
        for p, q in combinations(parts, 2):
            a = b = 0
            for f in p[0]: a |= f
            for f in q[0]: b |= f
            if any((a & b) >> v & 1 for v in Om): fail('shared omitted vertex', c)
        for G, E2, drops, real in parts:
            G = list(G)
            if not set(E2) <= set(E): fail('edge', c)
            for v in drops:
                f = [g for g in G if g >> v & 1]
                if len(f) != 1 or not any(g != f[0] and g & f[0] == f[0] & ~(1 << v) for g in G): fail('drop', c)
                G.remove(f[0])
            al = 0
            for g in G: al |= g
            O = [v for v in Om if al >> v & 1]
            if not all(is_tree(link(G, v)) for v in O): fail('tree', c)
            if real is None:
                for v in O:
                    m = 63
                    for e in link(G, v): m &= e
                    if not m: fail('not complete', c)
                count['part: Lemma 7'] += 1; continue
            i, p = real; m = [sum(1 << p[j] for j in bits(w)) for w in range(64)]
            usedR.add(i)
            inv = {p[j]: j for j in range(6)}; back = lambda w: sum(1 << inv[j] for j in bits(w))
            key = i, tuple(sorted(map(back, G))), tuple(sorted(back(e) for e in E2 if e & ~al == 0)), tuple(sorted(inv[v] for v in O)), \
                tuple(sorted(back(x) for x in X if any(g & x == x for g in G)))
            todo.setdefault(key, c)
            count['part: explicit realization'] += 1
    def visit(H, E, Om, X):
        k = canon(H, E, Om, X)
        if k in seen: return
        seen.add(k); c = cert.get(k)
        if c is None: fail('no certificate', (H, E, Om, X))
        _, H, E, Om, X = c[:5]
        if c[0] == 'S': check_parts(c); count['constructed'] += 1; return
        if not check_obstruction(H, E, Om, X, *c[5:]): fail('obstruction', c)
        count[c[5]] += 1
        for v in Om: visit(H, E, [u for u in Om if u != v], X)
        if c[5] == 'descent': visit(H, E, Om, sorted(set(X) | {c[7]}))
        D = faces(H, E); al = 0
        for h in H: al |= h
        for a, b in combinations([v for v in bits(al) if v not in Om], 2):
            if (1 << a | 1 << b) not in D: visit(H, sorted(E + [1 << a | 1 << b]), Om, X)
    triples = [sum(1 << i for i in c) for c in combinations(range(6), 3)]
    level = {()}; total = 1; roots = 0
    while level:                                    # all 3-uniform hypergraphs on 6 vertices up to isomorphism
        new = set()
        for H in level:
            for t in triples:
                if t not in H: new.add(canonH(H + (t,))[0])
        level = new; total += len(level)
        for H in level:
            Om = [v for v in range(6) if is_tree(link(H, v))]
            if any(size(reduce(lambda a, b: a & b, link(H, v))) == 0 for v in Om):
                roots += 1; visit(list(H), [], Om, [])
        _canon.clear()
    print('hypergraphs up to isomorphism:', total, ' with a noncomplete omitted vertex:', roots)
    print('states visited:', len(seen), dict(count))
    print('combinatorial part done, %.0fs' % (time.time() - t0), flush=True)
    jobs = [(R[i], [k[1:] for k in todo if k[0] == i], i) for i in sorted(usedR)]
    jobs.sort(key=lambda j: -j[0][0] * 1000 - sum(map(len, j[0][1].values())))
    with Pool() as pool:
        for i, bad in pool.imap_unordered(check_realization, jobs):
            if bad: fail('realization %d' % i, bad)
    print('realizations used:', len(usedR), ' checks of (realization, state):', len(todo))
    print('ALL CHECKS PASSED', '%.0fs' % (time.time() - t0))
if __name__ == '__main__': main()
