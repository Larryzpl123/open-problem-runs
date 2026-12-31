"""For small finite rings: list all subrings (1 not required), and test 2*#{T >= a} <= #subrings for the join-irreducible a
picked by the proof in README.md (Theorem 2, rings): over every maximal ideal N, a (and b) as in the proof, plus injectivity of T -> T & m."""
from itertools import product
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_criterion import test
def ring(els, add, mul):
    ix = {e: i for i, e in enumerate(els)}
    return [[ix[add(a, b)] for b in els] for a in els], [[ix[mul(a, b)] for b in els] for a in els]
def mats(n, q, pattern=None, addq=None, mulq=None):
    addq = addq or (lambda a, b: (a+b) % q); mulq = mulq or (lambda a, b: a*b % q)
    pos = [(i, j) for i in range(n) for j in range(n) if pattern is None or (i, j) in pattern]; k = {p: t for t, p in enumerate(pos)}
    def mul(A, B):
        r = []
        for i, j in pos:
            s = 0
            for l in range(n):
                if (i, l) in k and (l, j) in k: s = addq(s, mulq(A[k[i, l]], B[k[l, j]]))
            r.append(s)
        return tuple(r)
    return ring(list(product(range(q), repeat=len(pos))), lambda A, B: tuple(map(addq, A, B)), mul)
def polyfield(p, f):                                    # F_p[t]/(f), f monic, low coefficients first without the leading 1
    d = len(f)
    def mul(a, b):
        c = [0]*(2*d-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): c[i+j] += x*y
        for i in range(2*d-2, d-1, -1):
            for j in range(d): c[i-d+j] -= c[i]*f[j]
        return tuple(x % p for x in c[:d])
    return ring(list(product(range(p), repeat=d)), lambda a, b: tuple((x+y) % p for x, y in zip(a, b)), mul)
def prod(R, S):
    (A, M), (B, K) = R, S; E = list(product(range(len(A)), range(len(B))))
    return ring(E, lambda x, y: (A[x[0]][y[0]], B[x[1]][y[1]]), lambda x, y: (M[x[0]][y[0]], K[x[1]][y[1]]))
def analyse(name, R):
    A, M = R; n = len(A); zero = next(z for z in range(n) if A[z][z] == z)
    def close(gen, ideal=False):
        S = {zero}; basis = []; todo = list(gen)
        while todo:
            g = todo.pop()
            if g in S: continue
            basis.append(g); mult = [zero]; x = g
            while x not in S: mult.append(x); x = A[x][g]
            S = {A[s][t] for s in S for t in mult}
            for b in (range(n) if ideal else basis): todo += [M[g][b], M[b][g]]
        return frozenset(S)
    one = {close([x]) for x in range(n)}
    L = {frozenset([zero])}; st = list(L)
    while st:
        T = st.pop()
        for U in one:
            if not U <= T:
                V = close(T | U)
                if V not in L: L.add(V); st.append(V)
    JI = []
    for a in one:
        if len(a) == 1: continue
        P = [T for T in L if T < a]; top = max(P, key=len)
        if all(T <= top for T in P): JI.append(a)
    up = {a: [T for T in L if a <= T] for a in JI}
    ideals = {frozenset([zero])}; st = list(ideals); pi = {close([x], True) for x in range(n)}
    while st:
        T = st.pop()
        for U in pi:
            V = close(T | U, True)
            if V not in ideals: ideals.add(V); st.append(V)
    full = frozenset(range(n)); proper = [I for I in ideals if I != full]; mx = [I for I in proper if not any(I < K for K in proper)]
    tested = 0
    for N in mx:
        comm = all(A[M[a][b]][x] in N for a in range(n) for b in range(n) for x in [next(z for z in range(n) if A[M[b][a]][z] == zero)])
        found = False
        if comm:                                       # quotient of prime order or a field: one a, and m from the proof
            ms = [m for m in L if N <= m and m != full]
            for m in ms:
                for a in JI:
                    if not a <= m and len({T & m for T in up[a]}) == len(up[a]):
                        found = True; tested += 1; assert 2*len(up[a]) <= len(L)
        else:
            for a in JI:
                for b in JI:
                    if not a <= N and not b <= N and {A[s][t] for s in close(a | b) for t in N} == full:
                        found = True; tested += 1; C = [T for T in up[a] if b <= T]
                        assert len({T & N for T in C}) == len(C) and 2*min(len(up[a]), len(up[b])) <= len(L)
        assert found, (name, len(N))
    one_ = [e for e in range(n) if all(M[e][x] == x == M[x][e] for x in range(n))]
    unital = [sum(1 << t for t in T) for T in L if one_ and one_[0] in T]
    if len(unital) > 1:
        r = test(unital); assert r[0] and r[1], name; print(f"  {name}: {len(unital)} subrings containing 1, Frankl and a good triple confirmed")
    print(f"{name}: order {n}, subrings {len(L)}, maximal ideals {len(mx)}, choices tested {tested}, least share {min(map(len, up.values()))}/{len(L)}"); sys.stdout.flush()
F2, F4 = mats(1, 2), polyfield(2, (1, 1))
Z = lambda k: mats(1, k)
analyse("Z/12", Z(12)); analyse("F4", F4); analyse("F64", polyfield(2, (1, 1, 0, 0, 0, 0))); analyse("F2^4", prod(prod(F2, F2), prod(F2, F2)))
analyse("F2[t]/t^4", polyfield(2, (0, 0, 0, 0))); analyse("Z4 x F4", prod(Z(4), F4)); analyse("F4 x F4", prod(F4, F4))
analyse("upper triangular 2x2 over F2", mats(2, 2, {(0,0),(0,1),(1,1)})); analyse("upper triangular 2x2 over Z4", mats(2, 4, {(0,0),(0,1),(1,1)}))
analyse("strictly upper 3x3 over F3", mats(3, 3, {(0,1),(0,2),(1,2)})); analyse("M2(F2)", mats(2, 2)); analyse("M2(F2) x F2", prod(mats(2, 2), F2)); analyse("M2(F3)", mats(2, 3))
