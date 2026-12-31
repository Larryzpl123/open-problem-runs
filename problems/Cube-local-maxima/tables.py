#!/usr/bin/env python3
"""Exact small values.
  python3 tables.py max  n d      largest number of strict local maxima of a degree-d polynomial on {0,1}^n
  python3 tables.py ext  n d      largest number of strict local maxima plus strict local minima
  python3 tables.py flip n d k    largest number of points that beat every other point within Hamming distance k
  python3 tables.py all           all values quoted in the notes
Method: a SAT solver proposes a set S; a linear program decides whether some polynomial realises it.
Every realisable S is confirmed with integer coefficients. Every refusal is confirmed by an exact rational
Farkas vector supported on a small core; all images of the core under the symmetries of the cube are excluded.
The final 'no larger set' answer is an UNSAT result of CaDiCaL."""
import sys, itertools, random, time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def nullvec(A):
    k, p = A.shape
    M = [[Fraction(int(A[i, j])) for i in range(k)] for j in range(p)]
    piv, r = [], 0
    for c in range(k):
        if r == p: break
        q = next((i for i in range(r, p) if M[i][c] != 0), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]
        d = M[r][c]; M[r] = [v / d for v in M[r]]
        for i in range(p):
            if i != r and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(k) if c not in piv]
    if len(free) != 1: return None
    y = [Fraction(0)] * k; y[free[0]] = Fraction(1)
    for i, c in enumerate(piv): y[c] = -M[i][free[0]]
    return y

def run(mode, n, d, k=1, log=False):
    N = 1 << n; ext = mode == 'ext'
    FL = [sum(1 << i for i in c) for s in range(1, k + 1) for c in itertools.combinations(range(n), s)]
    mons = [S for S in range(N) if 1 <= bin(S).count('1') <= d]
    chi = np.array([[1 - 2 * (bin(S & x).count('1') & 1) for S in mons] for x in range(N)], dtype=int)
    V = 2 * N if ext else N
    R = [(1 if v < N else -1) * np.array([chi[v % N] - chi[(v % N) ^ m] for m in FL]) for v in range(V)]
    def core(S):
        """None if S is realisable, else a refuted subset; both answers are checked exactly."""
        A = np.vstack([R[v] for v in S]); own = [v for v in S for _ in FL]
        q = linprog(np.zeros(A.shape[1]), A_ub=-A, b_ub=-np.ones(len(A)), bounds=(None, None), method='highs')
        if q.status == 0:
            for scale in (24, 5040, 10 ** 6, 10 ** 9):
                c = [int(round(v * scale)) for v in q.x]
                if all(sum(int(a) * b for a, b in zip(row, c)) > 0 for row in A): return None
            raise RuntimeError('rounding failed')
        for _ in range(50):
            f = linprog(np.random.random(len(A)), A_eq=np.vstack([A.T, np.ones(len(A))]),
                        b_eq=np.r_[np.zeros(A.shape[1]), 1], bounds=(0, None), method='highs-ds')
            if f.status != 0: raise RuntimeError('LP status %d' % f.status)
            sup = np.nonzero(f.x > 1e-9)[0]; y = nullvec(A[sup])
            if y is not None and all(v > 0 for v in y): return sorted({own[i] for i in sup})
        raise RuntimeError('no exact certificate')
    def shrink(C):
        i = 0
        while i < len(C):
            D = C[:i] + C[i + 1:]
            K = core(D) if D else None
            if K is None: i += 1
            else: C = [c for c in C if c in K]
        return C
    PM = np.array([[sum(((x >> i) & 1) << p[i] for i in range(n)) for x in range(N)]
                   for p in itertools.permutations(range(n))])
    def orbit(C):
        X = np.array([c % N for c in C]); sg = np.array([c // N for c in C]); P = PM[:, X]; out = set()
        for a in range(N):
            out.update(map(tuple, np.sort((P ^ a) + N * sg, axis=1).tolist()))
            if ext: out.update(map(tuple, np.sort((P ^ a) + N * (1 - sg), axis=1).tolist()))
        return out
    sat = Cadical153(); seen = set(); ncore = 0
    for x in range(N):
        for m in FL:
            y = x ^ m
            if x < y:
                sat.add_clause([-(x + 1), -(y + 1)])
                if ext: sat.add_clause([-(x + N + 1), -(y + N + 1)])
        if ext: sat.add_clause([-(x + 1), -(x + N + 1)])
    sat.add_clause([1]); top = V; best = None; target = 1
    def atleast(t, top):
        c = CardEnc.atleast(lits=list(range(1, V + 1)), bound=t, top_id=top, encoding=EncType.seqcounter)
        for cl in c.clauses: sat.add_clause(cl)
        return max(top, c.nv)
    top = atleast(target, top)
    while sat.solve():
        m = sat.get_model(); S = [v for v in range(V) if m[v] > 0]; C = core(S)
        if C is None:
            best = S; target = len(S) + 1
            if target > V: break
            top = atleast(target, top); continue
        ncore += 1
        for c in orbit(shrink(C)) - seen: seen.add(c); sat.add_clause([-(v + 1) for v in c])
    return target - 1, best, ncore

if __name__ == '__main__':
    np.random.seed(0)
    if sys.argv[1] == 'all':
        jobs = [('max', n, d) for n in range(1, 7) for d in range(1, n + 1)]
        jobs += [('ext', n, d) for n in range(1, 6) for d in range(1, n + 1)]
        jobs += [('flip', n, 2, k) for k in (2, 3, 4) for n in range(k, 7)]
    else: jobs = [(sys.argv[1],) + tuple(map(int, sys.argv[2:]))]
    for j in jobs:
        t = time.time(); v, S, c = run(*j)
        print(*j, '=', v, '| refuted cores', c, '| %.1fs |' % (time.time() - t), S if len(S) <= 40 else '', flush=True)
