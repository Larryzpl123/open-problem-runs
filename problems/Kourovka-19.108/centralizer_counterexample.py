#!/usr/bin/env python3
"""Checks, without GAP, that metabelian C2 fails in an explicit group P of order 3^8.
P = <g1..g8> is given by a power-commutator presentation: g_i^3 = POW[i], g_i^g_j = g_j^-1 g_i g_j = CONJ[i][j] (j < i).
C2 would say: chi(x) != 0 implies o(x)*chi(1) divides |C_P(x)|.   Standard library only; runs in seconds."""
from itertools import product
from collections import Counter
n, p = 8, 3
def V(*k):                       # exponent vector with ones (or given values) at 1-based places
    v = [0]*n
    for a in k:
        i, e = a if isinstance(a, tuple) else (a, 1)
        v[i-1] = e
    return tuple(v)
POW = [V(), V((5,2)), V(7), V((6,2)), V(8), V(), V(), V()]
CONJ = {(i, j): V(i+1) for i in range(n) for j in range(i)}          # commuting unless listed
def S(i, j, *k): CONJ[(i-1, j-1)] = V(*k)
S(2,1, 2,4); S(3,2, 3,5,7); S(4,1, 4,5); S(4,2, 4,7); S(4,3, 4,(6,2),8)
S(5,1, 5,6,(8,2)); S(5,3, 5,8); S(6,1, 6,(8,2)); S(7,2, 7,8)

def word(v): return [i for i in range(n) for _ in range(v[i])]
def times_word(v, w):            # collection from the left end of the stack
    v, stack = list(v), list(reversed(w))
    while stack:
        g = stack.pop()
        tail = [i for i in range(g+1, n) for _ in range(v[i])]
        for i in range(g+1, n): v[i] = 0
        rest = [k for i in tail for k in word(CONJ[(i, g)])]
        v[g] += 1
        if v[g] == p:
            v[g] = 0; rest = word(POW[g]) + rest
        stack.extend(reversed(rest))
    return tuple(v)

E = list(product(range(p), repeat=n)); idx = {v: k for k, v in enumerate(E)}
R = [[idx[times_word(v, [g])] for v in E] for g in range(n)]          # right multiplication by g_i
ident = list(range(len(E)))
def mul(a, b): return [b[k] for k in a]                              # first a, then b
def perm(v):
    r = ident
    for g in word(v): r = mul(r, R[g])
    return r
# The R_i are permutations satisfying all relations and act transitively, so the group has order exactly 3^8.
assert all(sorted(r) == ident for r in R)
for i in range(n):
    assert mul(mul(R[i], R[i]), R[i]) == perm(POW[i])
    for j in range(i): assert mul(R[i], R[j]) == mul(R[j], perm(CONJ[(i, j)]))
assert all(perm(E[k])[0] == k for k in range(0, len(E), 37))
def m(a, b): return times_word(a, word(b))
one = V()
def power(a, k):
    r = one
    for _ in range(k): r = m(r, a)
    return r
def order(a):
    k, r = 1, a
    while r != one: r = m(r, a); k += 1
    return k
def inv(a): return power(a, order(a)-1)
def conj(a, g): return m(m(inv(g), a), g)
print("|P| = 3^8 =", len(E))

gens = [V(i+1) for i in range(n)]
def closure(S0, normal=False):
    H, fr, S0 = {one}, [one], list(S0)
    while True:
        while fr:
            a = fr.pop()
            for s in S0:
                b = m(a, s)
                if b not in H: H.add(b); fr.append(b)
        new = [conj(s, g) for s in S0 for g in gens if conj(s, g) not in H] if normal else []
        if not new: return H
        S0 += new[:1]; fr = list(H)
D = closure([m(inv(m(b, a)), m(a, b)) for a in gens for b in gens if a != b], normal=True)
D = sorted(D)
Dgen = []; H = {one}
for d in D:
    if d not in H: Dgen.append(d); H = closure(Dgen)
assert H == set(D) and all(m(a, b) == m(b, a) for a in Dgen for b in Dgen)
print("|P'| =", len(D), "and P' is abelian: P is metabelian")

x = V(2, 6)
C = [g for g in E if m(g, x) == m(x, g)]
print("x = g2*g6, o(x) =", order(x), " |C_P(x)| =", len(C))

# A = {exponent of g1 and g3 zero}, index 9; lambda: A -> Z/9 (exponent of a primitive 9th root of unity)
A = [v for v in E if v[0] == 0 and v[2] == 0]; As = set(A)
W = [0, 0, 0, 2, 0, 3, 0, 0]
lam = {v: sum(a*b for a, b in zip(v, W)) % 9 for v in A}
Agen = [g for g in gens if g in As]
assert all(m(a, s) in As and lam[m(a, s)] == (lam[a]+lam[s]) % 9 for a in A for s in Agen)
assert all(conj(s, g) in As for s in Agen for g in gens)
T = [V((1, i), (3, j)) for i in range(3) for j in range(3)]
orb = {tuple(lam[conj(s, t)] for s in Agen) for t in T}
assert len(orb) == 9
print("lambda is a linear character of the normal subgroup A, |P:A| = 9, with 9 distinct conjugates: chi = lambda^P is irreducible of degree 9")
c = Counter(lam[conj(x, t)] for t in T)
a = [c[k] for k in range(9)]                                         # chi(x) = sum a_k zeta^k
red = [a[k]-a[6+k % 3] for k in range(6)]                            # zeta^6 = -1 - zeta^3
print("chi(x) = sum of a_k*zeta_9^k with a =", a, "; coordinates in the basis 1..zeta^5:", red)
assert any(red)
print("o(x)*chi(1) =", order(x)*9, "does not divide |C_P(x)| =", len(C), ":", len(C) % (order(x)*9) != 0)
