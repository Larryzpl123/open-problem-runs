"""Independent check of the four section bounds behind density 31079/560000 < 1/18.
Reads the certificates (boundary/sections/*.json of shenhuang343/frankl) only as data.
Usage: python3 recheck_18.py DIR   (DIR = boundary/sections of that repository)
Leaf: probabilities w on pairs (l,q), l<=q<2l. Bounds
  sum_j (z_j-z_{j-1}) A_j - sum_j e_j R(z_j),  R(z)=phi(z)-2z-G_m(z),
  A_j = E[(a + r_j(1 - c tau_j))/j - 2/max(j,l) - m b_j],  e_j = P(l<=j)/(j(j+1)),
  tau_j = 1_{j<=q} min(1,2-j/l),  b_j = min(1/q,(1/j-1/l)_+).
Also checks Lemma 1's inequality (3) for cubes up to 2^7, the sums and n = 7."""
import sys, json
from fractions import Fraction as Q
from bisect import bisect_left
from functools import lru_cache
BIG = 2048
f = [0]
for i in range(BIG + 1): f.append(f[-1] + bin(i).count("1"))
def psi(d, z):
    x = min(z, 1 - z)
    return min(2*x, 1 - x) if d == 0 else x + psi(d-1, 2*x)/2
def knots(d):
    n = 2**d
    return sorted({(i + t)/n for i in range(n) for t in (Q(0), Q(1,3), Q(1,2), Q(2,3), Q(1))})
SC = 10**13
up = lambda q: -((-q.numerator*SC)//q.denominator)
dn = lambda q: (q.numerator*SC)//q.denominator
SPEC = {"P": ("4/3",0,"1/3",0,".0275"), "Q": ("1/3",0,"1/3",0,".0092"),
 "U": (1,0,"1/3",0,".0185"), "B": (2,0,"1/3",0,".0755")}
def tailcap(a, start):
    """max over j>=start of (a-2+r_j)/j and 0; r_j<=log2 j beyond BIG, where the bound decreases."""
    m = max([Q(0)] + [(a - 2 + Q(2*f[j], j))/j for j in range(start, BIG+1)])
    return max(m, (a - 2 + 11)/BIG)          # log2(2048)=11
def tau(j, l, q): return min(Q(1), 2 - Q(j, l)) if j <= q else Q(0)
def bon(j, l, q): return min(Q(1, q), max(Q(0), Q(1, j) - Q(1, l)))
def leaf_bound(a, c, m, H, leaf, G, D, lo, hi):
    assert leaf[0] == 0 and len(leaf) % 3 == 1
    L = list(zip(leaf[1::3], leaf[2::3], leaf[3::3])); tot = sum(w for *_, w in L)
    assert L and all(1 <= l <= q < 2*l and w > 0 for l, q, w in L)
    top = max(q for l, q, _ in L)
    def A(j):
        r = Q(2*f[j], j)
        return sum(w*((a + r*(1 - c*tau(j, l, q)))/j - Q(2, max(j, l)) - m*bon(j, l, q)) for l, q, w in L)/tot
    M = max([tcap(a, max(H+1, top+1))] + [A(j) for j in range(H+1, top+1)])
    al = [None] + [up(A(j)) for j in range(1, H+1)] + [up(M)]
    e = [0] + [dn(Q(sum(w for l, _, w in L if l <= j), tot*j*(j+1))) for j in range(1, H+1)]
    # value = M h + sum_j (A_j-A_{j+1}) z_j - e_j D(z_j), M>=0; knots suffice
    cur = [0]*len(G)
    for j in range(1, H+1):
        g = al[j] - al[j+1]; best = None; new = [None]*len(G)
        for i in range(len(G)):
            if lo[j] <= i <= hi[j] and cur[i] is not None:
                v = cur[i] + g*G[i] - e[j]*D[i]
                if best is None or v > best: best = v
            new[i] = best
        cur = new
    return al[H+1]*G[-1] + cur[-1]
tcap = lru_cache(None)(tailcap)
def main(root):
    for name, sp in SPEC.items():
        head, rows = json.load(open(f"{root}/{name}.json"))
        a, low, end, fl, cap = map(Q, sp)
        assert tuple(map(Q, head)) == (a, low, end, fl, cap)
        leaves = 0; worst = Q(-1)
        for h, d, H, m, tree in rows:
            h = Q(h); assert low < h <= end; b = max(low, fl)
            K = knots(d)
            pts = [k for k in K if 0 < k <= 1-b] + [1-b]
            c = min([Q(1)] + [psi(d, z)/z for z in pts])
            G = [k for k in K if k < h] + [h]; Df = [psi(d, z) - 2*z - sum(2*max(Q(0), z - Q(1, 2**i)) for i in range(1, m+1)) for z in G]
            assert m in (1, 2) and d >= 2 and min(Df) >= 0   # d>=2: 1/4 is a knot
            den = 1
            from math import lcm
            for q in G + Df: den = lcm(den, q.denominator)
            Gi = [int(q*den) for q in G]; Di = [int(q*den) for q in Df]
            st = [(tree, [0]*(H+1), [len(G)-1]*(H+1))]
            while st:
                t, lo, hi = st.pop()
                if t[0] == 0:
                    v = Q(leaf_bound(a, c, m, H, t, Gi, Di, lo, hi), SC*den); leaves += 1
                    assert v < cap, (name, h, float(v)); worst = max(worst, v)
                else:
                    i, s, l, r = t; assert 1 <= i <= H and 0 <= s < len(G)
                    st.append((l, lo, [min(x, s) if k <= i else x for k, x in enumerate(hi)]))
                    st.append((r, [max(x, s) if k >= i else x for k, x in enumerate(lo)], hi))
            low = h
        assert low == end
        print(name, "leaves", leaves, "max", round(float(worst), 9), "<", float(cap), flush=True)
    P, Qq, U, B = (Q(SPEC[k][4]) for k in "PQUB")
    tot = P/2 + Qq/4 + U/8 + B/16 + Q(1,24)
    assert tot == Q(7,6)*Q(31079,560000) and Q(31079,560000) < Q(1,18)
    assert all(n + sum((s-4)*(2**(n-s) % 3) for s in range(5, n-1)) > 16 for n in range(9, 17))
    assert 7 + 1 < tot*128 and 8 + 128*P + 64*Qq + 4 < tot*256
    print("sum", tot, "corrections n>=8 ok")
def lemma1():
    for dd in range(1, 8):
        N = 2**(dd-1)
        def g(m, NN, k): return sum(2*max(Q(0), k - Q(NN, 2**i)) for i in range(1, m+1))
        for a in range(N+1):
            for b in range(a+1):
                Del = f[a+b] - f[a] - f[b] - b; assert Del >= 0
                for m in range(1, dd+2):
                    assert min(g(m, N, a), g(m-1, N, a) + b) + g(m, N, b) <= g(m, 2*N, a+b) + 2*Del
    print("Lemma 1 induction step ok up to dimension 7")
def seven():
    P = [6*k - 2*f[k] for k in range(65)]; cnt = 0
    def lists(last, room):
        yield ()
        for j in range(last, room+1):
            for r in lists(j, room-j): yield (j,) + r
    for r in lists(1, 20):
        parts = (1,) + r; k = sum(parts); cnt += 1
        c = min([Q(1)] + [Q(P[u], u) for u in range(1, 65-k)]); good = False
        for l in range(1, 8):
            for q in {l, 2*l-1}:
                for m in (1, 2):
                    v = Q(0); z = 0
                    Pm = lambda u: P[u] - 2*(m-1)*max(0, u-16)
                    for j in parts:
                        v += (1 - c*tau(j, l, q))*Q(2*f[j], j) - m*j*bon(j, l, q) - Q(Pm(z+j) - Pm(z), max(j, l)); z += j
                    if 2*(v//2) + Q(4*len(parts), 3) <= 0: good = True; break
                if good: break
            if good: break
        assert good, parts
    print("n = 7 first section:", cnt, "lists ok")
lemma1(); seven()
main(sys.argv[1])
