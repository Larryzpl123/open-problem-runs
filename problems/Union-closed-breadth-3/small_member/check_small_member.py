"""Exact check of the finite lemmas behind Theorem 8 and Proposition 9 (small_transversal_member.md).

Standard library only. For k points, a "trace family" is a family A of nonempty subsets
of {0,...,k-1} that is closed under union and contains the full set. Subsets are bitmasks.

1. Proposition 9 (no breadth bound): for k <= 4 every trace family has average size >= k/2,
   and for k <= 3 strictly more.
2. Theorem 8 (breadth <= 3): for k = 4 and 5 every trace family of breadth <= 3 lies in one of
   the maximal ones listed in weights.json, and for each maximal family T the stored integer
   weights w satisfy  2 * sum_{S in A} w(S) > |A| * sum(w)  for every trace family A inside T.
3. The family of size 49 in small_transversal_member.md: its 5-point minimal member meets every
   member and contains no point of frequency >= N/2.

Usage: python3 check_small_member.py weights.json      (about 7 minutes in all)
"""
import itertools, json, sys
from fractions import Fraction


def close_add(A, g):
    S = set(A)
    S.add(g)
    for s in A:
        S.add(s | g)
    return frozenset(S)


def has_four_irredundant_with(B, new):
    """True if some four members of B, one of them in `new`, each have a private point."""
    L = list(B)
    for x in new:
        others = [y for y in L if y != x]
        for t in itertools.combinations(others, 3):
            q = (x,) + t
            if all(q[i] & ~(q[(i + 1) % 4] | q[(i + 2) % 4] | q[(i + 3) % 4]) for i in range(4)):
                return True
    return False


def enumerate_trace_families(k, breadth3):
    """All trace families on k points (of breadth <= 3 if breadth3).
    Complete: every family is reached from {full} by adding its members one at a time; every
    intermediate family is a subfamily of it, so it has breadth <= 3 as well (breadth is monotone),
    and from every family reached all proper nonempty subsets are tried."""
    full = (1 << k) - 1
    start = frozenset([full])
    seen = {start}
    stack = [start]
    while stack:
        A = stack.pop()
        for g in range(1, full):
            if g in A:
                continue
            B = close_add(A, g)
            if B in seen:
                continue
            if breadth3 and has_four_irredundant_with(B, B - A):
                continue
            seen.add(B)
            stack.append(B)
    return seen


def popcount(x):
    return bin(x).count("1")


def check_prop9():
    for k in range(1, 5):
        fams = enumerate_trace_families(k, breadth3=False)
        worst = min(Fraction(sum(popcount(s) for s in A), len(A)) for A in fams)
        strict = worst > Fraction(k, 2)
        ok = worst >= Fraction(k, 2) and (strict or k == 4)
        print(f"k={k}: {len(fams)} trace families, least average size {worst} (k/2 = {Fraction(k, 2)})", "OK" if ok else "FAIL")
        if not ok:
            return False
    return True


def check_thm8(weights):
    allok = True
    for k in (4, 5):
        full = (1 << k) - 1
        fams = enumerate_trace_families(k, breadth3=True)
        maxi = [A for A in fams if not any(close_add(A, g) in fams for g in range(1, full) if g not in A)]
        stored = {frozenset(e["family"]): e["weights"] for e in weights[str(k)]}
        if set(stored) != set(maxi):
            print(f"k={k}: stored maximal families do not match the enumeration  FAIL")
            return False
        enc = lambda A: sum(1 << (s - 1) for s in A)
        data = [(enc(A), [sum(1 for s in A if s >> p & 1) for p in range(k)], len(A)) for A in fams]
        least = None
        for T, w in stored.items():
            if min(w) < 0 or sum(w) <= 0:
                print("negative or zero weights  FAIL")
                return False
            tm = enc(T)
            tot = sum(w)
            for m, cnt, size in data:
                if m & ~tm:
                    continue
                lhs = 2 * sum(w[p] * cnt[p] for p in range(k))
                rhs = size * tot
                if lhs <= rhs:
                    print(f"k={k}: weights fail on a subfamily  FAIL")
                    return False
                s = Fraction(lhs - rhs, 2 * size * tot)
                least = s if least is None or s < least else least
        print(f"k={k}: {len(fams)} trace families of breadth <= 3, {len(maxi)} maximal; "
              f"all strict, least normalized slack {least}  OK")
    return allok


def check_example():
    gens = [[1, 7], [3, 7], [1, 7, 8], [2, 6, 8], [3, 7, 8], [4, 6, 8], [5, 6, 8], [1, 6, 7, 8],
            [2, 6, 7, 8], [3, 6, 7, 8], [4, 6, 7, 8], [5, 6, 7, 8], [1, 2, 3, 4, 5]]
    G = [sum(1 << (i - 1) for i in g) for g in gens]
    F = {0}
    for g in G:
        F |= {g | X for X in F}
    M = 0b11111
    mem = [X for X in F if X]
    N = len(F)
    minimal = not any(X != M and X & M == X for X in mem)
    meets = all(X & M for X in mem)
    freq = [sum(1 for X in F if X >> i & 1) for i in range(8)]
    ok = minimal and meets and all(2 * freq[i] < N for i in range(5))
    print(f"example: N={N}, frequencies of points 1..8 = {freq}, M minimal {minimal}, meets every member {meets}",
          "OK" if ok else "FAIL")
    return ok


if __name__ == "__main__":
    weights = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "weights.json"))
    ok = check_prop9() and check_example() and check_thm8(weights)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)
