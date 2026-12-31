"""Checks the certificates for five minimal members. Standard library and numpy only.
Usage: python3 verify.py certificates.json.gz
It lists all patterns itself, recomputes every bound from the rules in proof.md, and uses integers throughout."""
import sys, gzip, json, itertools
from fractions import Fraction
from math import lcm
import numpy as np

K, FULL = 5, 31


def patterns():
    """All patterns up to renumbering: no V_i inside V_j, no two points hitting every V_j,
    and among any four V_j one lies in the union of the other three."""
    perms = [[sum(1 << p[i] for i in range(K) if a >> i & 1) for a in range(32)] for p in itertools.permutations(range(K))]
    quads = [sum(1 << i for i in q) for q in itertools.combinations(range(K), 4)]

    def allowed(s):  # both conditions survive the removal of atoms, so a search by adding atoms is complete
        if any(a | b == FULL for a in s for b in s):
            return False
        for q in quads:
            private = 0
            for a in s:
                if bin(a & q).count("1") == 1:
                    private |= a & q
            if private == q:
                return False
        return True

    found, level = set(), {()}
    while level:
        new = set()
        for s in level:
            for a in range(1, 32):
                if a not in s and allowed(s + (a,)):
                    new.add(min(tuple(sorted(p[b] for b in s + (a,))) for p in perms))
        for s in new:
            if all(any(a >> i & 1 and not a >> j & 1 for a in s) for i, j in itertools.permutations(range(K), 2)):
                found.add(s)
        level = new
    return found


def check(cert):
    """Returns None if the certificate proves the claim for its pattern, otherwise the reason why not."""
    A = cert["pattern"]
    n = len(A)
    if len(cert["nodes"]) != 1 or cert["nodes"][0]["atoms"] != A:
        return "unexpected format"
    lp = cert["nodes"][0]["lp"]
    pw = 3 ** np.arange(n)
    S = np.arange(3 ** n)[:, None] // pw % 3                      # states: 0 misses the atom, 1 partial, 2 contains it
    V = [[i for i in range(n) if A[i] >> j & 1] for j in range(K)]
    out = ~np.any([(S[:, v] == 2).all(1) for v in V], axis=0)     # not a member: contains no V_j
    member = ~out
    # excluded: certainly irredundant together with three of the V_j
    for t in itertools.combinations(range(K), 3):
        bad = np.any([S[:, i] > 0 for i in range(n) if not any(A[i] >> j & 1 for j in t)] or [np.zeros(3 ** n, bool)], axis=0)
        for j in t:
            own = [i for i in range(n) if [k for k in t if A[i] >> k & 1] == [j]]
            bad &= np.any([S[:, i] < 2 for i in own] or [np.zeros(3 ** n, bool)], axis=0)
        out |= bad
    unions = {tuple(sorted({i for j in c for i in V[j]})) for r in range(1, K + 1) for c in itertools.combinations(range(K), r)}
    for _ in range(K + 1):                                        # X is impossible if some X | U is
        for u in unions:
            u = list(u)
            out |= out[np.arange(3 ** n) + ((2 - S[:, u]) * pw[u]).sum(1)] & member
    live = ~out
    top = 3 ** n - 1
    if not live[top]:
        return "union of all V_j excluded"
    masses = [Fraction(o["p"]) for o in lp["options"]]
    amounts = [Fraction(p[3]) for p in lp["payments"]]
    if sum(masses) != 3 or min(masses + amounts) < 0:
        return "masses"
    den = 6 * lcm(*[f.denominator for f in masses + amounts])     # every quantity below is an integer multiple of 1/den
    value = np.full(3 ** n, -3 * den, dtype=object)
    vs = ["".join("F" if i in v else "0" for i in range(n)) for v in V]
    for o, m in zip(lp["options"], masses):
        h = o["h"]
        common = FULL
        for i in h:
            common &= A[i]
        meets, full = (S[:, h] > 0).any(1), (S[:, h] == 2).all(1)
        if not h:
            return "empty h"
        if o["rule"] == 1:
            six = np.where(meets, 2, 0)
        elif o["rule"] == 2:
            y = V[vs.index(o["y"])]
            if set(y) & set(h) or o["a"] not in y:
                return "rule 2"
            six = np.where(meets & (S[:, o["a"]] == 0), 3, 0)
        elif o["rule"] == 3:
            y, z, a, b = V[vs.index(o["y"])], V[vs.index(o["z"])], o["a"], o["b"]
            if (set(y) | set(z)) & set(h) or a not in y or a in z or b not in z or b in y:
                return "rule 3"
            six = np.where(meets & (S[:, a] == 0) & (S[:, b] == 0), 6, 0)
        else:
            return "unknown rule"
        value += 2 * int(m * den / 6) * np.where(full, 6, six).astype(object)
    for (c, receiver, payer, _), m in zip(lp["payments"], amounts):
        u = sorted({i for j in c for i in V[j]})
        x = np.array(["0pF".index(q) for q in receiver])
        if (x[u] == 1).any() or (x[u] == 2).all():
            return "payment"
        y = x.copy()
        y[u] = 2
        if "".join("0pF"[q] for q in y) != payer:
            return "payer"
        value[int(x @ pw)] += int(m * den)
        value[int(y @ pw)] -= int(m * den)
    if (value[live] < 0).any():
        return "negative value"
    return None if value[top] > 0 else "no surplus"


if __name__ == "__main__":
    certs = json.load(gzip.open(sys.argv[1]))
    pats = patterns()
    print("patterns:", len(pats), " of these with every point in at most two of the five sets:", sum(all(bin(a).count("1") <= 2 for a in p) for p in pats))
    have = {tuple(c["pattern"]) for c in certs}
    print("certificates:", len(certs), " all patterns covered:", have == pats)
    bad = [(c["pattern"], r) for c in certs if (r := check(c))]
    print("certificates that fail:", len(bad), bad[:5])
    sys.exit(bool(bad) or have != pats)
