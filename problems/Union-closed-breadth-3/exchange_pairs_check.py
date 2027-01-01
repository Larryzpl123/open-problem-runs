"""Checks the steps of exchange_pairs.md in one explicit family, and the example of breadth
more than 3 with no exchange pair. Python 3, standard library only."""
from itertools import combinations

NAMES = ["c1", "c2", "c3", "r1", "r2", "r3", "z"]
BIT = {name: 1 << k for k, name in enumerate(NAMES)}


def mk(*names):
    return sum(BIT[n] for n in names)


GENERATORS = [
    mk("r1", "r2", "c1"), mk("r1", "r2", "c2"),
    mk("r1", "r3", "c1"), mk("r1", "r3", "c3"),
    mk("r2", "r3", "c2"), mk("r2", "r3", "c3"),
    mk("z", "r1", "c1"), mk("z", "r1", "c2", "c3"),
    mk("z", "r2", "c2"), mk("z", "r2", "c1", "c3"),
    mk("z", "r3", "c3"), mk("z", "r3", "c1", "c2"),
]

F = set()
for g in GENERATORS:
    F |= {g | x for x in F} | {g}
NP = len(F)
POINTS = range(len(NAMES))


def independent(ms):
    for k, x in enumerate(ms):
        rest = 0
        for j, y in enumerate(ms):
            if j != k:
                rest |= y
        if not x & ~rest:
            return False
    return True


def meets_all(points):
    mask = sum(1 << p for p in points)
    return all(x & mask for x in F)


# Setting. Four independent members exist if and only if four independent generators exist.
assert not any(independent(q) for q in combinations(GENERATORS, 4))
assert meets_all((0, 1, 2))
assert not any(meets_all(q) for q in combinations(POINTS, 2))
assert not any(meets_all((i, p, q)) for i in range(3) for p, q in combinations(range(3, 7), 2))

# Step 1, property (P).
for w in F:
    for i in range(3):
        if w >> i & 1:
            assert any(not u >> i & 1 and not u & ~(w | 7) for u in F)

# Step 2, types. The subset S of {1,2,3} is stored as a bit mask.
T = {}
for x in F:
    T.setdefault(x >> 3, set()).add(x & 7)
PAIR = {"A": 3, "B": 5, "E": 6}
CLASS = {}
for X, t in T.items():
    if 7 in t:
        CLASS[X] = "O"
    else:
        found = [k for k, v in PAIR.items() if v in t]
        assert len(found) == 1
        CLASS[X] = found[0]
assert all(k in CLASS.values() for k in "ABEO")
bottoms = [Y for Y in T if not any(Z != Y and not Z & ~Y for Z in T)]
for X in T:
    if CLASS[X] != "O":
        v = PAIR[CLASS[X]]
        want = {1 << i for i in range(3) if v >> i & 1} | {v}
        below = [Y for Y in bottoms if not Y & ~X]
        assert below and all(T[Y] == want for Y in below)

# Step 4, common points r_1, r_2, r_3.
r = []
for i in range(3):
    common = -1
    for X, t in T.items():
        if 1 << i in t:
            common &= X
    assert common > 0
    r.append(common)
r = [next(p for p in range(4) if c >> p & 1) for c in r]
assert len(set(r)) == 3

# Step 5, term by term.
margins = [0, 0, 0]
total = 0
for X, t in T.items():
    s = sum(1 << i in t for i in range(3))
    contribution = 0
    for i in range(3):
        c = (1 << i in t) - (7 ^ 1 << i in t) - (7 in t)
        margins[i] += c
        contribution += c
    term = len(t) * (2 * sum(X >> p & 1 for p in r) - 3)
    assert term >= 3 * contribution
    if CLASS[X] == "O":
        assert term > 3 * contribution
    total += term
f = [sum(x >> (3 + p) & 1 for x in F) for p in r]
assert total == sum(2 * v - NP for v in f)
assert total > 3 * sum(margins)

print("nonempty members:", NP)
print("m1, m2, m3:", margins)
print("frequencies of r1, r2, r3:", f)

# The example with N' = 187: no exchange pair, m1, m2, m3 >= 0, four independent members.
# Bits 0 to 2 are C. Bit 3 + 3*r + j is the point number j of the block number r.
P = (1 << 12) - 8
BLOCK = [7 << 3 + 3 * k for k in range(3)]
gens = []
for k, pair in enumerate([(0, 1), (0, 2), (1, 2)]):
    q, w = [x for x in range(3) if x != k]
    traces = [P & ~BLOCK[k]]
    traces += [P & ~BLOCK[k] | 1 << 3 + 3 * k + j for j in range(3)]
    traces += [P & ~(1 << 3 + 3 * q + j) & ~(1 << 3 + 3 * w + l) for j in range(3) for l in range(3)]
    gens += [X | 1 << c for X in traces for c in pair]
F = set()
for g in gens:
    F |= {g | x for x in F} | {g}
assert meets_all((0, 1, 2))
assert not any(meets_all(q) for q in combinations(range(12), 2))
assert not any(meets_all((i, p, q)) for i in range(3) for p, q in combinations(range(3, 12), 2))
d = {S: sum(x & 7 == S for x in F) for S in range(1, 8)}
m = [d[1 << i] - d[7 ^ 1 << i] - d[7] for i in range(3)]
assert min(m) >= 0
assert any(independent(q) for q in combinations(gens, 4))
top = max(sum(x >> p & 1 for x in F) for p in range(12))
assert 2 * top > len(F)
print("second example:", len(F), "nonempty members, m1, m2, m3 =", m, "largest frequency", top)
print("all checks passed")
