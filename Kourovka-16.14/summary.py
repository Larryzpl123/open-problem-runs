# Usage: python3 summary.py s_all.txt t_all.txt
# Requires the two methods to agree on every group, then tabulates the result.
import sys
from collections import Counter, defaultdict
def load(p):
    d = {}
    for l in open(p):
        o, i, *r = map(int, l.split()); assert (o, i) not in d; d[o, i] = tuple(r)
    return d
s, t = load(sys.argv[1]), load(sys.argv[2])
known = {2: 1, 4: 2, 8: 5, 16: 14, 32: 51, 64: 267, 128: 2328, 256: 56092}
assert set(s) == set(t) == {(o, i) for o, k in known.items() for i in range(1, k + 1)}
diff = [k for k in s if s[k] != t[k]]
print("groups", len(s), "disagreements between methods", len(diff)); assert not diff
print("order  groups  hypothesis  counterexamples  d=2z")
for o, k in known.items():
    h = [(i, *s[o, i][1:]) for i in range(1, k + 1) if s[o, i][0]]
    print(f"{o:5} {k:7} {len(h):11} {sum(d > 2*z for _, d, z in h):16} {sum(d == 2*z for _, d, z in h):5}")
h = {k: v[1:] for k, v in s.items() if v[0]}
print("total satisfying hypothesis", len(h), "counterexamples", sum(d > 2*z for d, z in h.values()))
print("(z, d): count", dict(sorted(Counter((z, d) for d, z in h.values()).items())))
print("control: groups with d > 2z when the hypothesis is dropped:", sum(d > 2*z for y, d, z in s.values() if not y))
eq = defaultdict(list)
for (o, i), (d, z) in h.items():
    if d == 2*z: eq[o].append(i)
print("equality, orders <= 64:", {o: eq[o] for o in sorted(eq) if o <= 64})
