"""Exact check of the certificates behind Theorem 11 (two_disjoint_triangle.md). Standard library only.

The parts of the ground set are P1 P2 P3 Q1 Q2 Q3, those of A, B, C that are nonempty, and R.
The state of a member has one digit for each part:
  0 disjoint from it, 1 partly contained, 2 contains it (for R: 1 = meets it);
  for A, when A carries weight: 3 = contains a, not b;  4 = contains b, not a;  5 = contains a and b, not all.
certificates.json has one tree for each of the 8 choices of nonempty parts among A, B, C.
  Leaf: {"weights": [...]}, integer weights on the six parts P, Q (and on A).
  Node: {"together": [s1, ...], "absent": [T1, ..., Tr, T']}. Either some s_i does not occur in the
  family (subtree T_i), or all of them occur, and then no state that is incompatible with them (subtree T').

Usage: python3 check_triangle.py certificates.json
"""
import itertools, json, sys
from collections import deque


def private(s, others):
    """A member in state s certainly has a point in this part that members in the states `others` lack."""
    if s == 0:
        return False
    if not any(others):
        return True
    if s in (2, 3, 5) and all(x in (0, 4) for x in others):
        return True                         # the point a
    if s in (2, 4, 5) and all(x in (0, 3) for x in others):
        return True                         # the point b
    nonzero = [x for x in others if x]
    return s == 2 and len(nonzero) == 1 and nonzero[0] != 2


def irredundant(q):
    """Four members in these states certainly have a private point each (R is the last part)."""
    n = len(q[0])
    for k in range(4):
        rest = [q[m] for m in range(4) if m != k]
        if not any(private(q[k][i], [r[i] for r in rest]) for i in range(n - 1)):
            if q[k][n - 1] == 0 or any(r[n - 1] for r in rest):
                return False
    return True


def feasible(balance, keep, arcs, n):
    """Integer maximum flow: can the members with positive balance pay all negative ones?"""
    need = -sum(balance[i] for i in keep if balance[i] < 0)
    if need == 0:
        return True
    s, t = n, n + 1
    g = [[] for _ in range(n + 2)]

    def add(u, v, c):
        g[u].append([v, c, len(g[v])])
        g[v].append([u, 0, len(g[u]) - 1])
    for i in keep:
        if balance[i] > 0:
            add(s, i, balance[i])
        elif balance[i] < 0:
            add(i, t, -balance[i])
    for z, y in arcs:
        if z in keep and y in keep:
            add(z, y, need)
    flow = 0
    while True:
        level = [-1] * (n + 2)
        level[s] = 0
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v, c, _ in g[u]:
                if c and level[v] < 0:
                    level[v] = level[u] + 1
                    queue.append(v)
        if level[t] < 0:
            return flow == need
        pos = [0] * (n + 2)

        def push(u, f):
            if u == t:
                return f
            while pos[u] < len(g[u]):
                e = g[u][pos[u]]
                if e[1] and level[e[0]] == level[u] + 1:
                    d = push(e[0], min(f, e[1]))
                    if d:
                        e[1] -= d
                        g[e[0]][e[2]][1] += d
                        return d
                pos[u] += 1
            return 0
        while True:
            d = push(s, need)
            if not d:
                break
            flow += d


def check(parts, tree):
    names = ["P1", "P2", "P3", "Q1", "Q2", "Q3"] + [c for c in "ABC" if c in parts] + ["R"]
    n = len(names)
    split_a = "A" in parts and "C" not in parts       # then A has the points a, b

    def member(*at):
        return tuple(2 if x in at else 0 for x in names)
    gens = [member("P1", "P2", "P3"), member("Q1", "Q2", "Q3"), member("P1", "Q1", "A"),
            member("P2", "Q2", "A", "B"), member("P3", "Q3", "A", "B", "C")]
    digits = [(0, 1) if x == "R" else (0, 2, 3, 4, 5) if x == "A" and split_a else (0, 1, 2) for x in names]
    states = [s for s in itertools.product(*digits)
              if any(s[:6]) and not any(irredundant((s,) + t) for t in itertools.combinations(gens, 3))]
    index = {s: i for i, s in enumerate(states)}
    unions = {tuple(max(x) for x in zip(*c)) for r in range(1, 6) for c in itertools.combinations(gens, r)}
    arcs = set()                                       # (Z, Y) with Y ∪ U = Z
    for y in states:
        for u in unions:
            if all(y[i] in (0, 2) for i in range(n) if u[i]):
                z = tuple(2 if u[i] else y[i] for i in range(n))
                if z != y:
                    arcs.add((index[z], index[y]))
    arcs = sorted(arcs)
    below = {}
    for z, y in arcs:
        below.setdefault(z, []).append(y)
    top = index[tuple(max(x) for x in zip(*gens))]
    weighted = 7 if split_a else 6
    twice = [0, 1, 2, 1, 1, 2]                         # twice the guaranteed share of the weight of a part
    leaves = 0

    def close(keep, gone):
        """Remove `gone`; if Y ∪ U does not occur, neither does Y."""
        keep = set(keep)
        todo = [x for x in gone if x in keep]
        while todo:
            x = todo.pop()
            if x in keep:
                keep.discard(x)
                todo += [y for y in below.get(x, ()) if y in keep]
        return keep

    stack = [(tree, set(range(len(states))))]
    while stack:
        node, keep = stack.pop()
        if "weights" in node:
            w = node["weights"]
            w = w[:weighted]
            if len(w) != weighted or min(w) < 0 or sum(w) == 0 or top not in keep:
                return None
            total = sum(w)
            balance = [sum(twice[s[i]] * w[i] for i in range(weighted)) - total for s in states]
            balance[top] -= 1                          # the top member must keep something
            if not feasible(balance, keep, arcs, len(states)):
                return None
            leaves += 1
        else:
            t = [tuple(map(int, s)) for s in node["together"]]
            if not 1 <= len(t) <= 3 or any(s not in index for s in t) or len(node["absent"]) != len(t) + 1:
                return None
            for s, sub in zip(t, node["absent"]):
                stack.append((sub, close(keep, [index[s]])))
            fill = list(itertools.combinations(gens, 3 - len(t)))
            bad = [i for i, s in enumerate(states)
                   if s not in t and any(irredundant(tuple(t) + (s,) + f) for f in fill)]
            stack.append((node["absent"][-1], close(keep, bad)))
    return len(states), leaves


if __name__ == "__main__":
    data = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "certificates.json"))
    wanted = {frozenset(c) for r in range(4) for c in itertools.combinations("ABC", r)}
    ok = {frozenset(d["parts"]) for d in data} == wanted
    for d in data:
        r = check(d["parts"], d["tree"])
        ok = ok and r is not None
        print("nonempty:", " ".join(d["parts"]) or "none", "|", f"{r[0]} states, {r[1]} leaves, OK" if r else "FAIL", flush=True)
    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    sys.exit(0 if ok else 1)
