"""Independent check of exponent of D(B) for Wilde's B, using integer Hermite normal forms (sympy).

Same input formats as check_howell.py.

Shares no linear-algebra code with check_howell.py.
Usage: python3 check_hnf.py tables.txt example1.json
"""
import sys, json, ast
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

tab_file, ex_file = sys.argv[1], sys.argv[2]
d = json.load(open(ex_file))
p, e, r = d['p'], d['e'], d['r']
N = p ** e
line = open(tab_file).readline()
k = line.index(']') + 1
T = np.array(ast.literal_eval(line[k:].strip())) - 1
n = len(T)
one = [i for i in range(n) if all(T[i, j] == j for j in range(n))][0]
rho = []
for h in range(n):
    M = np.zeros((n, n), dtype=np.int64)
    for g in range(n):
        M[g, T[g, h]] = 1
    rho.append(M)
E = np.eye(n, dtype=np.int64)

def closure_size(gs):
    S, fr = {one}, [one]
    while fr:
        nf = []
        for a in fr:
            for g in gs:
                c = T[a, g]
                if c not in S:
                    S.add(c); nf.append(c)
        fr = nf
    return len(S)

GEN = next([a, b] for a in range(n) for b in range(n) if closure_size([a, b]) == n)

def lattice(vectors):
    """Basis of the lattice in Z^n spanned by the vectors and N*Z^n."""
    R = [list(map(int, np.array(v) % N)) for v in vectors] + [[N if i == j else 0 for j in range(n)] for i in range(n)]
    H = hermite_normal_form(Matrix(R).T).T
    return [np.array([int(v) for v in H.row(i)], dtype=object) for i in range(H.rows) if any(H.row(i))]

def kernel(images, target, w):
    """Integer vectors c with sum c_i images[i] in lattice(target) + N*Z^w."""
    m = len(images)
    R = [[1 if j == i else 0 for j in range(m)] + list(map(int, np.array(images[i]) % N)) for i in range(m)]
    R += [[0] * m + list(map(int, t)) for t in target]
    R += [[0] * m + [N if j == i else 0 for j in range(w)] for i in range(w)]
    H = hermite_normal_form(Matrix(R).T).T
    out = []
    for i in range(H.rows):
        row = [int(v) for v in H.row(i)]
        if all(v == 0 for v in row[m:]) and any(row[:m]):
            out.append(row[:m])
    return out

def combine(K, basis):
    return [sum(int(c) * np.array(b, dtype=object) for c, b in zip(kk, basis)) for kk in K]

def det(L):
    return abs(Matrix([list(map(int, x)) for x in L]).det())

def restrict(V, M, target):                # {v in lattice V : v M in lattice target}
    Vb = [np.array(v, dtype=np.int64) % N for v in V]
    return lattice(combine(kernel([(v @ M) % N for v in Vb], target, n), Vb) + [N * E[i] for i in range(n)])

def block(L, m):
    out = []
    for i in range(m):
        for o in L:
            out.append([0] * (n * i) + list(map(int, o)) + [0] * (n * (m - 1 - i)))
    return out

if 'v' in d:
    v = np.array(d['v']) % N
    I = lattice(kernel([(v @ rho[h]) % N for h in range(n)], [], n) and [np.array(k_) for k_ in kernel([(v @ rho[h]) % N for h in range(n)], [], n)])
else:
    I = lattice([(np.array(g) @ rho[h]) % N for g in d['ideal_generators'] for h in range(n)])

def order(v):
    for t in range(e + 1):
        if det(lattice(list(I) + [(p ** t) * np.array(v, dtype=object)])) == det(I):
            return p ** t

x = E[one]
print("order of x =", order(x))
X = lattice([(x @ rho[g] @ (rho[h] - E)) % N for g in range(n) for h in GEN] + list(I))
print("exponent of [A,H] =", max(order(v) for v in X))
units = [E[i] for i in range(n)]
Omega_r = lattice(combine(kernel([(p ** r) * E[i] for i in range(n)], I, n), units) + list(I))
cols = np.concatenate([(rho[g] - E) % N for g in GEN], axis=1)
B = lattice(combine(kernel([E[i] @ cols for i in range(n)], block(Omega_r, len(GEN)), n * len(GEN)), units) + list(I))
K = kernel([(x @ (rho[h] - E)) % N for h in range(n)], B, n)
alphas = [sum(int(c) * (rho[h] - E) for h, c in enumerate(kk)) % N for kk in K]
alphas = [a for a in alphas if a.any()]
V = B
for a in alphas:
    V = restrict(V, a, I)
while True:
    V2 = V
    for g in GEN:
        V2 = restrict(V2, rho[g], V)
    for a in alphas:
        V2 = restrict(V2, a, I)
    if det(V2) == det(V):
        break
    V = V2
print("exponent of B =", max(order(v) for v in B))
print("exponent of D(B) for Wilde's B =", max(order(v) for v in V))
