#!/usr/bin/env python3
"""p-quotients of G = <a, b, c | [a,b], w^p for sampled words w outside the normal closure of c>, using the ANU
p-Quotient program `pq` (https://github.com/gap-packages/anupq) in the current directory.

  python3 pquotient.py full P CLASS NWORDS MAXWEIGHT SEED
  python3 pquotient.py metabelian P CLASS NWORDS SEED      (also makes the normal closure of c metabelian)

Every relator holds in the universal group, so each printed order is an upper bound for its class-k quotient, and
c^p = 1 here implies c^p = 1 there. Prints the order for each class and whether c^p is trivial in it."""
import itertools, random, re, subprocess, sys

def words(p, n, seed, maxw):
    R = random.Random(seed); out = set(); dirs = [(1, 0)] + [(k, 1) for k in range(p)]
    def head(i, j): return ([f'a^{i}' if i > 1 else 'a'] if i else []) + (['b'] if j else [])
    for i, j in dirs:
        out.add('*'.join(head(i, j)))
        for e in range(1, p): out.add('*'.join(head(i, j) + [f'c^{e}' if e > 1 else 'c']))
    for _ in range(50 * n):
        if len(out) >= n: break
        i, j = R.choice(dirs); w = 0; fs = []
        for _ in range(R.randint(1, 5)):
            L = R.choice([1, 1, 2, 2, 3, 3, 4, 5, 6])
            if w + L > maxw: continue
            w += L
            fs.append('c' if L == 1 else '[' + ','.join(['c'] + [R.choice('aabbc') if k else R.choice('ab') for k in range(L - 1)]) + ']')
            if R.random() < .3: fs[-1] += f'^{R.randint(2, p - 1)}'
        if fs: out.add('*'.join(head(i, j) + fs))
    return sorted(out, key=lambda x: (len(x), x))

def metabelian(W):
    """Relators [d,d'] of weight <= W with d, d' of the form [t1,t2] or [t1,t2,t3], t = [c,a,..,a,b,..,b]."""
    t = [(1 + n, 'c' if n == 0 else '[c' + ',a' * s + ',b' * (n - s) + ']') for n in range(min(W - 4, 4)) for s in range(n + 1)]
    d = [(u + v, f'[{x},{y}]') for (u, x), (v, y) in itertools.combinations(t, 2) if u + v <= W - 3]
    d += [(w + v, x[:-1] + ',' + z + ']') for w, x in d for v, z in t if w + v <= W - 3]
    return [f'[{x},{y}]' for (u, x), (v, y) in itertools.combinations(d, 2) if u + v <= W]

def main():
    mode, p, cl, n = sys.argv[1], *map(int, sys.argv[2:5])
    if mode == 'full': maxw, seed, extra = int(sys.argv[5]), int(sys.argv[6]), []
    else: maxw, seed, extra = cl, int(sys.argv[5]), metabelian(cl)
    rel = ['[b,a]'] + [f'({w})^{p}' for w in words(p, n, seed, maxw)] + extra
    inp = f"1\nG\n{p}\n1\n1\n{{a,b,c}}\n{{{', '.join(rel)}}}\n0\n" + f"6\n8\n23\nx3^{p};\n31\n" * (cl - 1) + "10\n"
    out = subprocess.run(['./pq', '-s', '50000000'], input=inp, capture_output=True, text=True).stdout
    print(f'{mode} p={p}: {len(rel)} relators ({len(extra)} metabelian), seed {seed}')
    for l in out.splitlines():
        m = re.search(r'class (\d+) has order (\S+)', l)
        if m: print(f'  class {m.group(1)}: order {m.group(2)}')
        elif 'result of collection' in l: print(f'    c^{p} =', l.split('is')[-1].strip())
        elif 'completed' in l: print('  ' + l.strip()); break

main()
