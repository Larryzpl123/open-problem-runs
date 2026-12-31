"""A second checker for the certificates, written by a separate AI session from the description of the rules only,
without seeing the search program or verify.py. Usage: python3 independent_check.py certificates.json.gz [number of processes]
Exact rational arithmetic throughout. It also understands certificates with case splits; the ones used here have none."""
import sys, json, gzip, itertools
from multiprocessing import Pool
from fractions import Fraction as Fr

def parse(x): return Fr(x)

class Node:
    pass

def vstate(atoms, j): return ''.join('F' if m >> j & 1 else '0' for m in atoms)

def certainly_not_covered(W, others):
    for t in range(len(W)):
        o = [Z[t] for Z in others]
        if W[t] != '0' and all(c == '0' for c in o): return True
        if W[t] == 'F' and o.count('p') == 1 and o.count('F') == 0: return True
    return False

def irredundant4(Ms):
    return all(certainly_not_covered(Ms[i], Ms[:i] + Ms[i+1:]) for i in range(4))

def union_U(s, atoms, Umask):
    return ''.join('F' if atoms[t] & Umask else s[t] for t in range(len(s)))

def contains_some_V(s, atoms):
    return any(all(s[t] == 'F' for t in range(len(atoms)) if atoms[t] >> j & 1) for j in range(5))

def merge(s, lineage):
    """lineage: list of (old_index, a0_index, a1_index) applied in order; returns state over the atoms before those splits."""
    for (a0, a1) in reversed(lineage):
        x, y = s[a0], s[a1]
        m = '0' if (x, y) == ('0', '0') else 'F' if (x, y) == ('F', 'F') else 'p'
        s = s[:a1] + s[a1+1:]
        s = s[:a0] + m + s[a0+1:]
    return s

def closure(atoms, base_excl):
    k = len(atoms)
    states = [''.join(t) for t in itertools.product('0pF', repeat=k)]
    states = [s for s in states if contains_some_V(s, atoms)]
    states.sort(key=lambda s: -s.count('F'))
    Us = [U for U in range(1, 32)]
    excl = {}
    for s in states:
        e = base_excl(s)
        if not e:
            for U in Us:
                t = union_U(s, atoms, U)
                if t != s and excl.get(t, False): e = True; break
        excl[s] = e
    return excl

def check_cert(d):
    errs = []
    nodes = {nd['id']: nd for nd in d['nodes']}
    pattern = d['pattern']
    # walk the tree: each frame carries (node id, parent-level exclusion function for old coordinates or None, lineage)
    stack = [(0, None, [], None)]   # (id, prev_excl_closed(dict over old states), splitinfo, expected)
    leaves = 0
    while stack:
        nid, prev, split_hist, exp = stack.pop()
        nd = nodes[nid]; atoms = nd['atoms']; k = len(atoms)
        if exp is not None:
            ea, ek, eab = exp
            if atoms != ea: errs.append(f'node {nid}: atoms {atoms} != expected {ea}')
            if sorted(nd['known']) != sorted(ek): errs.append(f'node {nid}: known {nd["known"]} != expected {ek}')
            if sorted(nd['absent']) != sorted(eab): errs.append(f'node {nid}: absent {nd["absent"]} != expected {eab}')
        Vs = [vstate(atoms, j) for j in range(5)]
        members = Vs + nd['known']
        triples = list(itertools.combinations(members, 3))
        absent = set(nd['absent'])
        def base(s, prev=prev, split_hist=split_hist):
            if s in absent: return True
            if prev is not None:
                old_excl, (a0, a1, sstate) = prev
                m = merge(s, [(a0, a1)])
                if old_excl.get(m, False): return True
                if m == sstate and s[a0] != 'F': return True
            for tr in triples:
                if s in tr: continue
                if irredundant4([s, *tr]): return True
            return False
        excl = closure(atoms, base)
        allF = 'F' * k
        if 'split' in nd:
            sp = nd['split']; ch = nd['children']
            if sp['type'] == 1:
                s = sp['state']
                if excl.get(s, True): errs.append(f'node {nid}: split state {s} already excluded or invalid')
                stack.append((ch[0], prev, split_hist, (atoms, nd['known'] + [s], nd['absent'])))
                stack.append((ch[1], prev, split_hist, (atoms, nd['known'], nd['absent'] + [s])))
            else:
                s = sp['state']; a = sp['atom']; y, z = sp['witnesses']; E = sp['E']
                if s not in nd['known']: errs.append(f'node {nid}: type-2 state {s} not known')
                if s[a] != 'p': errs.append(f'node {nid}: state not p on atom')
                for w in (y, z):
                    if w not in members: errs.append(f'node {nid}: witness {w} not a known member or V_j')
                    if w[a] != '0': errs.append(f'node {nid}: witness {w} meets atom {a}')
                def out(u, v, t): return (u[t] != '0' and v[t] == '0') or (u[t] == 'F' and v[t] == 'p')
                okab = any(out(y, z, aa) and out(z, y, bb) and s[aa] == '0' and s[bb] == '0'
                           for aa in range(k) for bb in range(k))
                if not okab: errs.append(f'node {nid}: rule-3 hypothesis fails for type-2 split')
                if sp['new_atom'] != k: errs.append(f'node {nid}: new_atom index')
                newatoms = atoms + [atoms[a]]
                Enew = s[:a] + 'F' + s[a+1:] + '0'
                if E != Enew: errs.append(f'node {nid}: E {E} != expected {Enew}')
                newknown = [w[:a] + w[a] + w[a+1:] + w[a] for w in nd['known'] if w[a] != 'p' and w != s] + [Enew]
                stack.append((ch[0], (excl, (a, k, s)), split_hist + [(a, k)], (newatoms, newknown, [])))
            continue
        leaves += 1
        if nd['leaf'] == 'contradiction':
            if not (excl.get(allF, True) or any(excl.get(w, True) for w in nd['known'])):
                errs.append(f'node {nid}: contradiction leaf but no known member or all-F is excluded')
            continue
        lp = nd['lp']
        live = [s for s, e in excl.items() if not e]
        if len(live) != nd['states']: errs.append(f'node {nid}: live states {len(live)} vs claimed {nd["states"]}')
        groups = lp['groups']
        free = 'mass' in lp
        if free:
            # certs_free format: total option mass 3, no triples, no hitting condition
            if parse(lp['mass']) != 3: errs.append(f'node {nid}: mass != 3')
            if lp.get('triples'): errs.append(f'node {nid}: free format with triples')
            if sum(parse(o['p']) for o in lp['options']) != 3: errs.append(f'node {nid}: option masses sum to {sum(parse(o["p"]) for o in lp["options"])}')
            if any(parse(o['p']) < 0 for o in lp['options']): errs.append(f'node {nid}: negative option mass')
            for o in lp['options']:
                if not set(o['h']) <= set(groups[o['group']]): errs.append(f'node {nid}: option h not inside its group')
        tri = [] if free else [(parse(p), g) for p, g in lp['triples']]
        if not free and sum(p for p, _ in tri) != 1: errs.append(f'node {nid}: triple probs sum {sum(p for p,_ in tri)}')
        gw = [Fr(0)] * len(groups)
        for p, g in tri:
            if p < 0: errs.append(f'node {nid}: negative triple prob')
            for x in g: gw[x] += p
        ow = [Fr(0)] * len(groups)
        for o in lp['options']:
            ow[o['group']] += parse(o['p'])
            if not set(o['h']) <= set(groups[o['group']]): errs.append(f'node {nid}: option h not inside its group')
        if not free and ow != gw: errs.append(f'node {nid}: option weights != group weights')
        # covering: every combination of options in a triple must hit all V_j surely
        opts_by_g = {}
        for o in lp['options']: opts_by_g.setdefault(o['group'], []).append(o)
        for p, g in tri:
            for combo in itertools.product(*[opts_by_g.get(x, []) for x in g]):
                cov = 0
                for o in combo:
                    m = 31
                    for t in o['h']: m &= atoms[t]
                    cov |= m
                if cov != 31: errs.append(f'node {nid}: triple {g} does not surely hit all V_j'); break
        def bound(o, X):
            h = o['h']
            if all(X[t] == 'F' for t in h): return Fr(1)
            if all(X[t] == '0' for t in h): return Fr(0)
            r = o['rule']
            if r == 1: return Fr(1, 3)
            if r == 2:
                yy, aa = o['y'], o['a']
                if yy not in members or any(yy[t] != '0' for t in h) or yy[aa] == '0':
                    errs.append(f'node {nid}: bad rule-2 option {o}'); return Fr(0)
                return Fr(1, 2) if X[aa] == '0' else Fr(0)
            if r == 3:
                yy, zz, aa, bb = o['y'], o['z'], o['a'], o['b']
                def out(u, v, t): return (u[t] != '0' and v[t] == '0') or (u[t] == 'F' and v[t] == 'p')
                if (yy not in members or zz not in members or any(yy[t] != '0' or zz[t] != '0' for t in h)
                        or not out(yy, zz, aa) or not out(zz, yy, bb)):
                    errs.append(f'node {nid}: bad rule-3 option {o}'); return Fr(0)
                return Fr(1) if X[aa] == '0' and X[bb] == '0' else Fr(0)
            errs.append(f'node {nid}: unknown rule'); return Fr(0)
        net = {}
        for X in live:
            net[X] = 2 * sum(parse(o['p']) * bound(o, X) for o in lp['options']) - 3
        for U, rec, pay, amt in lp['payments']:
            amt = parse(amt); Um = sum(1 << j for j in U)
            if amt < 0: errs.append(f'node {nid}: negative payment')
            Uat = [t for t in range(k) if atoms[t] & Um]
            if any(rec[t] == 'p' for t in Uat) or all(rec[t] == 'F' for t in Uat):
                errs.append(f'node {nid}: payment {U},{rec} violates the 0/F-not-all-F condition')
            if union_U(rec, atoms, Um) != pay: errs.append(f'node {nid}: payer state wrong for {U},{rec}')
            if rec in net: net[rec] += amt
            if pay in net: net[pay] -= amt
            elif rec in net: errs.append(f'node {nid}: receiver {rec} live but payer {pay} excluded')
        for X, val in net.items():
            if X == allF:
                if (free and val <= 0) or (not free and val < Fr(1, 100)): errs.append(f'node {nid}: all-F net {val} too small')
            elif val < 0: errs.append(f'node {nid}: state {X} net {val} < 0')
        if allF not in net: errs.append(f'node {nid}: all-F state excluded in an lp leaf')
    return leaves, errs

if __name__ == '__main__':
    certs = json.load(gzip.open(sys.argv[1]))
    # the longest certificates first, so that the processes finish together
    certs.sort(key=lambda d: -len(d['pattern']))
    bad = 0
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 4) as pool:
        for d, (leaves, errs) in zip(certs, pool.imap(check_cert, certs)):
            if errs:
                bad += 1
                print(d['pattern'], len(errs), 'problems:', '; '.join(errs[:4]), flush=True)
    print('certificates', len(certs), 'with problems', bad)
    sys.exit(bool(bad))
