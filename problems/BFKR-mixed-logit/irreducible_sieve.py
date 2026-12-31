"""Irreducibility of W_n over Q for 3 <= n <= 2099 by factor-degree sieving (PARI factormod via cypari2, about 15 min).
If W_n = F G over Z (W_n(0) = 1, so Gauss's lemma applies), then for every prime p not dividing the leading coefficient,
deg F is a sum of degrees of irreducible factors of W_n mod p (with multiplicity). Intersecting these sets over the primes
7 <= p <= 2741 leaves only {0, deg W_n} for every n in range."""
import sys
sys.set_int_max_str_digits(0)
import cypari2
pari = cypari2.Pari(); pari.allocatemem(4*10**9)
def step(Wc, m):
    if m % 2 == 1: return [(j+1)*a for j, a in enumerate(Wc)]
    new = [0]*(len(Wc)+1)
    for j, a in enumerate(Wc):
        new[j] += a*(1+j); new[j+1] += -a*(6+4*j)
    while new[-1] == 0: new.pop()
    return new
primes = [int(p) for p in pari.primes(400)][3:]         # the primes from 7 up to 2741
Wc, n, undecided = [1], 1, []
while n < 2099:
    Wc = step(Wc, n); n += 1
    if n < 3: continue
    d = len(Wc) - 1; P = pari('Pol(%s)' % str(Wc[::-1])); poss = (1 << (d+1)) - 1
    for p in primes:
        if Wc[-1] % p == 0: continue
        f = pari.factormod(P, p); s = 1
        for i in range(len(f[0])):
            for _ in range(int(f[1][i])): s |= s << int(pari.poldegree(f[0][i]))
        poss &= s
        if poss == 1 | (1 << d): break
    if poss != 1 | (1 << d): undecided.append(n)
print('3 <= n <= 2099, n with W_n not proved irreducible:', undecided)
