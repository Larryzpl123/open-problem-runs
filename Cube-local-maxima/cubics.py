#!/usr/bin/env python3
"""Polynomials of degree 3 on {0,1}^n with many strict local maxima, checked in exact arithmetic.
The variables are split into blocks; k_j is the number of ones in block j, and the polynomial is
the sum of c * binomial(k_1,e_1) * binomial(k_2,e_2) * ... over the entries "e_1,e_2,...": c."""
import itertools
from math import comb, prod

DATA = [  # block sizes, number of strict local maxima, coefficients
    ((3, 3, 1), 45, {'0,0,1': 7, '0,1,0': -7, '0,2,0': 9, '0,2,1': -9, '0,3,0': -4, '1,0,0': 1, '1,0,1': -13, '1,1,0': 6, '1,1,1': 7, '1,2,0': -7, '2,0,0': -2, '2,0,1': 4, '2,1,0': -4, '3,0,0': 4}),
    ((3, 3, 2), 84, {'0,0,1': 9, '0,0,2': 6, '0,1,0': 17, '0,1,1': -2, '0,1,2': -12, '0,2,0': -10, '0,2,1': -4, '0,3,0': 4, '1,0,0': 17, '1,0,1': -10, '1,0,2': 4, '1,1,0': -10, '1,1,1': 4, '1,2,0': 4, '2,0,0': -10, '2,0,1': 4, '2,1,0': 4, '3,0,0': -4}),
    ((2, 5, 2), 151, {'0,0,1': 117, '0,0,2': -114, '0,1,0': 69, '0,1,1': -66, '0,1,2': 60, '0,2,0': -18, '0,2,1': 12, '0,3,0': -36, '1,0,0': 45, '1,0,1': -42, '1,0,2': -36, '1,1,0': -34, '1,1,1': 28, '1,2,0': 20, '2,0,0': 30, '2,0,1': -36, '2,1,0': -12}),
    ((5, 3, 2), 280, {'0,0,1': -114, '0,0,2': 144, '0,1,0': 80, '0,1,1': 30, '0,1,2': -24, '0,2,0': -148, '0,2,1': 30, '0,3,0': 30, '1,0,0': 22, '1,0,1': 72, '1,0,2': -54, '1,1,0': 2, '1,1,1': -24, '1,2,0': 35, '2,0,1': -18, '2,1,0': -13, '3,0,0': -5}),
    ((7, 3, 1), 524, {'0,0,1': 699, '0,1,0': 570, '0,1,1': -561, '0,2,0': -307, '0,2,1': -36, '0,3,0': 36, '1,0,0': 142, '1,0,1': -131, '1,1,0': -174, '1,1,1': 154, '1,2,0': 72, '2,0,0': 56, '2,0,1': -40, '2,1,0': 23, '3,0,0': -60}),
    ((8, 3, 1), 995, {'0,0,1': -208, '0,1,0': -211, '0,1,1': 104, '0,2,0': -40, '0,2,1': 7, '0,3,0': 10, '1,0,0': 44, '1,0,1': 95, '1,1,0': 95, '1,1,1': -29, '1,2,0': 7, '2,0,0': -28, '2,0,1': -26, '2,1,0': -26, '3,0,0': 13}),
    ((10, 3), 1851, {'0,1': 24, '0,2': 132, '0,3': -24, '1,0': 287, '1,1': -18, '1,2': -24, '2,0': -80, '2,1': 6, '3,0': 11}),
]

for sizes, claimed, coef in DATA:
    n = sum(sizes)
    terms = [(tuple(map(int, e.split(','))), c) for e, c in coef.items()]
    assert all(sum(e) <= 3 for e, _ in terms)      # binomial(k_j, e) has degree e in the bits
    f = {v: sum(c * prod(comb(k, i) for k, i in zip(v, e)) for e, c in terms)
         for v in itertools.product(*[range(a + 1) for a in sizes])}
    count = 0
    for v in f:                                    # flipping a bit changes one k_j by 1
        near = [v[:j] + (v[j] + s,) + v[j + 1:] for j in range(len(v)) for s in (-1, 1)]
        if all(f[w] < f[v] for w in near if w in f):
            count += prod(comb(a, k) for a, k in zip(sizes, v))
    assert count == claimed
    print('n', n, 'blocks', sizes, 'strict local maxima', count, 'C(n,n/2)', comb(n, n // 2),
          'ratio %.3f' % (count / comb(n, n // 2)))
