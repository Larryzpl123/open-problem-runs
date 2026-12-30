#!/usr/bin/env python3
"""Level sets {x : a.x = c} that attain the values in the conjecture.
For each r, n: check that no 1..r of the weights have a signed sum 0, and print the largest level set."""
import itertools
from collections import Counter

W = {(2, n): tuple(range(1, n + 1)) for n in range(4, 10)}
W.update({(4, 4): (1, 2, 4, 8), (4, 5): (1, 2, 4, 8, 15), (4, 6): (1, 9, 12, 15, 17, 19),
          (4, 7): (1, 11, 14, 19, 35, 37, 39), (4, 8): (6, 9, 29, 39, 43, 50, 55, 57)})
W.update({(3, n): tuple(range(1, 2 * n, 2)) for n in range(4, 10)})

for (r, n), a in sorted(W.items()):
    assert len(a) == n and min(a) > 0
    for k in range(1, r + 1):
        for c in itertools.combinations(a, k):
            for s in itertools.product((1, -1), repeat=k - 1):
                assert c[0] + sum(x * y for x, y in zip(s, c[1:])) != 0, (r, n, c, s)
    level = Counter({0: 1})
    for x in a:
        level = level + Counter({s + x: v for s, v in level.items()})
    print('r', r, 'n', n, 'largest level set', max(level.values()), 'weights', a)
