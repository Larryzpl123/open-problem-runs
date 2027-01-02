# A sharper pair inequality for union-closed families: partial results

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Partial result, 2 January 2027. Frankl's conjecture is not proved here, and neither is Conjecture H below in general. No mathematician has checked the proofs.**

**Setting.** F is a finite union-closed family with N ≥ 2 members and largest member V. The frequency f(i) of a point i is the number of members that contain it. Frankl's conjecture says that some point has f(i) ≥ N/2. For two different members X, Y let m(X, Y) be the largest frequency of a point that lies in exactly one of them.

**Conjecture H.** The sum of 1/m(X, Y) over all unordered pairs of different members is at most N − 1.

Equivalently, the harmonic mean of m(X, Y) over the pairs is at least N/2. If every frequency were below N/2, the sum would be larger than N(N−1)/2 · 2/N = N − 1, so Conjecture H implies Frankl's conjecture. Equality holds for every chain and for every power set.

**Conjecture L.** For X ≠ V let t(X) be the largest frequency of a point of V missing from X. Then the sum of t(X) over all members X ≠ V is at least N(N−1)/2.

Conjecture L follows from Conjecture H and still implies Frankl's conjecture.

## Results
Proofs are in [proofs.md](proofs.md); all are by hand.

1. Conjecture H holds for every union-closed family whose inclusion order is a distributive lattice.
2. If Conjecture H holds for two families, it holds for their product on disjoint ground sets.
3. Conjecture H for all families implies Conjecture L for all families.

Frankl's conjecture itself was already known for distributive lattices. Result 1 is about the sharper inequality.

## What was checked by computer
- Conjectures H and L hold for all 2,771,071 union-closed families with at least two members on five labelled points (1,385,552 with the empty set, the others without it), in integer arithmetic: `check_five_points.c`, about 20 seconds. Equality in H occurs 4,732 times, and as often in L.
- `check.py` tests the inequalities in the proof of Result 1 on 407 posets with at most five points and 60 random ones, Result 2 on 300 pairs, and the example below.
- Searches by random changes, more than 400 million steps in floating point and up to about 1,500 members, found no failure of H. These programs are not included. Such searches are weak evidence: similar ones missed the counterexample to the shortcut below.

**A tempting shortcut that fails.** Let e(F) be the left side of Conjecture L minus the right side, and let F_c be the members that contain c. If e(F) ≥ e(F_c) held for a most frequent point c, Conjecture L would follow by induction. It fails for a family with 19 members on 12 points: e(F) = 57, e(F_c) = 59. We know of no family in which it fails for every point c.

## What was known
- **The arithmetic form is not ours.** That the ordinary mean of m(X, Y) is at least N/2 is the open "pair inequality" in [long-mathematics/frankl-union-closed-sets](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/samples/README.md) (December 2026). They check it through six points, prove it for distributive lattices and show that it passes to products. They also show that an inequality between entropies would imply it. Conjecture H implies their inequality, and the plan of our proof of Result 1 follows their [split.md](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/samples/split.md).
- **Equal frequencies.** X. Peng, [Hexagon 2612.00255](https://hexagonmath.org/2612.00255v1), Theorem 1.2, as cited in [Mira-Cult/math](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/regular-frequencies.md), shows that if Frankl's conjecture is false, there is a counterexample in which all frequencies are equal. We did not read Peng's proof. For such families H says no more than Frankl's conjecture.

**Search for earlier answers (2 January 2027).** We searched the web, alphaXiv and GitHub code, and we searched the text of two large repositories on this conjecture by program. We also read the opening and the theorem statements of every note in the folder `research/full-conjecture` of long-mathematics/frankl-union-closed-sets. We found no earlier version of Conjecture H or Conjecture L. The search went mostly by keywords, so work in other terms may have been missed.

| File | Content |
|---|---|
| `proofs.md` | Proofs of the three results |
| `check.py` | Checks of the proofs and the example; Python 3, no packages, a few seconds |
| `check_five_points.c` | All families on five points |
