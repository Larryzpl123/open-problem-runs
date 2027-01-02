# A sharper pair inequality for union-closed families: partial results

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Partial result, 2 January 2027. Frankl's conjecture is not proved here, and neither is Conjecture H below in general. No mathematician has checked the proofs.**

**Setting.** F is a finite union-closed family with N ≥ 2 members and largest member V. The frequency f(i) of a point i is the number of members that contain it. Frankl's conjecture says that some point has f(i) ≥ N/2. For two different members X, Y let m(X, Y) be the largest frequency of a point that lies in exactly one of them.

**Conjecture H.** The sum of 1/m(X, Y) over all unordered pairs of different members is at most N − 1.

Equivalently, the harmonic mean of m(X, Y) over the pairs is at least N/2. If every frequency were below N/2, the sum would be larger than N(N−1)/2 · 2/N = N − 1, so Conjecture H implies Frankl's conjecture. Equality holds for every chain and for every power set.

**Conjecture L.** For X ≠ V let t(X) be the largest frequency of a point of V missing from X. Then the sum of t(X) over all members X ≠ V is at least N(N−1)/2.

Conjecture L follows from Conjecture H and still implies Frankl's conjecture.

## Results
Proofs are in [proofs.md](proofs.md). Results 6, 7, 11 and 12 use a computer check; the others are by hand, except that the constant 10 in Result 5 uses an integral evaluated numerically.

1. Conjecture H holds for every union-closed family whose inclusion order is a distributive lattice. More generally, it holds whenever a member Y stays a member after adding all points that come before c in the order of decreasing frequency, for every point c not in Y. This includes all families that are closed under taking larger sets inside the largest member.
2. If Conjecture H holds for two families, it holds for their product on disjoint ground sets.
3. Conjecture H for all families implies Conjecture L for all families.
4. Conjecture L holds for every family when N(N−1)/2 is replaced by (ψ − 1/(e ln N)) · N(N−1), where ψ = (3 − √5)/2 ≈ 0.382.
5. Conjecture H holds for every family when N − 1 is replaced by 10(N − 1).
6. Conjecture H holds for every stack of union-closed families with at most five points each, of any height (computer-assisted).
7. Conjecture H holds for every family that can be built by products and stacks, in any order, from two kinds of families with the empty set: those on at most five points and those covered by Result 1. If only the first kind is used, equality holds exactly for stacks of power sets (computer-assisted).
8. Conjecture H holds in a limit model of very large families (Theorem 9). This says nothing certain about finite families.
9. Conjecture T below, if true, implies Conjecture H up to a factor 1 + o(1) as N grows, and it implies Frankl's conjecture.
10. Conjecture H holds for every union-closed family with the empty set that contains at least 79 % of all subsets of its ground set. Frankl's conjecture was known there, even from 50 % on (Karpas 2017); the proof uses Karpas's argument.
11. Conjecture H holds for every union-closed family with at most 13 members, on any number of points (computer-assisted). Frankl's conjecture itself is known up to 50 members (Roberts and Simpson 2010, with Vučković and Živković 2017). In Result 6 blocks with at most 12 members are allowed too, and in Result 7 families with the empty set and at most 13 members.
12. Conjecture H holds for every union-closed family on six points, and Results 6 and 7, with the statement on equality, hold with six points in place of five (computer-assisted).

Frankl's conjecture itself was already known for distributive lattices. Result 1 is about the sharper inequality. Results 4 and 5 rest on the entropy method of Gilmer and on the constant 0.382 that others derived from it, and they say nothing new about Frankl's conjecture itself.

Results 2, 6 and 7 are about families that can be taken apart. A family on seven or more points and with more than 13 members that is neither a product nor a stack and is not covered by Result 1 or 10 is outside all these results.

## A third conjecture
Order the points by decreasing frequency, and let X be a member. When the points are read one after the other, each point i narrows the members that still agree with X from a share w to a share w′ of all members; say that X carries the information ln(w/w′) at i. These numbers add up to ln N for every single member. Let μ(X) be the mean of f(i)/N over the points, weighted with this information.

**Conjecture T.** For every set S of members, the sum of μ(X) over X in S is at least |S|²/(2N).

It is open. About 140 million random steps on families with up to 3,000 members, in floating point, found no failure; these programs are not included. For S = F it is an inequality already asked for by others (see below).

## What was checked by computer
- Conjectures H and L hold for all 2,771,071 union-closed families with at least two members on five labelled points (1,385,552 with the empty set, the others without it), in integer arithmetic: `check_five_points.c`, about 20 seconds. Equality in H occurs 4,732 times, and as often in L.
- `check.py` tests the claim in the proof of Result 1 on 407 posets with at most five points and 60 random ones, Theorem 1 (a) on 600 random families, Result 2 on 300 pairs, and the two examples below. `check_stacks.cpp` does the finite part of Results 6 and 7 for the same 2,771,071 families.
- `check_products_stacks.py` tests the product and stack rules behind Result 7 on 400 random pairs in exact fractions, counts the stacks of power sets on five points (4,732, the number of equality cases), and tests Conjecture T on 300 small random families.
- `check_dense.py` tests every step of the proof of Result 10 on 600 random dense families on 3 to 8 points.
- `check_few_members.cpp` does the finite part of Result 11: 19,199,437 inclusion orders with 2 to 13 members, in integer arithmetic. It recognises equal orders by a 128-bit hash value of a standard form, so two different orders could in principle be merged by accident; the counts agree with the known numbers of lattices, which excludes a loss. `check_few_members.py` is a separate program with its own test for equal orders; it confirms Conjecture H and the number of orders up to 11 members.
- `check_six_points.cpp` does the finite part of Result 12 in integer arithmetic, in under a minute. Weighted by symmetry its 326,702,217 cases stand for 151,930,948,471 labelled families, which is the known number. A second program, written separately and not included, found the same number of cases and the same number of equality cases.
- Searches by random changes, more than 400 million steps in floating point and up to about 1,500 members, found no failure of H. These programs are not included. Such searches are weak evidence: similar ones missed the counterexample to the shortcut below.

**A tempting shortcut that fails.** Let F_c be the members that contain a point c, and b the number of the others. If the left side of H for F were at most b plus the left side of H for F_c, for some c, Conjecture H would follow by induction. This fails for every c in a family of 10,125 members on 60 points: 7270.9 on the left, 7206.3 on the right. All its points are equivalent, and H itself holds there, with N − 1 = 10,124. The idea of uniting relabelled copies of a small configuration is from long-mathematics/frankl-union-closed-sets, `union-products/equivalence.md`. The matching step for Conjecture L fails for a most frequent point in a family of 19 members on 12 points. Both examples are in `check.py`.

## What was known
- **The arithmetic form is not ours.** That the ordinary mean of m(X, Y) is at least N/2 is the open "pair inequality" in [long-mathematics/frankl-union-closed-sets](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/samples/README.md) (December 2026). They check it through six points, prove it for distributive lattices and show that it passes to products. They also show that an inequality between entropies would imply it; that inequality is the case S = F of Conjecture T. The idea behind the limit model, amplification by independent positions, is also theirs (C. D. Long). Conjecture H implies their inequality, and the last step of our proof of Result 1, from intersections to general meets, follows their [split.md](https://github.com/long-mathematics/frankl-union-closed-sets/blob/main/research/full-conjecture/samples/split.md).
- **Equal frequencies.** X. Peng, [Hexagon 2612.00255](https://hexagonmath.org/2612.00255v1), Theorem 1.2, as cited in [Mira-Cult/math](https://github.com/Mira-Cult/math/blob/main/notes/combinatorics/union-closed-families/manuscripts/regular-frequencies.md), shows that if Frankl's conjecture is false, there is a counterexample in which all frequencies are equal. We did not read Peng's proof. For such families H says no more than Frankl's conjecture.

**Search for earlier answers (2 January 2027).** We searched the web, alphaXiv and GitHub code, and we searched the text of three repositories with much material on this conjecture by program. We also read the opening and the theorem statements of every note in the folder `research/full-conjecture` of long-mathematics/frankl-union-closed-sets. We found no earlier version of Conjecture H, Conjecture L, Conjecture T for sets S, or Results 7 to 9. The search went mostly by keywords, so work in other terms may have been missed.

| File | Content |
|---|---|
| `proofs.md` | Proofs of the results |
| `check.py` | Checks of the proofs and the two examples; Python 3, no packages, a few seconds |
| `check_five_points.c` | All families on five points |
| `check_stacks.cpp` | The finite check for Results 6 and 7 |
| `check_products_stacks.py` | Checks for Result 7 and Conjecture T; Python 3, no packages, a few seconds |
| `check_dense.py` | Checks every step of the proof of Result 10; Python 3, no packages, under a minute |
| `check_few_members.cpp` | The finite check for Result 11; C++17, about one minute and 1 GB of memory for 13 members |
| `check_few_members.py` | Separate check of Conjecture H up to 9 members in a few seconds, up to 11 in about two minutes; Python 3, no packages |
| `check_six_points.cpp` | The finite check for Result 12; C++17, under a minute |
