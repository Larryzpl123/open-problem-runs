# Line arrangements with only triple points: 19 lines

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**Question.** Take finitely many lines in the complex projective plane, not all through one point, such that every point where two of them meet lies on exactly three of them. The dual Hesse arrangement (9 lines, 12 points) has this property. Is it the only one? This is Question 1.3 in G. Urzúa, *Some open questions about line arrangements in the projective plane* ([doi:10.22199/issn.0717-6279-5277](https://doi.org/10.22199/issn.0717-6279-5277), 2022).

**What was known.** Golla ([arXiv:2403.17260](https://arxiv.org/abs/2403.17260)) proved that the number of lines must be 1, 3, 9 or 19 modulo 24. So 19 lines is the first undecided case. Kühne, Szemberg and Tutaj-Gasińska ([arXiv:2401.14766](https://arxiv.org/abs/2401.14766)) checked the 104 most symmetric of the 11,084,874,829 possible incidence patterns on 19 lines and found none over the complex numbers, and one over the field with 11 elements.

**Result.** There is no such arrangement of 19 lines over any field of characteristic 0. Together with Golla's theorem: any example other than the dual Hesse arrangement has at least 25 lines. The question for 25 or more lines stays open.

The proof is computer-assisted. All computations are exact.

**Idea.**
- Dualize: lines become points, and the triple points become the blocks of a Steiner triple system on 19 points, STS(19). We need 19 points in the plane such that three of them are collinear exactly when they form a block.
- Colbourn et al. ([Electron. J. Combin. 17 (2010) R98](https://doi.org/10.37236/370), Theorem 3) computed that every STS(19) except two has 8 points with no block among them. Fix such a set I. Counting blocks shows that the other 11 points carry exactly 13 blocks, and each of the 11 points is on at least one of them.
- There are 6196 patterns of 13 blocks on 11 points of this kind. For each one, write down all ways to draw the 11 points in the plane. This is almost always a family with one free parameter.
- The 11 points leave 16 pairs that are not in a block. Each point of I is the intersection of the lines through two disjoint pairs, and the 8 points of I use up the 16 pairs. Two points of I must be collinear with exactly one of the 11 points. This gives polynomial equations in the parameter. With three points of I the equations almost never have a common solution, and the search never gets as far as six.

**Cases.**

| 13 blocks on 11 points | patterns | outcome |
|---|---|---|
| an unwanted collinearity is forced for all parameters | 550 | excluded |
| no solution without unwanted collinearities | 400 | excluded |
| one free parameter | 5193 | excluded, `search.py` |
| two free parameters | 40 | excluded, `search.py` |
| special | 13 | excluded, `special.py` and `hesse.py` |

The 13 special patterns: 7 contain a Fano plane, 3 are contradictory after deleting one point, 2 are rigid up to one point over Q(√5), and 1 contains the affine plane AG(2,3).

For the last one, 9 of the 19 points form the Hesse configuration, which is unique up to projective equivalence and complex conjugation. The other 10 points are added one at a time. One family survives up to 9 added points: the 9 flexes of a cubic curve together with their translates by a point of order 2. A tenth point cannot be added.

The two STS(19) without 8 such points are both invariant under a group of order 57. `exceptions.py` finds them and shows that neither can be drawn in characteristic 0. One of them is the known example over the field with 11 elements.

**Checks.**
- The list of 6196 patterns: the number of labelled patterns computed from the list and from a separate recursion that never sees the list agree, 234,076,065,300 (`mass.py`).
- Second implementation: all 5193 one-parameter patterns were redone by separate search code that works modulo a large prime, with polynomial gcds instead of factorizations (`check_line.py` for 1618 of them, `check_curve.py` for the other 3575, which reuses only the formulas for the 11 points). Nothing survives there either.
- Missed solutions: over the field with 1009 elements, brute force in 233 randomly chosen patterns found 5215 cases of two added points collinear with one of the 11. In 2666 of them the exact computation says this holds for all parameters, and in the other 2549 the exact equation contains the parameter. None is missing (`control.py`, seeds 1 to 3).
- Finite fields: an exhaustive search (`finite_field.cpp`) finds the known example for p = 11 when started from 12 of its points instead of 11 (`control12.txt`), and no STS(19) with 8 points as above for primes 5 ≤ p ≤ 151.

**What the proof relies on.** The theorem of Colbourn et al. is itself a large computation and was not repeated here. The software used is FLINT (polynomial arithmetic), nauty (isomorphism) and Singular (Gröbner bases, `hesse.py` only).

**Files and running.**

    pip install pynauty python-flint
    python classify.py          # the 6196 patterns and their drawings, writes classes.pkl
    python mass.py
    python search.py
    python special.py
    python exceptions.py
    python hesse.py             # needs Singular on the PATH
    python control.py 1
    python check_line.py 1000000007 0 1
    python check_curve.py 0 1
    g++ -O2 -o finite_field finite_field.cpp && ./finite_field 13

`results.txt` holds the output of these runs. `lib.py` is the shared arithmetic.
