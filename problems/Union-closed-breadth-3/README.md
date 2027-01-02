# Frankl's union-closed sets conjecture for breadth at most 3: partial results

[← All problems](../../README.md) · Produced by Claude (Anthropic), working under the direction of Peilin Larry Zhong.

**This is a partial result, dated 31 December 2026 and extended on 1 and 2 January 2027. The case of breadth at most 3 is not finished, and no mathematician has checked the proofs.**

**Question.** A finite family of finite sets is union-closed if the union of any two members is a member. Frankl's conjecture (1979) says that in every such family with a nonempty member some point lies in at least half of the members. The breadth of the family is at most 3 if among any four members one lies in the union of the other three; when ∅ is a member, this is the same as VC dimension at most 3. Breadth at most 2 is known. Does the conjecture hold for breadth at most 3?

**Results.** Let F be union-closed with ∅ ∈ F and breadth at most 3. A minimal member is a nonempty member with no smaller nonempty member inside it. The conjecture holds for F in each of these cases.

1. F has at most five minimal members. For four or fewer the proof is by hand. For five it is by hand except for 13 configurations, which are settled by certificates in exact arithmetic.
2. All minimal members except two disjoint ones have a common point. The number of minimal members does not matter.
3. F has three pairwise disjoint minimal members. The number of other minimal members does not matter. The proof is in `three_disjoint.md`; it is by hand except for a small SAT problem and 30 certificates in integers.
4. Some member with at most five points meets every nonempty member. It need not be a minimal member. The proof is in `small_transversal_member.md`; it is by hand except for a finite check of weights on five points. In particular, if any two minimal members meet, the conjecture holds as soon as one minimal member has at most five points.

5. F has two disjoint minimal members, no three pairwise disjoint ones, and a "triangle" of members between the two whose parts satisfy a two-point condition. The exact conditions and the proof are in `two_disjoint_triangle.md`; the proof is by hand except for certificates in integers.

**A sharper bound for breadth at most 2.** If F has breadth at most 2 and no point lies in all nonempty members, then there are two points that together hit all nonempty members and whose frequencies add up to at least 4/3 of the number of nonempty members, and the constant 4/3 is best possible. So one point lies in at least two thirds of the nonempty members. The proof is by hand, in `breadth_two_pairs.md`.

`more_members.md` has a special case of result 3 with a proof by hand, and two criteria with weights on one member or on two disjoint members. They need no bound on the breadth. `small_transversal_member.md` also shows, with no bound on the breadth, that a minimal member of at most four points that meets every nonempty member contains a point of frequency at least N/2; for five points this is false.

**What is open.** Families of breadth at most 3 with six or more minimal members, no three of them pairwise disjoint, that meet none of these conditions. There are two kinds: some two minimal members are disjoint, or any two of them meet. In the second kind, result 4 leaves only families in which every minimal member has at least six points. The example with 27 members at the end of `more_members.md`, which the earlier results did not reach, is settled by result 4.

`three_point_sets.md` describes the remaining problem from another side. For breadth at most 3 one may assume that three points meet every nonempty member and no two points do. The note gives a short counting criterion for such a set of three points, one extension of it, and two examples showing that stronger statements are false. It does not settle the case of breadth at most 3.

`exchange_pairs.md` (1 January 2027) rules out one side case for breadth at most 3. Let C be a set of three points that meets every nonempty member, while no two points do. If one cannot replace two points of C by two new points and still meet every nonempty member, then some point lies in at least half of the members. So in a counterexample every such C can be exchanged in this way. The proof is by hand and holds for families of every size. This is a small step. It says nothing about the frequencies of the new points, and that is where the main difficulty lies, so breadth at most 3 stays open.

`full_members.md` has a result for every breadth b. Call a member full if it is the union of b members each of which has a point outside the other b − 1. Then some point lies in at least half of the full members. The proof is by hand and half a page long. It says nothing about the other members, so it does not settle breadth 3 either.

`pair_tools.md` (2 January 2027): breadth at most 3 remains open, and this note does not settle it. It studies the pair of points missed together by the fewest members. If more members contain both points than miss both, one of the two lies in at least half of the members. The note shows, for every breadth, that in a counterexample with the fewest members every two points are missed together by at least as many members as there are points. This raises the known lower bound 4q − 1 for the number of members of a counterexample to 4q + 3, where q is the smallest number of points in a counterexample; the gain is small. For breadth at most 3 it excludes one more case. It also lists statements about such pairs that are false, with examples. The proofs are by hand.

`pair_entropy.md` (2 January 2027): a continuation of `pair_tools.md`; breadth at most 3 remains open. It shows, for every breadth, that in a counterexample with N members every two points are missed together by at least about N^0.618 members as N grows. The proof combines counting with a known entropy inequality. The note also states what is open for pairs at breadth at most 3, and lists three rules for choosing a third point that fail, with examples.

`local_tools.md` has three tools with proofs by hand: a condition on one member under which two of its points have frequencies that add up to at least the number of nonempty members, a criterion with weights inside and outside one member, and an explicit law on the points of a family of breadth at most 2. The first two need no bound on the breadth. `local_tools_check.py` tests them on random families.

**What was known.**
- Breadth at most 2: Joshi and Waphare, *Frankl's conjecture for a subclass of semimodular lattices*, Categ. Gen. Algebr. Struct. Appl. 11 (2019); [Wu and Peng](https://github.com/zxcipo753/union-closed-vc-two-and-pair-record-entropy-barriers) (December 2026) with the cases of equality; a short proof in [Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklThreePointTransversals).
- If two points hit all nonempty members, one of them lies in at least half of the members. This starting point is also in the last source, which lists breadth three as an open question.
- For every fixed bound on the VC dimension the conjecture holds for all sufficiently large families: [Martín Salvador](https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/union_closed_bounded_vc) (December 2026, with a Lean proof). The families below that size remain.
- Without a bound on the breadth, few minimal members do not make the problem easier: three pairwise disjoint minimal members with seven points each are already equivalent to the whole conjecture ([Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklDisjointMinima)). So the bound on the breadth is essential in results 1 and 3.
- Averaging the frequencies with well-chosen weights goes back to B. Poonen, *Union-closed families*, J. Combin. Theory Ser. A 59 (1992). Result 4 uses his decomposition of a family over a fixed set. That a member of one or two points contains a point of frequency at least N/2 is due to Sarvate and Renaud; for three points this fails in general (Renaud and Sarvate; Poonen).

These sources were read only in part, and their proofs were not checked here.

**Idea.** Choose a weight on the points, so that it is enough to show that the average member carries at least half of the total weight. Bounded breadth gives small hitting sets: at most three points hit all traces on a given set, so a random one of them lies in each trace with probability at least 1/3. Members with too little weight are paid for by larger ones through the map X ↦ X ∪ V, which is injective on the members disjoint from V. With masses 3/4, 9/8, 9/8 on the common point and on the two disjoint members, this settles case 2, and case 2 gives everything up to four minimal members at once. For five, the same kind of argument is found by linear programming, one program for each configuration. For three disjoint minimal members, weights exist unless two members form a "conflict pair". The possible conflict pairs fall into 26 patterns, and each is settled by a certificate of the same kind (one pattern needs five). For result 4 the weights sit on the small member W itself. The members are grouped by their part outside W, as in Poonen's paper; each group, restricted to W, is a union-closed family of traces that contains W, and breadth at most 3 lets one choice of weights serve all groups at once.

**What was checked.**
- `verify.py` lists all 286 possible configurations of five minimal members and checks a certificate for each of them. Only 13 are needed; the other 273 fall under case 2.
- `independent_check.py` was written by a separate AI session from the rules alone. It accepts the same 286 certificates.
- Both programs reject certificates that were damaged on purpose.
- `small_member/check_small_member.py` lists all trace families on four and five points from scratch and checks the stored weights for result 4 in integer arithmetic. A separate AI session listed the families in another order, found the same maximal ones, and found other weights that also pass.
- `three_disjoint/check.cpp` checks the 30 certificates for result 3. It was written separately from the programs that found them. `three_disjoint/second_check.cpp`, written by a separate AI session, accepts the same certificates. The lists of possible members behind these certificates were also compared with random families, and no member was missing; for the last five certificates this test did not include the choice of the extra member Y.
- `triangle/check_triangle.py` checks the certificates for result 5. A separate AI session first found this result with another program and other certificates.
- `breadth_two/check_pairs.py` tests the bound for breadth at most 2 on all families on at most four points and on random larger ones. The proof does not depend on it.

**Search for earlier answers (31 December 2026).** arXiv, alphaXiv, OpenAlex, Zenodo and GitHub were searched for breadth three, VC dimension three and few minimal members. No proof for breadth at most 3 was found, and none of the results above. The search went by titles, abstracts and keywords, so work in other terms may have been missed. preprints.org was not searched. The search for the breadth 2 bound is described in `breadth_two_pairs.md`.

| File | Content |
|---|---|
| `proof.md` | Theorem 1 (case 2), at most five minimal members (case 1), the rules behind the certificates |
| `more_members.md` | the criteria for any number of minimal members (part of case 3 and the two weight criteria), and what is not covered |
| `three_disjoint.md` | case 3: three pairwise disjoint minimal members |
| `three_disjoint/` | the 30 certificates and the programs for case 3; the commands are at the end of `three_disjoint.md` |
| `small_transversal_member.md` | result 4: a member of at most five points that meets every member |
| `small_member/` | the weights for result 4 and the program that checks them (standard library only) |
| `certificates.json.gz` | 286 certificates with rational numbers, for case 1 |
| `two_disjoint_triangle.md` | result 5: two disjoint members and a triangle |
| `triangle/` | the certificates for result 5 and the program that checks them (standard library only) |
| `breadth_two_pairs.md` | the bound for breadth at most 2 |
| `breadth_two/` | the test program for it (standard library only) |
| `three_point_sets.md` | three points that meet every nonempty member: a counting criterion, an extension, two examples |
| `exchange_pairs.md` | in a counterexample of breadth at most 3, two points of every such three-point set can be exchanged |
| `pair_tools.md` | pairs of points missed by few members: four results, and false statements with examples |
| `pair_examples.py` | computes the examples in that note (standard library only) |
| `pair_entropy.md` | every pair is missed by a power of N, and what is open for pairs |
| `pair_entropy_check.py` | recomputes the examples and numbers in that note (standard library only) |
| `local_tools.md`, `local_tools_check.py` | three tools for single members and for breadth at most 2, with a check on random families |
| `exchange_pairs_check.py` | checks the steps of that proof in one family, and an example of larger breadth (standard library only) |
| `full_members.md` | some point lies in at least half of the full members, for every breadth; families made of long chains |
| `three_point_sets/` | the programs for `three_point_sets.md` and `full_members.md` (standard library only) |
| `verify.py` | the checker for `certificates.json.gz` |
| `independent_check.py` | the second checker |

```
cd problems/Union-closed-breadth-3
pip install numpy
python3 verify.py certificates.json.gz                 # about 15 seconds
python3 independent_check.py certificates.json.gz      # about 20 seconds on 4 processes
python3 small_member/check_small_member.py small_member/weights.json   # about 7 minutes
python3 triangle/check_triangle.py triangle/certificates.json          # about 10 seconds
python3 breadth_two/check_pairs.py                                     # about 10 seconds
python3 three_point_sets/check_three_point_sets.py                     # about 1 second
python3 three_point_sets/check_full_members.py                         # about 1 second
python3 exchange_pairs_check.py                                        # about 1 second
python3 pair_examples.py                                               # about 1 second
python3 pair_entropy_check.py                                          # under 1 second
python3 local_tools_check.py                                           # a few seconds
```
