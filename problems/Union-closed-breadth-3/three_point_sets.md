# Three points that meet every member: what counting gives, and what it cannot give

[← Breadth at most 3](README.md)

**Partial result, 31 December 2026. Frankl's conjecture for breadth at most 3 is still open, and this note does not settle it. No mathematician has checked the proofs.**

This note records where the counting approach for breadth at most 3 stands: a short criterion, one extension of it, and two examples showing that stronger statements are false. The criterion is only inclusion and exclusion for two points. It is written down because it makes several longer case analyses unnecessary and shows what is left.

## Setting

F is a finite union-closed family with ∅ ∈ F and at least one nonempty member. N = |F|, and N′ = N − 1 is the number of nonempty members. For a point p, f(p) is the number of members that contain p. A point p with f(p) ≥ N/2 is a *Frankl point*.

If two points meet every nonempty member, one of them is a Frankl point; a proof is in [Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklThreePointTransversals), §1. If F has breadth at most 3, some set of at most three points meets every nonempty member (same source, §3). So for breadth at most 3 only this case is left:

> C = {c₁, c₂, c₃} meets every nonempty member of F, and no two points do. We call such a C *admissible*.

For an admissible C let D_i be the set of members that contain c_i and no other point of C, let D_ij be the set of members that contain c_i and c_j but not the third point, and let D₁₂₃ be the set of members that contain C. Put d_i = |D_i|, n₁ = d₁ + d₂ + d₃, n₂ = |D₁₂| + |D₁₃| + |D₂₃| and n₃ = |D₁₂₃|. Below, i, j, m are the numbers 1, 2, 3 in any order.

Every D_i is nonempty, because otherwise the other two points would meet every nonempty member. The union of a member of D_i and a member of D_m contains c_i and c_m but not c_j, so it lies in D_im. Hence |D_im| ≥ 1. The union of all members contains C, so n₃ ≥ 1.

## The criterion

**Lemma 1.** For an admissible C, f(c_i) + f(c_m) = N′ + |D_im| + n₃ − d_j.

*Proof.* In f(c_i) + f(c_m) the members of D_j are counted 0 times, the members of D_im and D₁₂₃ twice, and all other nonempty members once. ∎

**Proposition 2.** Let C be admissible. If d_j < |D_im| + n₃ for at least one j, then c_i or c_m is a Frankl point. This holds in particular in each of these cases.

- (a) d_j ≤ n₃.
- (b) Call a member x of D_j *paid* if some member y of D₁₂₃ has x as the union of all members of D_j inside y. Fewer than |D_im| members of D_j are not paid.
- (c) Some member w that contains c_i and c_m makes the map x ↦ x ∪ w one-to-one on D_j.

*Proof.* By Lemma 1 the sum is at least N′ + 1 = N, so one of the two frequencies is at least N/2. In case (a), |D_im| ≥ 1 gives d_j < |D_im| + n₃. In case (b), one y can pay for only one x, so at most n₃ members are paid, and d_j < n₃ + |D_im|. In case (c) the images x ∪ w lie in D₁₂₃, so d_j ≤ n₃, which is case (a). ∎

*The boundary case.* The step |D_im| ≥ 1 is needed. If D_im could be empty and d_j = n₃, the sum would be only N′. That gives a frequency of at least N′/2, which is less than N/2, and it would not be enough when N′ is even. For an admissible C this cannot happen, as shown in the setting.

No bound on the breadth is used here. Lemma 1 is the usual count for two points; for two points that meet every nonempty member it is the argument of the source above.

**What is left.** A counterexample of breadth at most 3 must satisfy, for every admissible C and all three j at once,

d_j ≥ |D_im| + n₃.  (∗)

This is only a reformulation: by Lemma 1, (∗) says that no two points of C have frequencies adding up to more than N′. It shows that an argument which handles one single class D_j is already enough. The question is whether some admissible C violates (∗).

## An extension that uses the smallest n₁

**Theorem 3.** Let C be an admissible set for which n₁ is smallest among all admissible sets. Suppose a point p ≠ c_j lies in every member of D_j. For a set D of members write D(p) for those that contain p and D(−p) for the others. If

|D_ij(p)| + |D_jm(p)| ≥ |D_i(−p)| + |D_m(−p)|,

then C contains a Frankl point. The condition holds in particular if there are w, w′ in D_j such that x ↦ x ∪ w is one-to-one on D_i(−p) and x ↦ x ∪ w′ is one-to-one on D_m(−p).

*Proof.* The members of D_j do not contain c_i or c_m, so p is not in C. Replace c_j by p. The set C′ = {c_i, p, c_m} meets every nonempty member, because the only members without c_i and c_m are those of D_j, and they contain p. So C′ is admissible. The members that contain exactly one point of C′ are those of D_i(−p), D_m(−p), D_j, D_ij(−p) and D_jm(−p). The members of D_im and D₁₂₃ contain at least two. Since n₁ is smallest for C,

d_i + d_m + d_j ≤ |D_i(−p)| + |D_m(−p)| + d_j + |D_ij(−p)| + |D_jm(−p)|.

Add the assumed inequality to this one and cancel. The result is d_i + d_m ≤ |D_ij| + |D_jm|. So d_i ≤ |D_jm| or d_m ≤ |D_ij|. Since n₃ ≥ 1, Proposition 2 applies to D_i or to D_m.

For the last sentence of the theorem, w contains c_j and p. So x ↦ x ∪ w maps D_i(−p) into D_ij(p), and x ↦ x ∪ w′ maps D_m(−p) into D_jm(p). ∎

Again no bound on the breadth is used.

## Two statements that are false

**Example A: an arbitrary admissible C is not enough.** It was already known that an admissible C can contain no Frankl point: §4 of the source above has a family with 20 members and breadth three. The following family has breadth 3 and violates the condition of Proposition 2 by any amount, for all three j at once.

Take n ≥ 1 and disjoint sets X, Y, Z with n points each, with their points in a fixed order. F consists of ∅ and all unions of the following sets, where a *beginning* is a set of the first few points.

- {c₁} ∪ Z ∪ (a beginning of X, possibly empty), and {c₁} ∪ Z ∪ X ∪ (a nonempty beginning of Y)
- {c₂} ∪ Y ∪ (a beginning of X, possibly empty), and {c₂} ∪ Y ∪ X ∪ (a nonempty beginning of Z)
- {c₃} ∪ X ∪ (a beginning of Y, possibly empty), and {c₃} ∪ X ∪ Y ∪ (a nonempty beginning of Z)

Each line is a chain of 2n + 1 sets, and the three chains are D₁, D₂, D₃.

- *Breadth at most 3.* Every nonempty member is a union of at most one set from each chain. The union of any four members is given by the largest set used from each chain, and these come from at most three of the four members. So one of the four lies in the union of the others.
- *C is admissible.* It meets every nonempty member. The sets {c₁} ∪ Z, {c₂} ∪ Y, {c₃} ∪ X are pairwise disjoint members, so no two points meet all of them.
- *The numbers.* A union of a set of D₁ and a set of D₂ contains Y ∪ Z, so it is determined by its part in X, which is any beginning of X. So |D₁₂| = n + 1, and in the same way |D₁₃| = |D₂₃| = n + 1. A union of three sets, one from each chain, contains X, Y and Z, so n₃ = 1. Altogether N = 1 + 3(2n + 1) + 3(n + 1) + 1 = 9n + 8.

So d_j − |D_im| − n₃ = n − 1 for all three j. Each point of C has frequency 4n + 4, which is less than N/2. This is not a counterexample to Frankl's conjecture. The set C does not have the smallest n₁: here n₁ = 6n + 3, while the smallest value is 3 (checked by the program for n ≤ 6). So the choice of C has to be used.

**Example B: n₂ ≥ n₁ is false for the best C.** Choose C with the smallest n₁ and, among these, with the largest n₃. If n₂ ≥ n₁ − 3(n₃ − 1), then the three inequalities (∗) cannot all hold, because their sum is n₁ ≥ n₂ + 3n₃. In many computer searches even n₂ ≥ n₁ held. It is false in general.

Take a ≥ 3 and points c₁, c₂, c₃, p₁, …, p_{a−1}, q₁, …, q_{a−1}, s₁, …, s_{a(a−1)}. Let K be the set of all points p, q and s. F consists of ∅ and all unions of the following sets.

- {c₁} ∪ (a beginning of p₁, p₂, …) and {c₁} ∪ (a beginning of q₁, q₂, …), both possibly empty
- {c₂} ∪ K and {c₃} ∪ K
- {c₂, c₃} ∪ (a beginning of s₁, s₂, …, possibly empty)

For a = 3, 4, 5, 6 the program confirms that the breadth is at most 3, that no two points meet every nonempty member, that {c₁, c₂, c₃} is the only best choice, and that these are the numbers:

| a | N | n₁ | n₂ | n₃ |
|---|---|---|---|---|
| 3 | 85 | 11 | 10 | 63 |
| 4 | 243 | 18 | 16 | 208 |
| 5 | 577 | 27 | 24 | 525 |
| 6 | 1189 | 38 | 34 | 1116 |

The rule for ties matters: in each of these families six other admissible sets have the same n₁ and a smaller n₃, and for them n₂ ≥ n₁. Proposition 2 settles these families easily, because n₃ is large.

## What is open

Is there, for every F of breadth at most 3 in which no two points meet every nonempty member, an admissible C that violates (∗) for some j? A natural candidate is a C with the smallest n₁. Computer searches found no failure for it. That is weak evidence: n₂ ≥ n₁ also passed such searches before Example B was built by hand.

A different partial result, on members that are unions of three independent members, is in [`full_members.md`](full_members.md).

## What was checked

- Lemma 1, Proposition 2 and Theorem 3 were proved by hand. Separate AI sessions read the proofs of Lemma 1 and Theorem 3 again and found no error.
- `three_point_sets/check_three_point_sets.py` builds both examples from the descriptions above and recomputes all numbers. It also tests Lemma 1 and Theorem 3 on small random families. It uses only the standard library and takes about a second.
- Search for earlier work on 31 December 2026: one web search, one alphaXiv search, and the source above, which was read in full. No statement of Theorem 3 or of the two examples was found. Lemma 1 is elementary and may well appear elsewhere.
