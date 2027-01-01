# Three-point hitting sets that cannot be exchanged

[← Breadth at most 3](README.md)

**Partial result, 1 January 2027. Frankl's conjecture for breadth at most 3 is still open, and this note does not settle it. No mathematician has checked the proof.**

Let F have breadth at most 3, and let three points meet every nonempty member while no two points do. This note shows that F satisfies Frankl's conjecture unless two of the three points can be exchanged for two new points. So in a counterexample every such set of three points can be exchanged in this way.

**How much this covers.** Only a side case. Lemma 5 below gives many other three-point sets that meet every nonempty member, in every family considered here: one for each point of each minimal member. The main difficulty is to show that some such set contains a point of frequency at least N/2, and nothing is proved about that here.

## Setting

The notation is that of [Three points that meet every member](three_point_sets.md). F is a finite union-closed family with ∅ ∈ F. N = |F|, and N′ = N − 1 is the number of nonempty members. For a point p, f(p) is the number of members that contain p, and p is a *Frankl point* if f(p) ≥ N/2. Breadth at most 3 means: among any four members, one lies in the union of the other three. Four members are *independent* if each of them has a *private* point, that is, a point that is in none of the other three. So a family of breadth at most 3 has no four independent members.

C = {c₁, c₂, c₃} is *admissible*: it meets every nonempty member, and no two points do. D_i, D_ij, D₁₂₃, d_i and n₃ are as in that note. Put

m₁ = d₁ − |D₂₃| − n₃, m₂ = d₂ − |D₁₃| − n₃, m₃ = d₃ − |D₁₂| − n₃.

By Proposition 2 there, C contains a Frankl point if one of m₁, m₂, m₃ is negative.

An *exchange pair* for C is a pair {p, q} of points outside C such that {c_i, p, q} meets every nonempty member for at least one i.

**Theorem 1.** Let F have breadth at most 3 and let C be admissible. If C has no exchange pair, then F has a Frankl point.

**Corollary 2.** In a counterexample to Frankl's conjecture with breadth at most 3, every admissible set has an exchange pair.

The corollary does not settle the conjecture for breadth at most 3, because nothing is proved here about the frequencies of the two new points.

Without the bound on the breadth, m₁, m₂, m₃ ≥ 0 is possible although C has no exchange pair. Here is an example with N′ = 187. Take C and nine more points in three blocks R₁, R₂, R₃ of three points, and let P be the set of the nine points. For each r, take the sets P \ R_r, (P \ R_r) ∪ {a} with a ∈ R_r, and P \ {a, a′} with a and a′ in the two blocks other than R_r. Add to each of them one point of C in two ways: c₁ or c₂ if r = 1, c₁ or c₃ if r = 2, c₂ or c₃ if r = 3. F consists of all unions. It has four independent members, and it is not a counterexample to Frankl's conjecture. The program below checks these statements.

## Step 1: the property that is used

**Lemma 3.** Let F have breadth at most 3 and let C be admissible without an exchange pair. Then the following holds.

> (P) For every i and every member w that contains c_i, there is a nonempty member u that does not contain c_i and satisfies u ⊆ w ∪ C.

*Proof.* Suppose that (P) fails for i and w. Then every nonempty member without c_i has a point outside w ∪ C. Let H be a smallest-by-inclusion set of points outside w ∪ C that meets every nonempty member without c_i. Such members exist, because {c_i} does not meet every nonempty member, so H is not empty. For each h ∈ H there is a member u_h without c_i such that u_h ∩ H = {h}. The point h is private for u_h, and c_i is private for w, in the family made of w and all u_h. So |H| + 1 ≤ 3.

The set {c_i} ∪ H meets every nonempty member. If |H| = 1, two points would meet every nonempty member, which is excluded. So |H| = 2, and H is an exchange pair, a contradiction. ∎

The rest of the proof uses only (P), the bound on the breadth, and the admissibility of C.

## Step 2: types

The *trace* of a nonempty member u is the set u \ C. It can be empty. For a trace X let T(X) be the set of all S ⊆ {1, 2, 3} such that X ∪ {c_s : s ∈ S} is a nonempty member. We write 12 for {1, 2}, and so on. No S in T(X) is empty, because C meets every nonempty member. F is union-closed, so:

(1) If X′ ⊆ X are traces, S′ ∈ T(X′) and S ∈ T(X), then S ∪ S′ ∈ T(X).

With X′ = X this says that T(X) is closed under unions.

(2) If i ∈ S for some S ∈ T(X), then there are a trace X′ ⊆ X and a set S′ ∈ T(X′) with i ∉ S′. This is (P).

Two consequences:

- (3) If Y is a trace that contains no smaller trace, then for every i that occurs in some set of T(Y) there is a set in T(Y) without i.
- (4) If {i} ∈ T(X), then T(X) contains a set that contains i and has at least two elements. To see this, take S′ from (2). It is nonempty, and {i} ∪ S′ ∈ T(X) by (1).

Let O be the set of traces X with 123 ∈ T(X). If X is not in O, then T(X) contains at most one of 12, 13, 23, because the union of two of them is 123. By (4) it contains exactly one of them. Let A, B, E be the sets of traces outside O for which this is 12, 13, 23, in this order. So every trace lies in exactly one of A, B, E, O.

**Lemma 4.** Let X ∈ A, and let Y ⊆ X be a trace that contains no smaller trace. Then T(Y) = {1, 2, 12}. In the same way, T(Y) = {1, 3, 13} if X ∈ B, and T(Y) = {2, 3, 23} if X ∈ E.

*Proof.* Let X ∈ A. If some S′ ∈ T(Y) contained 3, then 12 ∪ S′ = 123 would be in T(X) by (1). So T(Y) ⊆ {1, 2, 12}. T(Y) is not empty, and by (3) neither 1 nor 2 lies in all of its sets. So it contains {1} and {2}, and then also 12. The other two cases are the same with the indices exchanged. ∎

We call such a Y an *A-bottom*, a *B-bottom* or an *E-bottom*. Every trace in A contains an A-bottom, and so on.

## Step 3: if m₁, m₂, m₃ ≥ 0, then A, B and E are all nonempty

For a statement Q let [Q] be 1 if Q is true and 0 if not. Then

m₃ = Σ_X ( [3 ∈ T(X)] − [12 ∈ T(X)] − [123 ∈ T(X)] ),

where the sum is over all traces, and m₁, m₂ have the corresponding form. Let s and t be the numbers of one-element and of two-element sets in T(X). The contribution of X to m₁ + m₂ + m₃ is

- s − 1 if X is in A, B or E. Here s ≤ 2, because three one-element sets would give 123 ∈ T(X).
- s − t − 3 if X ∈ O. This is negative: if s = 3 then t = 3, and s ≤ 2 gives s − t − 3 ≤ −1.

Let V be the union of all nonempty members without C. It is the largest trace, and V ∈ O.

Assume m₁, m₂, m₃ ≥ 0. If A, B and E are all empty, then m₁ + m₂ + m₃ < 0, a contradiction. Now suppose that exactly one or two of them are empty. By symmetry let E be empty. (Exchanging the indices 1, 2, 3 exchanges A, B and E.) Look at m₂ + m₃. The contribution of a trace is

- [2 ∈ T(X)] − 1 ≤ 0 if X ∈ A,
- [3 ∈ T(X)] − 1 ≤ 0 if X ∈ B,
- [2 ∈ T(X)] + [3 ∈ T(X)] − [12 ∈ T(X)] − [13 ∈ T(X)] − 2 ≤ 0 if X ∈ O.

Since m₂ + m₃ ≥ 0, every contribution is 0. For X = V this means that {2} and {3} are in T(V), while 12 and 13 are not. But A or B is nonempty. If A is nonempty, there is an A-bottom Y ⊆ V with {1} ∈ T(Y), and (1) gives {1} ∪ {2} = 12 ∈ T(V). If B is nonempty, there is a B-bottom Y ⊆ V with {1} ∈ T(Y), and (1) gives 13 ∈ T(V). Both are contradictions. So A, B and E are all nonempty.

## Step 4: each of D₁, D₂, D₃ has a common point outside C

Assume again m₁, m₂, m₃ ≥ 0, and let Y be an A-bottom. It exists by Step 3. Then Y ∪ {c₁} and Y ∪ {c₂} are members. Let z and z′ be in D₃. In the family Y ∪ {c₁}, Y ∪ {c₂}, z, z′ the points c₁ and c₂ are private. The four members are not independent, so one of z, z′ lies in the union of Y ∪ C and the other. Hence the sets z \ (Y ∪ C), for z ∈ D₃, form a chain under inclusion.

None of these sets is empty. Otherwise the trace of z would lie in Y. It would then be equal to Y, because Y contains no smaller trace, and {3} ∈ T(Y), which is false. So the smallest set of the chain contains a point r₃, and r₃ lies in every member of D₃. Also r₃ ∉ Y ∪ C.

In the same way a B-bottom gives a point r₂ ∉ C in every member of D₂, and an E-bottom gives a point r₁ ∉ C in every member of D₁.

The three points are different. An A-bottom Y contains r₁ and r₂, because Y ∪ {c₁} ∈ D₁ and Y ∪ {c₂} ∈ D₂. If r₁ = r₂ = r, then r lies in every member of D₁ and D₂. The point r₂ was chosen outside a B-bottom Y′, but Y′ ∪ {c₁} ∈ D₁ gives r ∈ Y′, a contradiction. The other two cases are the same.

## Step 5: counting

Let r(X) be the number of the points r₁, r₂, r₃ in X. A member with trace X contains the same r_i as X, and X belongs to |T(X)| nonempty members. So

(5) Σ_i (2f(r_i) − N′) = Σ_X |T(X)| · (2r(X) − 3).

If {i} ∈ T(X), then r_i ∈ X. So r(X) ≥ s. If X ∈ A, then X contains an A-bottom, and so it contains r₁ and r₂. So r(X) ≥ 2, and the same holds for X in B or E. Now compare each term on the right side of (5) with 3 times the contribution of X to m₁ + m₂ + m₃.

| X | s | term in (5) | 3 × contribution |
|---|---|---|---|
| A, B or E | 0, 1, 2 | at least s + 1 | 3(s − 1) |
| O | 0 | at least −3(t + 1) | −3(t + 3) |
| O | 1 | at least −(t + 2) | −3(t + 2) |
| O | 2 or 3 | positive | negative |

In the first row |T(X)| = s + 1, and s + 1 ≥ 3(s − 1) because s ≤ 2. In the rows for O, |T(X)| = s + t + 1, and the term in (5) is strictly larger than 3 times the contribution. Since V ∈ O,

Σ_i (2f(r_i) − N′) > 3(m₁ + m₂ + m₃).

## End of the proof of Theorem 1

If one of m₁, m₂, m₃ is negative, C contains a Frankl point by Proposition 2 of the earlier note. If not, Step 5 gives Σ_i (2f(r_i) − N′) > 0. So 2f(r_i) ≥ N′ + 1 = N for at least one i, and r_i is a Frankl point. ∎

## What is left

A counterexample of breadth at most 3 would need, for every admissible C, both m₁, m₂, m₃ ≥ 0 and an exchange pair {p, q}. If {c_i, p, q} meets every nonempty member, it is again admissible, so the same conditions hold for it. One way to finish would be to show that some exchange pair satisfies f(p) + f(q) ≥ N. This is open, and it is where the main difficulty lies: it is not a last small step. The next lemma shows that there is no shortage of three-point sets to choose from. It starts from a minimal member and not from a given C, so it does not replace Theorem 1: p and q may be points of C.

**Lemma 5.** Let F have breadth at most 3, and let no two points meet every nonempty member. Let a be a nonempty member that contains no smaller nonempty member, and let c ∈ a. Then there are points p and q outside a such that {c, p, q} meets every nonempty member.

*Proof.* A nonempty member u without c has a point outside a. Otherwise u ⊆ a, so u = a, but c ∈ a. Let H be a smallest-by-inclusion set of points outside a that meets every nonempty member without c. For each h ∈ H there is a member u_h without c such that u_h ∩ H = {h}. In the family made of a and all u_h, the point c is private for a and h is private for u_h. So |H| + 1 ≤ 3. The set {c} ∪ H meets every nonempty member, so it has at least three points, and |H| = 2. ∎

## Checks

`exchange_pairs_check.py` (Python 3, standard library only) builds a family with N′ = 50 and breadth 3 in which C is admissible, has no exchange pair, and A, B and E are all nonempty. It tests the statements of Steps 1 and 2, the common points of Step 4, and the comparison of Step 5 in this family. It also checks the example with N′ = 187 in the section Setting. In the family with N′ = 50, m₁, m₂, m₃ are negative. In the examples seen so far without an exchange pair and with breadth at most 3, the three numbers were never all nonnegative, so the last contradiction is supported by the proof only.

A second AI session derived the proof again, step by step, and found no error. It also tested Steps 1 to 5 with its own program on about 670,000 pairs of a family and an admissible C without an exchange pair. About 34,600 of them, all built around the family with N′ = 50, have A, B and E nonempty. There was no failure.

**Search for earlier answers (1 January 2027).** arXiv and alphaXiv, web search and GitHub were searched, and no earlier statement of Theorem 1 was found. Work in other terms may have been missed.
