# Three pairwise disjoint minimal members, breadth at most 3

**Theorem 7.** Let F be a finite union-closed family with ∅ ∈ F and N = |F|, in which among any four members one is contained in the union of the other three (breadth ≤ 3; this holds if the VC dimension is at most 3). Suppose F has three pairwise disjoint minimal members V_1, V_2, V_3 (minimal among the nonempty members). There may be any number of further members and elements. Then some element of V_1 ∪ V_2 ∪ V_3 lies in at least N/2 members.

The bound on the breadth is essential in this argument. Without it, three pairwise disjoint minimal members are reported to be as hard as the whole conjecture ([Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklDisjointMinima); not checked here).

This file does not depend on the other proofs in this folder. Theorem 6 in `more_members.md` is a special case with a proof by hand.

The proof is by hand except for two finite computations: `no_conflict_pair.py` (a SAT problem for each of ten sizes) and `check.cpp` (30 certificates, integer arithmetic).

## 1. Notation and three facts
For a member X put X_j = X ∩ V_j ("trace"). K_I is the set of members X with {i : V_i ⊆ X} = I, and K_0 the set of nonempty members containing no V_i. All unions of members are members.

**Fact 1.** For X ∈ K_0: X ⊆ V_1 ∪ V_2 ∪ V_3, and at least two traces are nonempty.
Among V_1, V_2, V_3, X no V_i is in the union of the others, so X is. If only X_i were nonempty, X would be a nonempty member properly inside V_i.

**Fact 2.** For X, X' ∈ K_0, the union X ∪ X' contains none or at least two of the V_i. If it contains none, X_k and X'_k are comparable for every k.
Let {i, j, k} = {1, 2, 3} and suppose X ∪ X' contains neither V_i nor V_j. Among V_i, V_j, X, X' neither V_i nor V_j is covered, so one of X, X' lies in the union of the other with V_i ∪ V_j. Hence X_k and X'_k are comparable and their union is not V_k. So X ∪ X' does not contain exactly one V_k; and if it contains none, this applies to every k.

**Fact 3.** Let D be a set and T a collection of members. If the traces X ∩ D, X ∈ T, contain no four (three, two) of which none is in the union of the others, then the nonempty traces have a hitting set with at most 3 (2, 1) points: a hitting set that is minimal under inclusion has, for each point c, a trace meeting it only in c.
- (a) This always holds with 3 points.
- (b) If a member A is disjoint from D and all X ∈ T miss a fixed point of A, two points suffice (add A to three members of T).
- (c) If A, B are disjoint from D and all X ∈ T miss a fixed point of A \ B and a fixed point of B \ A, one point suffices.

Let C_j be a hitting set, minimal under inclusion, of the nonempty traces on V_j. So |C_j| ≤ 3.

## 2. The basic argument
**Lemma 1.** Suppose there are probability measures p_j on V_j such that p_j(X) ≥ 1/4 for every member X with X_j ≠ ∅, and for X ∈ K_0 the sum p_1(X) + p_2(X) + p_3(X) is at least 1 if X has two nonempty traces and at least 3/2 if it has three. Then the theorem holds.

Proof. Let h_j = p_j(X), v(X) = 2(h_1 + h_2 + h_3) − 3.
- X ∈ K_i with X_j = ∅ takes 1/2 from X ∪ V_j ∈ K_ij. A member of K_ij gives at most 1 in total, and v ≥ 1 there. For X ∈ K_i we have v(X) = −1 + 2h_j + 2h_k, and each of j, k contributes at least 1/2, by 2h ≥ 1/2 or by the payment.
- X ∈ K_0 with X_k = ∅ and v(X) < 0 takes −v(X) ≤ 1 from Y = X ∪ V_k. Y is in K_k because V_k is disjoint from V_i and V_j; v(Y) = v(X) + 2 ≥ −v(X), and Y gives nothing else, as its other two traces are nonempty.
- X ∈ K_0 with three nonempty traces has v ≥ 0. Members of K_123 have v = 3 and give nothing.

Each payment X → X ∪ W has X = (X ∪ W) \ W, so it is injective. All balances are ≥ 0 and V_1 ∪ V_2 ∪ V_3 keeps 3. So Σ v(X) > 0 over the nonempty members, that is Σ_e p(e)·freq(e) > 3(N − 1)/2 with total weight 3, and some frequency is > (N − 1)/2. ∎

## 3. Reduction to a conflict pair
Call Z, Z' ∈ K_0 a **conflict pair** if all their traces are nonempty, Z ∩ Z' contains no point of C = C_1 ∪ C_2 ∪ C_3, and Z ∪ Z' misses a point of C.

**Lemma 2.** If K_0 has no conflict pair, measures as in Lemma 1 exist, supported on C with weight at least 1/4 on every point of C.

Proof. Every nonempty trace on V_j contains a point of C_j, so p_j ≥ 1/4 on C_j gives the first condition. The other conditions depend only on the contents (X ∩ C_1, X ∩ C_2, X ∩ C_3), X ∈ K_0. A content is empty at j iff X_j is, so at least two parts are nonempty. By Fact 2 two contents are nested in every coordinate, or their union contains at least two of the C_j. `no_conflict_pair.py` lists, for each of the ten size vectors, all contents and a finite list of weights (at most 216), and asks for a set of contents that satisfies these pair conditions, contains no conflict pair, and violates every weight in the list. The answer is UNSAT for all ten. ∎

**The conflict pairs.** Let Z, Z' be one. They have disjoint nonempty contents at each j, so they are not comparable, and by Fact 2 Z ∪ Z' contains two of the V_i, say V_2 and V_3, and not V_1, since it misses a point of C. That point is in C_1, so C_1 consists of one point of Z, one of Z' and one of neither, and C_2, C_3 are split between Z and Z'. Up to exchanging Z and Z', or V_2 and V_3, the numbers of points (in Z | in Z') are

| type | C_2 | C_3 |
|---|---|---|
| 0 | 1\|1 | 1\|1 |
| 1 | 1\|2 | 1\|1 |
| 3 | 1\|2 | 1\|2 |
| 4 | 1\|2 | 2\|1 |

(Type 2 is type 1 with V_2 and V_3 exchanged.) For each j the set Z ∩ Z' ∩ V_j may be empty or not. Up to the same exchanges this gives 6 + 8 + 6 + 6 = 26 patterns; `patterns.py` confirms that the certificates cover all of them. We call a conflict pair **tight** if it is of type 3 or 4 and Z ∩ Z' meets both V_2 and V_3, the two sets it covers. All other pairs are excluded in Section 4, one certificate for each pattern; the tight ones follow in Section 5.

## 4. Pairs that are not tight: one certificate for each pattern
Fix a pattern. The atoms are the single points of C and, for each cell of the Venn diagram of Z, Z' on V_j, the set of its other points. A cell containing a point of C may have no other point; then we add a twin of that point (an element lying in exactly the same members), which changes neither N, nor breadth, nor the hypotheses, and whose weight can be moved back to the point. A cell Z ∩ Z' ∩ V_j has no point of C and is present or absent according to the pattern.

The **state** of a member X says for each atom whether X contains none, some but not all, or all of it. `check.cpp` lists every state allowed by these conditions:
1. a nonempty trace contains a point of C_j;
2. X ∈ K_0: Fact 1, and Fact 2 with Z and with Z';
3. breadth ≤ 3 for X together with any three of V_1, V_2, V_3, Z, Z';
4. if X contains all or none of each atom of a union W of these five members, the state of X ∪ W is allowed.

A **certificate** has weights of total mass 3 (a nonnegative combination of single points of C and of uniform measures on hitting sets of traces on D, with D a union of atoms in one V_j) and payments. A hitting set for (a), (b), (c) of Fact 3 gives at least 1/3, 1/2, 1 of its mass to a member of the class whose trace on D is nonempty, and all of its mass to a member containing D. In (b), (c) the class is given by atoms outside D that X does not meet; A and B are unions of the five members. A payment goes from the state of X to the state of X ∪ W, W a union of the five members, where X contains all or none of each atom of W and not all of W. X can be recovered from X ∪ W and its state, and W lies in V_1 ∪ V_2 ∪ V_3, so points outside do not matter.

The checker verifies in integers that 2·(lower bound of the weight of X) − 3 plus what X receives minus what X gives is ≥ 0 for every state, and > 0 for V_1 ∪ V_2 ∪ V_3. As in Lemma 1 this gives an element of V_1 ∪ V_2 ∪ V_3 with frequency at least N/2.

There are 22 certificates here. Their names give the type and the cells: `S` stands for Z ∩ Z' ∩ V_j ≠ ∅, `PQ` for the two private cells, and `-` for "V_j ⊆ Z ∪ Z'". Types 0 and 1 (with 2) have all patterns: 6 and 8. Types 3 and 4 have the patterns in which Z ∩ Z' misses V_2 or V_3: 4 each. (Exchanging V_2 and V_3 for type 3, and in addition Z and Z' for type 4, turns "meets only V_2" into "meets only V_3".)

So a counterexample to the theorem has a conflict pair, for every choice of C_1, C_2, C_3, and all its conflict pairs are tight.

## 5. Tight pairs
Suppose all conflict pairs are tight. Among all of them, with V_1 denoting the set not covered by Z ∪ Z', choose one with |Z ∩ V_1| + |Z' ∩ V_1| minimal and then |Z| + |Z'| minimal. Twins as in Section 4 are added after this choice; conditions 5 and 6 below only speak of inclusions and of nonempty intersections, so twins do not affect them. Two more conditions on states follow; the checker applies them when the last line of the file starts with 1.

5. If X ∈ K_0 forms a conflict pair with a known member W, then X ∪ W misses a point of C in exactly one V_k, and X meets W in the other two.
6. X cannot replace Z' (or Z): if X forms a conflict pair with Z that misses a point of C_1, then X ∩ V_1 is not properly inside Z' ∩ V_1; and if the two are equal, X is not properly inside Z'.

Three cases are closed by one certificate each: `sss3`, `sss4` (Z ∩ Z' meets V_1 too, types 3 and 4) and `t4` (Z ∩ Z' misses V_1, type 4).

Left is type 3 with Z ∩ Z' ∩ V_1 = ∅. Write R for V_1 \ (Z ∪ Z') without its point of C, and S_j = Z ∩ Z' ∩ V_j for j = 2, 3. Consider the following types of members of K_0; in all of them X contains a nonempty proper part of S_2 and of S_3, and does not contain the point of C in V_1 \ (Z ∪ Z').
- **a:** X contains Z' \ Z, is disjoint from Z \ Z', and contains a nonempty proper part of R.
- **c:** the same with all of R.
- **b:** X contains Z \ Z', is disjoint from Z' \ Z, and contains a nonempty proper part of R.
- **d:** X is disjoint from V_1 and from Z \ Z', and contains Z' ∩ (V_2 ∪ V_3) \ Z.

Cases:
- No member has type a, b, c or d: certificate `root3`.
- Some member has type a or c. Let Y be one with Y ∩ (S_2 ∪ S_3) minimal under inclusion, and minimal under inclusion among those of the same type and the same part. Certificates `a` and `c`, by the type of Y.
- No member has type a or c, some member has type b. Choose Y in the same way among the members of type b. Certificate `b`.
- No member has type a, b or c, some member has type d. Let Y be a minimal one. Certificate `d`.

In the last three cases Y is a sixth known member. The atoms are the cells of the Venn diagram of Z, Z', Y, and the conditions 2 to 5, Fact 3 and the payments use Y as well. A cell of Z, Z' that Y divides has two nonempty parts, so no twin is needed there. The checker also applies the choice of Y and the excluded types, which are written in the last line of the file.

All 30 certificates are accepted, which proves the theorem. ∎

## 6. Tests and how to run
The state lists were compared with real families: about 180,000 members of random families with a conflict pair (22 patterns without the extremal choice) and about 990 members of 12 families in which all conflict pairs are tight of type 3 or 4 (conditions 5 and 6). Every member had an allowed state. An earlier version of the search program failed this test and was corrected.

`second_check.cpp` was written by a separate AI session. It states the conditions in another form, accepts all 30 certificates, and finds the same number of states as `check.cpp` for each of them. That session also compared its lists with about 14 million members of random families for ten of the patterns, among them `sss3`, `sss4`, `t4` and `root3`; no member was missing.

The programs are in `three_disjoint/`. From that folder:

```
pip install python-sat
python3 no_conflict_pair.py                          # Lemma 2, under a second
python3 patterns.py                                  # the list of patterns is complete
g++ -O2 -std=c++17 -o check check.cpp
for f in certificates/*.txt; do ./check "$f"; done   # 30 lines ending in OK, about a minute
g++ -O3 -std=c++17 -o second_check second_check.cpp
for f in certificates/*.txt; do ./second_check "$f"; done
```
