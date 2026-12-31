# Breadth at most 2: two points with average frequency two thirds

[← Back to the overview](README.md)

**Status, 31 December 2026.** The proof is by hand. No mathematician has checked it. It says nothing new about breadth 3, and Frankl's conjecture for breadth at most 2 was already known; the point is the better constant.

Throughout, F is a finite union-closed family of finite sets with ∅ ∈ F and at least one nonempty member. N is the number of members and m = N − 1 the number of nonempty members. For a point x, f(x) is the number of members that contain x. F has breadth at most 2 if among any three members one lies in the union of the other two. Equivalently, there are no three members X₁, X₂, X₃ and points x₁, x₂, x₃ such that xᵢ lies in Xᵢ and in neither of the other two ("private points"). A transversal is a set of points that meets every nonempty member.

**Theorem 12.** Let F have breadth at most 2, and suppose that no point lies in all nonempty members.

1. Some transversal {a, b} has f(a) + f(b) ≥ 4m/3.
2. Let {a, b} be a transversal such that f(b) ≥ f(x) for every transversal {a, x}. Then at least as many members contain both a and b as contain a but not b. In particular f(b) ≥ N/2.

The constant 4/3 in part 1 cannot be improved, for any m divisible by 3.

**Corollary 13.** If F has breadth at most 2 and no point lies in all nonempty members, then some point lies in at least 2m/3 of the members.

For m ≥ 3 this is at least N/2, so it contains Frankl's conjecture for these families (m is never 1 or 2 here: without a common point there are two incomparable members, and their union is a third). If some point does lie in all nonempty members, its frequency is m ≥ N/2.

## Proof

**Two-point transversals exist.** Let T be a transversal with no smaller transversal inside it. For each t in T some nonempty member meets T only in t. These members have private points, so |T| ≤ 2. No single point is a transversal, so |T| = 2.

**Notation.** For a transversal {a, b} let A, B, G be the sets of members that contain only a, only b, and both. Then m = |A| + |B| + |G| and f(a) + f(b) = |A| + |B| + 2|G|, so

|A| + |B| = 2m − f(a) − f(b).  (1)

A and B are not empty, because neither point lies in all nonempty members.

**Main claim.** Let {a, b} be as in part 2. Then |G| ≥ |A|.

Let I be the intersection of all members in B. It contains b and not a.

*Step 1: Y ∪ I is in F for every Y in A.* Let X, X′ be in B. One of Y, X, X′ lies in the union of the other two. It is not Y, since a is in Y only. So X ⊆ Y ∪ X′ or X′ ⊆ Y ∪ X. Hence the sets Y ∪ X with X in B form a chain. Let Z be the smallest of them. A point of Z outside Y lies in Y ∪ X, and so in X, for every X in B; hence it lies in I. Thus Z ⊆ Y ∪ I. The other inclusion is clear, so Y ∪ I = Z is in F.

*Step 2.* For x in I let A_x be the set of Y in A that contain x, and G^x the set of X in G that do not contain x. Then |G^x| ≥ |A_x|. For x = b both are empty. For x ≠ b, the pair {a, x} is a transversal, because every member without a that is not empty lies in B and so contains x. The members that contain exactly one of a and x are those in A but not in A_x, those in G^x, and all of B. By (1) and the choice of b, this number is at least |A| + |B|:

|A| − |A_x| + |G^x| + |B| ≥ |A| + |B|.

*Step 3.* Let x, y be in I such that neither of A_x and A_y contains the other. Then G^x and G^y are disjoint. Otherwise take Y in A_x but not in A_y, Y′ in A_y but not in A_x, and X in both G^x and G^y. Among these three members, x is only in Y, y is only in Y′, and b is only in X. This contradicts breadth at most 2.

*Step 4.* Take the sets A_x with x in I that are maximal under inclusion, each of them once, and let x₁, …, x_r be points that give them. A member Y of A that meets I lies in some A_{xᵢ}. By Step 2 there are at most Σ|A_{xᵢ}| ≤ Σ|G^{xᵢ}| of these, and by Step 3 the sets G^{xᵢ} are pairwise disjoint. None of their members contains I. A member Y of A that does not meet I is sent to Y ∪ I, which by Step 1 is a member in G that contains I. This map is injective, since Y = (Y ∪ I) \ I. So the two kinds of members of A are paid for by disjoint parts of G, and |A| ≤ |G|. ∎

**Part 2.** The first statement is the main claim. For the second, 2f(b) − N = 2|B| + 2|G| − (|A| + |B| + |G| + 1) = (|B| − 1) + (|G| − |A|) ≥ 0.

**Part 1.** Choose the transversal {a, b} with f(a) + f(b) as large as possible. Then b is a best partner for a, and a is a best partner for b. The main claim gives |G| ≥ |A| and, with the roles exchanged, |G| ≥ |B|. So |A| + |B| + |G| ≤ 3|G|, that is |G| ≥ m/3, and f(a) + f(b) = m + |G| ≥ 4m/3. ∎

**The constant is best possible.** Let k ≥ 1, let y₁, …, y_{k−1} be further points, and Pᵢ = {y₁, …, yᵢ} for 0 ≤ i ≤ k − 1. Let F consist of ∅ and all sets {a} ∪ Pᵢ, {b} ∪ Pᵢ and {a, b} ∪ Pᵢ. This is union-closed with m = 3k. The breadth is at most 2: two members with the same trace on {a, b} are nested, and among three members with the traces {a}, {b} and {a, b} neither a nor b is a private point, and only one member can have a private point among the yᵢ, because the sets Pᵢ are nested. The sets {a} and {b} are members, so {a, b} is contained in every transversal and is the only one with two points. Here f(a) = f(b) = 2k, so f(a) + f(b) = 4k = 4m/3.

For k = 1 this is the family of all subsets of {a, b}, where the largest frequency is 2 = 2m/3. So the constant 2/3 in Corollary 13 cannot be improved for all m at once. For larger k the point y₁ lies in 3k − 3 members, so these examples do not show that 2/3 is best possible for large m. We do not know the best constant for large m.

## What was known

- That a point of frequency at least N/2 exists for breadth at most 2 is due to Joshi and Waphare (*Frankl's conjecture for a subclass of semimodular lattices*, Categ. Gen. Algebr. Struct. Appl. 11, 2019). Their proof uses only that the top element is a join of two join-irreducible elements.
- [Wu and Peng](https://github.com/zxcipo753/union-closed-vc-two-and-pair-record-entropy-barriers) (December 2026) show f(a) + f(b) ≥ N for a two-point transversal {a, b} that is minimal, and determine when the largest frequency is exactly N/2. [Dugongue/MathProofs](https://github.com/Dugongue/MathProofs/tree/main/FranklThreePointTransversals) has a short proof of the same bound N/2.
- [Asaka](https://github.com/Asaka-Astronage/frankl-union-closed/tree/main/two-point-avoidance/structural-quarter) (December 2026) proves a different statement about pairs for breadth at most 2: a most frequent point has a partner such that the number of members avoiding both, plus half the difference of the two frequencies, is at most N/4.

Theorem 12 was not found in these sources. arXiv and alphaXiv, OpenAlex, GitHub and the web were searched on 31 December 2026 for breadth two, VC dimension two, two-point transversals and the constants 2/3 and 4/3, also in the language of lattices. The search went by titles, abstracts and keywords, so work in other terms may have been missed. Rival's *Combinatorial inequalities for semimodular lattices of breadth two* (Algebra Universalis 6, 1976) was read in full. It treats a different question: for semimodular lattices of breadth at most two it compares the numbers and the widths of the sets of join-irreducible and meet-irreducible elements. It has no statement about how many elements lie above or below an irreducible element, so it neither contains nor implies Theorem 12. Zenodo and preprints.org were not searched directly.

## What was checked

`breadth_two/check_pairs.py` (Python, standard library only, about 10 seconds) tests both parts of Theorem 12, for every transversal pair they speak about, on all families of breadth at most 2 on at most four points and on random families on five to nine points, and tests the examples for k ≤ 8. This is a test for mistakes, not part of the proof.

```
cd problems/Union-closed-breadth-3
python3 breadth_two/check_pairs.py
```
