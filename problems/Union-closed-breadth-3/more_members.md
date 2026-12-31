# Any number of minimal members: sufficient conditions

Notation, (1.1)–(1.4) and Theorem 1 are in `proof.md`. Theorem 1 already allows any number of minimal members. Here are three more conditions; for three pairwise disjoint minimal members, `three_disjoint.md` has a stronger result, and `small_transversal_member.md` treats a member of at most five points that meets every member. None of them restricts the number of minimal members. Theorems 4 and 5 need no bound on the breadth.

## One member

**Theorem 4.** *Let V ∈ F be nonempty and p a probability measure on V such that p(X) ≥ 1/2 for every X ∈ F that meets V and does not contain it. Then some point of V has frequency at least N/2.*

**Proof.** X ↦ X ∪ V is an injective map from the members disjoint from V to the members containing V. The former have p(X) = 0 and the latter p(X) = 1, so these two classes together have average at least 1/2. All other members have p(X) ≥ 1/2. So Σ p(X) ≥ N/2 over all members, and the sum is the p-average of the frequencies of the points of V. ∎

## Two disjoint members

**Theorem 5.** *Let V₁, V₂ ∈ F be nonempty and disjoint, and pⱼ a probability measure on Vⱼ. Suppose that every nonempty X ∈ F containing neither V₁ nor V₂ satisfies*
- *p₁(X) + p₂(X) ≥ 1 if X meets both V₁ and V₂,*
- *pⱼ(X) ≥ 1/2 if X meets Vⱼ but not the other one.*

*Then some point of V₁ ∪ V₂ has frequency at least N/2.*

**Proof.** Let v(X) = p₁(X) + p₂(X) − 1.
- If X contains both, v(X) = 1. If X contains exactly one, v(X) ≥ 0. If X contains neither and meets both, v(X) ≥ 0.
- X contains neither, meets V₂ and misses V₁: v(X) = p₂(X) − 1 ≥ −1/2. The member Y = X ∪ V₁ has v(Y) = p₂(X) ≥ 1 − p₂(X), and it gives 1 − p₂(X) to X. Since X = Y \ V₁, it gives only once. The case with 1 and 2 exchanged is the same; there Y contains V₂ and not V₁, so no member gives in both cases.
- X ≠ ∅ misses both: v(X) = −1, and X receives 1 from X ∪ V₁ ∪ V₂. This is injective, and members containing both sets give nothing else.

After these payments every nonempty member has a balance of at least 0. The member V₁ ∪ V₂ has v = 1 and pays nothing, because the X it would pay is empty. So the sum of v over the nonempty members is positive, and (1.3) with total mass 2 gives the claim. ∎

## Three disjoint minimal members

In this section F has breadth at most 3, and V₁, V₂, V₃ are pairwise disjoint minimal members. There may be further minimal members. Theorem 7 in `three_disjoint.md` gives the conclusion without any further condition, with the help of a computer; Theorem 6 is the part proved by hand. Let K₀ be the set of nonempty members that contain none of V₁, V₂, V₃.

**Lemma.** *Every X ∈ K₀ lies in V₁ ∪ V₂ ∪ V₃ and meets at least two of V₁, V₂, V₃.*

**Proof.** Among V₁, V₂, V₃, X one lies in the union of the others. It is not Vⱼ: the other two are disjoint from it and X does not contain it. So it is X. If X met only Vⱼ, it would be a nonempty member properly inside the minimal member Vⱼ. ∎

For each j let Cⱼ ⊆ Vⱼ be a minimal set hitting all nonempty traces X ∩ Vⱼ, X ∈ F. By (1.2) it has at most three points. Call X ∈ K₀ **j-heavy** if |Cⱼ| = 3 and X contains exactly one point of Cⱼ.

**Theorem 6.** *Suppose that C₁, C₂, C₃ can be chosen so that for every j the j-heavy members have a common point in Vⱼ, or there are none. Then some point of V₁ ∪ V₂ ∪ V₃ has frequency at least N/2.*

**Proof.** Choose a probability measure pⱼ on Vⱼ. If |Cⱼ| ≤ 2, it is uniform on Cⱼ. If |Cⱼ| = 3, it has 1/4 on each point of Cⱼ and a further 1/4 on a common point of the j-heavy members (on any point of Vⱼ if there are none). Write hⱼ = pⱼ(X). Then
- (a) hⱼ ≥ 1/4 if X meets Vⱼ, because X meets Cⱼ;
- (b) hⱼ ≥ 1/2 if X ∈ K₀ meets Vⱼ: either |Cⱼ| ≤ 2, or X contains two points of Cⱼ, or X is j-heavy and gets 1/4 twice;
- (c) hⱼ = 1 if Vⱼ ⊆ X.

Let v(X) = 2(h₁ + h₂ + h₃) − 3, with total mass 3. Let Kᵢ, Kᵢⱼ, K₁₂₃ be the sets of members for which the Vⱼ inside X are exactly those with the listed indices. In what follows i, j, k are the three indices in some order.

*Payments.*
- (P1) X ∈ Kᵢ with X ∩ Vⱼ = ∅ receives 1/2 from X ∪ Vⱼ ∈ Kᵢⱼ.
- (P2) X ∈ K₀ with X ∩ Vₖ = ∅ receives 1 from X ∪ Vₖ ∈ Kₖ.

The sets are disjoint, so X ∪ Vⱼ contains no further Vₖ, and the unions lie in the classes stated. Both maps are injective by (1.4).

*Balances.*
- K₁₂₃: v = 3, and nothing is paid.
- Kᵢⱼ: v ≥ 1. It pays at most 1/2 to a member of Kᵢ and 1/2 to a member of Kⱼ.
- Kᵢ: v = −1 + 2hⱼ + 2hₖ. If X misses Vⱼ, it receives 1/2 for j by (P1); if X meets Vⱼ, then 2hⱼ ≥ 1/2 by (a). The same holds for k. So the balance before (P2) is at least 0. If X pays under (P2), then X = X′ ∪ Vᵢ with X′ ∈ K₀ and X′ ∩ Vᵢ = ∅. By the lemma X′ meets Vⱼ and Vₖ, so v(X) ≥ −1 + 1 + 1 = 1 by (b), and X pays 1 once.
- K₀: if X meets all three sets, v ≥ −3 + 3 = 0 by (b). Otherwise X meets exactly two by the lemma, v ≥ −3 + 2 = −1, and X receives 1 by (P2).

So every nonempty member has a balance of at least 0, and V₁ ∪ V₂ ∪ V₃ has 3. By (1.3) some point has frequency at least N/2. ∎

**Corollary.** *The conclusion holds if for each j the nonempty traces on Vⱼ of the members of K₀ have a common point; in particular if no union of two members of K₀ contains any of V₁, V₂, V₃.*

**Proof.** The first condition contains that of Theorem 6. For the second, let X, X′ ∈ K₀ and suppose X ∪ X′ contains none of the Vᵢ. For {i, j, k} = {1, 2, 3}, consider Vᵢ, Vⱼ, X, X′. Neither Vᵢ nor Vⱼ lies in the union of the others, so one of X, X′ lies in the union of Vᵢ, Vⱼ and the other one. Hence X ∩ Vₖ and X′ ∩ Vₖ are comparable. So the nonempty traces on Vₖ form a chain, and a point of the smallest one is common to all. ∎

## What is not covered

Breadth at most 3 stays open for families with six or more minimal members that satisfy none of the following: two points hit all nonempty members; the condition of Theorem 1; the condition of Theorem 4 or 5; three minimal members are pairwise disjoint (Theorem 7 in `three_disjoint.md`); some member with at most five points meets every nonempty member (Theorem 8 in `small_transversal_member.md`); the conditions of Theorem 11 in `two_disjoint_triangle.md`.

An earlier version of this section gave, as a family outside the first four conditions, the family of all unions of the six minimal members

{0,1,2}, {2,3,6}, {0,3,4}, {1,3,5}, {4,5,6}, {1,2,4,5}

together with ∅. It satisfies the fifth condition: the minimal member {2,3,6} meets every nonempty member. No family outside all six conditions is given here.
