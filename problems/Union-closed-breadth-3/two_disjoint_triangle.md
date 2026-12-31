# Two disjoint members and a triangle

Notation and (1.1)–(1.4) are in `proof.md`. This is a condition for families that have two but not three pairwise disjoint minimal members. The proof was found and written by AI systems; two separate AI sessions have checked it, and no mathematician has.

## Statement

Let F have breadth at most 3. Let V₁, V₂ ∈ F be nonempty and disjoint, W = V₁ ∪ V₂, and suppose that every nonempty member meets W. If V₁ and V₂ are minimal members, this holds when no three minimal members are pairwise disjoint.

**Triangle.** Three members X₁, X₂, X₃, each meeting both V₁ and V₂, such that the sets Xᵢ ∩ W are pairwise disjoint. Put Pᵢ = Xᵢ ∩ V₁, Qᵢ = Xᵢ ∩ V₂ and Cᵢ = Xᵢ \ W.

**Two-point condition for a set S.** There are a, b ∈ S (possibly equal) such that every member that meets S contains a or b.

By the first section below, the triangle can be numbered so that C₁ ⊆ C₂ ⊆ C₃.

**Theorem 11.** *Suppose F has a triangle, all six sets Pᵢ, Qᵢ satisfy the two-point condition, and C₁ satisfies it too in the case ∅ ≠ C₁ and C₂ = C₃. Then some point has frequency at least N/2.*

V₁ and V₂ need not be minimal, points outside W are allowed, and the number of minimal members is not restricted.

## The parts

Among any four members one lies in the union of the other three.

- Take X₁, X₂, X₃, V₁. Each Xᵢ has a point of Qᵢ that lies in none of the other three. So V₁ ⊆ X₁ ∪ X₂ ∪ X₃, that is, V₁ is the disjoint union of P₁, P₂, P₃. In the same way V₂ is the disjoint union of Q₁, Q₂, Q₃.
- Take Xᵢ, Xⱼ, V₁, V₂, and let k be the third index. V₁ has a private point in Pₖ and V₂ has one in Qₖ. So Xᵢ or Xⱼ has none, which means Cᵢ ⊆ Cⱼ or Cⱼ ⊆ Cᵢ. Hence the Cᵢ can be ordered by inclusion.

So the ground set is divided into P₁, P₂, P₃, Q₁, Q₂, Q₃, A = C₁, B = C₂ \ C₁, C = C₃ \ C₂ and the rest R. Each of A, B, C and R may be empty. This gives eight cases, according to which of A, B, C are nonempty; R is always allowed.

## States

The state of a member says, for each part, whether the member is disjoint from it, contains a part of it, or contains all of it. For R it only says whether the member meets it. In the two cases where A carries weight, "a part of A" is split further, by the two points a, b of the two-point condition: only a, only b, or both but not all of A.

If the states of four members guarantee a private point for each of them, the four members cannot all belong to F. Applied to a member and three of V₁, V₂, X₁, X₂, X₃, this leaves a finite list of states. Applied to one, two or three states together with some of these five members, it shows that certain states do not occur together.

## Weights and payments

Put weight on the parts Pᵢ, Qᵢ, and also on A if A ≠ ∅ and C = ∅ (this is the case C₁ ≠ ∅, C₂ = C₃). The weight w of a part is placed as w/2 on each of its two points a, b, or as w on the point if a = b. So a member that meets the part gets at least w/2 from it, and a member that contains the part gets w. Let v(X) be twice the weight in X minus the total weight. By (1.3) it is enough that Σ v(X) > 0 over the nonempty members.

Let U be a union of some of V₁, V₂, X₁, X₂, X₃, and let Y be a nonempty member such that every part of U is either contained in Y or disjoint from Y. Then Z = Y ∪ U is a member, and Z may pay an amount to Y that depends only on the two states. The parts that were added are contained in Z, and Z together with the set of added parts determines Y. So each payment is made at most once.

A certificate consists of weights for which such payments exist, with every state left at v ≥ 0 and the state of V₁ ∪ V₂ ∪ X₁ ∪ X₂ ∪ X₃ left strictly positive. This member belongs to F, so the sum is positive.

Sometimes one set of weights does not serve all states. Then we split into cases: given one or two states, either one of them does not occur in F, or all of them occur, and then no state that is incompatible with them does. If a state Z = Y ∪ U does not occur, neither does Y.

## Result of the search

| nonempty parts among A, B, C | states | leaves |
|---|---|---|
| none | 498 | 1 |
| C | 1016 | 1 |
| B, C | 1926 | 1 |
| A, C | 1822 | 1 |
| A, B, C | 3724 | 1 |
| B | 942 | 6 |
| A, B | 2806 | 5 |
| A | 1770 | 19 |

In the first five cases equal weights on the six parts Pᵢ, Qᵢ are enough and no case split is needed. This proves Theorem 11. ∎

## What is not covered

Two samples of random families were looked at: breadth at most 3, two but not three disjoint minimal members, no two points that hit all nonempty members, and no pair of minimal members to which Theorem 5 applies. V₁ and V₂ were always taken to be minimal. In the first sample 315 of 347 families satisfied the assumptions of Theorem 11. In 9 there were triangles, but some part needed three points. In 23 there was no triangle. In the second sample, of 331 families, all but 5 also satisfy one of the other results (at most five minimal members, Theorem 1, Theorem 4 with a minimal member, or Theorem 8), and Theorem 11 settles 4 of these 5. So in small random families Theorem 11 adds little to the other results. These are samples and not a classification.

## Check

`triangle/certificates.json` contains the weights and the case splits. `triangle/check_triangle.py` lists the states from the breadth condition, checks that the splits are complete, and decides the existence of the payments in every leaf by an integer maximum flow.

```
cd problems/Union-closed-breadth-3/triangle
python3 check_triangle.py certificates.json     # about 10 seconds, standard library only
```

The proof was first found with another program, by a separate AI session, with other case splits (83 leaves instead of 35). It has the same eight numbers of states. In that session's test with random families, every member had a state on the list and no excluded combination of states occurred.
