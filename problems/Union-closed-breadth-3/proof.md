# Breadth at most 3: at most five minimal members

All proofs in this folder were found and written by an AI system. They have not been checked by a mathematician.

## 1. Setting

F is a finite union-closed family of finite sets with ∅ ∈ F and F ≠ {∅}; N = |F|. Adding ∅ to a family makes the claim only stronger. The frequency of a point is the number of members that contain it. The goal is a point of frequency at least N/2.

A **minimal member** is a nonempty member with no smaller nonempty member inside it. Members are called **irredundant** if each of them has a private point, that is, a point that lies in none of the others. The **breadth** of F is the largest number of irredundant members. So breadth ≤ 3 means: among any four members, one lies in the union of the other three. The breadth equals the VC dimension of F.

**(1.1) Two points.** *If two points a, b hit every nonempty member, one of them has frequency at least N/2.* (Known.) The frequencies add up to N − 1 plus the number of members that contain both. If a member contains both, the sum is at least N. Otherwise no member contains a or no member contains b, because of unions, and the other point lies in all N − 1 ≥ N/2 nonempty members.

**(1.2) Small hitting sets.** *Let h be a set of points and let C ⊆ h be a minimal set that hits all nonempty traces X ∩ h, for X in some collection of members. Then |C| is at most the breadth.* For each c ∈ C some member of the collection meets C only in c, by minimality. These members are irredundant.

**(1.3) Averages.** *Let p ≥ 0 be weights on the points with total mass m, and write p(X) for the mass of X. If Σ (2p(X) − m) > 0, summed over the nonempty members, then some point has frequency at least N/2.* The assumption says Σₑ p(e)·freq(e) > m(N−1)/2. So some frequency is greater than (N−1)/2, hence at least N/2.

If c is a random point, then p(X) = P(c ∈ X) is a weight function of mass 1. The weights below are sums of multiples of such functions.

**(1.4) Injections.** If V is a member and the part X ∩ V is prescribed, then X ↦ X ∪ V is injective on the members X with that part, because X = ((X ∪ V) \ V) ∪ (X ∩ V). This is used with X ∩ V = ∅, or with X ∩ V a fixed union of blocks. It does not matter whether members have further points outside the sets under discussion.

## 2. All minimal members but two share a point

**Theorem 1.** *Let V₁, V₂ ∈ F be nonempty and disjoint, and let c be a point outside V₁ ∪ V₂ that lies in every minimal member other than V₁ and V₂. Suppose there are probability measures p₁ on V₁ and p₂ on V₂ with pⱼ(X) ≥ 1/3 for every X ∈ F that meets Vⱼ. Then some point has frequency at least N/2.*

If F has breadth at most 3, such pⱼ always exist: take the uniform measure on a minimal set hitting all nonempty traces X ∩ Vⱼ. It has at most three points by (1.2). The number of minimal members is not restricted.

**Proof.** If no member contains c, every nonempty member contains V₁ or V₂, and (1.1) applies. Suppose some member contains c. Put mass 3/4 on c and mass 9/8 on each of p₁, p₂. The total is 3. Let

  v(X) = 2·( 3/4·[c ∈ X] + 9/8·p₁(X) + 9/8·p₂(X) ) − 3.

For j = 1, 2 say that X is of type 0, P or F at j if it misses Vⱼ, meets Vⱼ without containing it, or contains Vⱼ. This contributes 0, at least 3/4, or 9/4 to v(X). The point c contributes 3/2.

| type of X ≠ ∅ | c ∈ X | c ∉ X |
|---|---|---|
| (F,F) | 3 | 3/2 |
| (F,P), (P,F) | ≥ 3/2 | ≥ 0 |
| (P,P) | ≥ 0 | impossible |
| (F,0), (0,F) | 3/4 | −3/4 |
| (P,0), (0,P) | ≥ −3/4 | impossible |
| (0,0) | −3/2 | impossible |

The impossible entries: a nonempty X without c contains a minimal member without c, which is V₁ or V₂.

Now split the nonempty members into groups.

- *c ∈ X, type (P,0).* Pair X with X ∪ V₂, which is of type (P,F). The sum is at least −3/4 + 3/2 > 0. Different X have different partners by (1.4). Type (0,P) is treated in the same way, with partners of type (F,P).
- *Types (0,0), (F,0), (0,F), (F,F).* Put members with the same part outside V₁ ∪ V₂ into one group; it has at most four members. If a group contains any of the first three types, it also contains the member of type (F,F). With c, the sum is at least 3 − 3/2 > 0. Without c, it is at least 3/2 − 3/4 − 3/4 = 0.
- All remaining members have v(X) ≥ 0 and form groups of their own.

The union of all members contains c, V₁ and V₂, so its group has a positive sum. Hence Σ v(X) > 0 over the nonempty members, and (1.3) gives the claim. ∎

## 3. At most four minimal members

**Theorem 2.** *If F has breadth at most 3 and at most four minimal members, some point has frequency at least N/2.*

**Proof.** Every nonempty member contains a minimal member. So a set of points that hits all minimal members hits all nonempty members, and by (1.1) we may assume that no two points hit all minimal members. Then there are at least three of them.

*Three.* If two of them had a common point, it and a point of the third would hit all three. So they are pairwise disjoint. Take c in one of them and apply Theorem 1 to the other two.

*Four.* By breadth ≤ 3 they are not pairwise disjoint, so two of them, V₃ and V₄, have a common point c. The point c lies neither in V₁ nor in V₂, and V₁ and V₂ are disjoint; otherwise two points would hit all four. Apply Theorem 1. ∎

## 4. Five minimal members: reduction to 13 patterns

**Theorem 3 (computer-assisted).** *If F has breadth at most 3 and exactly five minimal members, some point has frequency at least N/2.*

Let V₁, …, V₅ be the minimal members. Again assume that no two points hit all of them. For a nonempty set I of indices, the points that lie in Vⱼ exactly for j ∈ I form an **atom** if there are any. The **pattern** of F is the collection of the sets I that occur.

If a point c lies in at least three of the Vⱼ, then it lies in exactly three, and the other two are disjoint and do not contain c; otherwise two points would hit all five. So Theorem 1 applies. What is left are the patterns in which every point lies in at most two of the five sets.

A pattern must satisfy three conditions: no Vᵢ lies in another Vⱼ; no two points hit all five; among any four of the Vⱼ one lies in the union of the other three. Up to renumbering, 286 patterns satisfy them, and in 13 of these every point lies in at most two of the five sets. The certificates described next were computed for all 286 patterns, so 273 of them are not needed. They serve as a check of Theorem 1.

## 5. Certificates

Fix a pattern. The **state** of a member X records for every atom whether X misses it (0), meets it without containing it (p), or contains it (F). The state of a nonempty member contains some Vⱼ, that is, it is F on all atoms of Vⱼ.

**Excluded states.** A state is excluded if every member with that state would be irredundant together with three of the Vⱼ. If X has an excluded state, X does not exist. If the state of X ∪ U is excluded for a union U of some of the Vⱼ, then X does not exist either.

**Weights.** Let h be a union of atoms. A random point c ∈ h is chosen by one of three rules. In all three, P(c ∈ X) = 1 if h ⊆ X.

1. c is uniform in a minimal set that hits all nonempty traces X ∩ h, X ∈ F. By (1.2), P(c ∈ X) ≥ 1/3 whenever X meets h.
2. Let y be one of the Vⱼ, disjoint from h, and let a be an atom inside y. Let C be a minimal set that hits the nonempty traces on h of the members disjoint from a. Then |C| ≤ 2: with three points in C there would be three members with private points in h and none in a, and together with y they would be four irredundant members. With c uniform in C, P(c ∈ X) ≥ 1/2 if X meets h and misses a.
3. Let y, z be two of the Vⱼ, both disjoint from h, with an atom a inside y \ z and an atom b inside z \ y. The nonempty traces on h of the members disjoint from a ∪ b form a chain: two such members with incomparable traces would be irredundant together with y and z. Take c in the smallest of these traces. Then P(c ∈ X) = 1 if X meets h and misses a and b.

(If the collection in rule 2 or 3 has no nonempty trace, c may be any point of h.)

A certificate consists of finitely many such choices with nonnegative masses of total 3. This gives a weight function p and a lower bound for v(X) = 2p(X) − 3 that depends only on the state of X.

**Payments.** Let U be a union of some of the Vⱼ and s a state that is 0 or F on each atom of U, and not F on all of them. By (1.4) the map X ↦ X ∪ U is injective on the members with state s. So every such X can receive a fixed amount from X ∪ U, and each member pays at most once for each pair (s, U).

**What is checked.** For every state that is not excluded, the lower bound for v plus the amounts received minus the amounts paid is at least 0. For the state that is F on all atoms it is positive. The member V₁ ∪ … ∪ V₅ has that state, so Σ v(X) > 0 over the nonempty members, and (1.3) gives a point of frequency at least N/2. ∎

`certificates.json.gz` has one certificate for each of the 286 patterns, with rational numbers. They were found by linear programming, and nothing about that search has to be trusted. `verify.py` and `independent_check.py` check them in exact arithmetic.

**Format.** `pattern` lists the atoms as bit masks: bit j − 1 stands for Vⱼ. States are strings over 0, p, F in the order of the atoms. In `options`, `p` is the mass, `h` the list of atoms (counted from 0), `rule` the rule, and `a`, `b`, `y`, `z` are as in section 5. An entry of `payments` is [indices of the Vⱼ in U, counted from 0; state of the receiver; state of the payer; amount]. The other fields come from a more general search format and are not needed.
