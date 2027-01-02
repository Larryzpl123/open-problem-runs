# Proofs

[← Overview](README.md)

**Partial result, 2 January 2027. No mathematician has checked these proofs.**

Notation is as in the overview. We write f_F and m_F when the family matters, L(F) for the sum of 1/m_F(X, Y) over unordered pairs of different members of F, and L(F) = 0 for a single member. Conjecture H says L(F) ≤ |F| − 1.

**Equality cases.** *Chains* X_1 ⊂ … ⊂ X_N: the best point separating X_i from a larger member lies in X_{i+1} but not in X_i and has frequency N − i. The N − i pairs in which X_i is the smaller member contribute 1 together, and i runs from 1 to N − 1. *Power sets* of n points: every frequency is N/2, so the sum is N(N−1)/2 · 2/N.

## 1. Distributive lattices

**Theorem 1.** If F is union-closed and its inclusion order is a distributive lattice, then L(F) ≤ |F| − 1.

**First case: F is closed under union and intersection.** Delete the points that lie in all members or in none, and keep one of any set of points that lie in the same members. This changes neither N nor any m(X, Y). Now F is the family of all down-sets of a partial order P on the points, where i is below j if every member containing j contains i, and a point strictly below another has a strictly larger frequency. We use induction on N. For N ≥ 2 let c be a minimal point of P, let G be the members containing c and K the others, a = |G|, b = |K|. Both are at least 1, and X ↦ X ∪ {c} maps K into G.

*(a) Mixed pairs.* A member of G and a member of K are separated by c, so m_F ≥ a. The ab mixed pairs contribute at most b.

*(b) Other pairs.* Order the points other than c by decreasing f_G, and put the lower point first when f_G is equal. For a pair inside G or inside K let i be the first point in this order that separates it. Then m_F ≥ f_F(i) = f_G(i) + f_K(i). Let P_G(i) and P_K(i) be the numbers of pairs inside G and inside K whose first separating point is i. Inside G the first separating point has the largest f_G, so the sum of P_G(i)/f_G(i) over i is L(G). Hence

L(F) ≤ b + Σ_i (P_G(i) + P_K(i)) / (f_G(i) + f_K(i)).  (1)

*(c) Claim:* P_K(i) · f_G(i) ≤ P_G(i) · f_K(i) for every i.

If f_K(i) = 0, then no pair in K is separated by i and both sides are 0. Otherwise, for X in G with i ∈ X let d(X) be the number of Y in G with i ∉ Y that agree with X on all points before i. Then P_G(i) is the sum of d(X) over these X.

*d is increasing.* The order is a linear extension of P without c. Let X ⊆ X′ both contain i, and let T ⊆ T′ be their points before i. If Y is counted by d(X), then Y ∪ T′ is a down-set that misses i, its points before i are T′, and its points after i are those of Y. So Y ↦ Y ∪ T′ is injective into the members counted by d(X′).

*Comparison of averages.* Let G_i be the members of G containing i. It is closed under union and intersection, so it is a distributive lattice. The sets X ∪ {c} with X ∈ K and i ∈ X are the members of G_i that contain no point above c, and these form a down-set D of G_i. By the Harris–FKG inequality for the uniform law on G_i, the average of the increasing function d over D is at most its average over G_i. If X ∈ K contains i, then Y ↦ Y ∪ {c} maps the members of K that miss i and agree with X before i injectively into the members counted by d(X ∪ {c}). So

P_K(i)/f_K(i) ≤ average of d over D ≤ average of d over G_i = P_G(i)/f_G(i),

which is the claim.

*(d) Conclusion.* By the claim each quotient in (1) is at most P_G(i)/f_G(i). So L(F) ≤ b + L(G), and L(G) ≤ a − 1 by induction. Together L(F) ≤ N − 1.

**General case.** Let j be a join-irreducible element of the lattice F other than the smallest. In a finite distributive lattice j is join-prime: if j ≤ Y ∨ Z, then j ≤ Y or j ≤ Z. So the union M_j of all members that do not contain j as a subset does not contain j either. Choose a point i_j in j but not in M_j. Then i_j ∈ X exactly when j ⊆ X. Restricting all members to the points i_j gives different sets for different members, because each member is the join of the join-irreducible elements below it. It turns joins into unions and meets into intersections. The restricted family is covered by the first case. The chosen points keep their frequencies, and the other points can only raise m(X, Y), which lowers L. ∎

## 2. Products

**Theorem 2.** Let F and F′ live on disjoint ground sets and let F × F′ be the family of all unions X ∪ X′. Then L(F × F′) ≤ |F′| · L(F) + L(F′). So if Conjecture H holds for F and F′, it holds for F × F′.

*Proof.* In the product a point of F has |F′| times its frequency in F, and the other way round. Pairs of members of the product that differ in the first part: each pair in F comes from |F′|² of them, and for each of these m ≥ |F′| · m_F. They contribute at most |F′| · L(F). Pairs that agree in the first part: each pair in F′ comes from |F| of them, and m = |F| · m_{F′}. They contribute L(F′). Under Conjecture H the total is at most |F′|(|F| − 1) + |F′| − 1 = |F||F′| − 1. ∎

## 3. From H to L

**Theorem 3.** If Conjecture H holds for all union-closed families, so does Conjecture L.

*Proof.* Let F have N members and largest member V. Take a set W of new points, M = 2^|W|, and let F⁺ consist of the members of F and all sets V ∪ U with U ⊆ W. It is union-closed and has N + M − 1 members. A point i of F that is not in all members now has frequency f(i) + M − 1, and a new point has frequency M/2. Apply Conjecture H to F⁺.

- Pairs of sets V ∪ U: M(M−1)/2 pairs, each contributing 2/M. Total M − 1.
- A member X ≠ V of F against the M sets V ∪ U: the separating points of largest frequency are missing points of X in V, since f(i) + M − 1 > M/2. Total M / (t(X) + M − 1).
- Two members of F other than V: each pair contributes 1/M + O(1/M²), with the constant depending on F only.

So M − 1 + Σ_X M/(t(X) + M − 1) + (N−1)(N−2)/(2M) + O(1/M²) ≤ N + M − 2. Since M/(t + M − 1) = 1 − (t − 1)/M + O(1/M²), this gives Σ_X (t(X) − 1) ≥ (N−1)(N−2)/2 − O(1/M). Let M grow: Σ_X t(X) ≥ (N−1)(N−2)/2 + N − 1 = N(N−1)/2. ∎

*L implies Frankl's conjecture:* if all frequencies were below N/2, the sum of t(X) over the N − 1 members X ≠ V would be below N(N−1)/2.
