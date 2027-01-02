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

## 4. Weaker forms that hold for every family

Logarithms are natural, h is the binary entropy, ψ = (3 − √5)/2 = 0.38196… and φ = 1 − ψ. Two known facts are used.

- *Fact 1.* A union-closed family with at least two members, in which no point lies in all members, has a point in at least a share ψ of them (Alweiss–Huang–Sellke, Chase–Lovett, Pebody and Sawin, after Gilmer).
- *Fact 2.* h(ab) ≥ (a h(b) + b h(a))/(2φ) for a, b in [0, 1] (the lemma behind Fact 1).

X is a uniformly random member and p_i = f(i)/N. Order the points by decreasing frequency, p_1 ≥ p_2 ≥ …, and let h_j be the entropy of "j ∈ X" given which of the points 1, …, j−1 lie in X. So Σ h_j = ln N.

*Fact 3.* Σ h_j p_j ≥ ψ ln N. This is Gilmer's argument: let Y be an independent copy of X. Given the past of both, j is missing from X with probability a and from Y with probability b, and a, b are independent with mean 1 − p_j. So ln N ≥ H(X ∪ Y) ≥ Σ E h(ab) ≥ Σ (1 − p_j) h_j/φ, and φ = 1 − ψ.

**Theorem 4.** For every union-closed F with N ≥ 2 members, Σ_{X≠V} t(X) ≥ (ψ − 1/(e ln N)) · N(N−1).

Conjecture L asks for 1/2 in place of ψ − 1/(e ln N).

*Proof.* Let g_j be the number of members that contain the points 1, …, j. Put G_j = (g_j − 1)/(N − 1) and R_j = H(X | the points 1, …, j)/ln N. Both fall from 1 at j = 0 to 0 at the last j. The member X counts with t(X) = f(j) when j is its first missing point, so

Σ t(X) / (N(N−1)) = Σ (G_{j−1} − G_j) p_j,  and  Σ h_j p_j / ln N = Σ (R_{j−1} − R_j) p_j.

Summation by parts gives for the difference of the two Σ_j (R_j − G_j)(p_j − p_{j+1}), with the last j left out. Here p_j − p_{j+1} ≥ 0, and these numbers add up to at most 1. The members that contain the points 1, …, j form one class of g_j = xN members, so R_j ≥ x ln(xN)/ln N = x − x ln(1/x)/ln N ≥ G_j − 1/(e ln N), because x ≥ G_j and x ln(1/x) ≤ 1/e. So the difference is at least −1/(e ln N), and Fact 3 finishes the proof. ∎

The same proof shows: if Σ h_j p_j ≥ ½ ln N holds for every union-closed family in the order of decreasing frequency, then Conjecture L holds up to the error 1/(e ln N).

**Theorem 5.** There is an absolute constant C such that the sum of 1/m(X, Y) over all pairs is at most C(N − 1) for every union-closed F.

Conjecture H says that C = 1 is allowed. The proof gives C = 10, with an integral evaluated numerically.

*Proof.* For 0 < u < 1 let T_u be the set of points with p_i > u, and let w_u(X) be the share of members that agree with X on T_u. Let Y be an independent copy of X and write m for m(X, Y)/N. Since 1/m = 1 + ∫_m^1 u^−2 du, and m ≤ u means that X ≠ Y agree on T_u,

E[1/m ; X ≠ Y] ≤ 1 + ∫_0^1 (E w_u − 1/N) u^−2 du.  (2)

*(a)* If w_u(X) > 1/N then w_u(X) ≤ min(1, u/ψ). The members that agree with X on T_u form a union-closed family with at least two members. By Fact 1, applied after deleting the points that lie in all of them, some point outside T_u lies in a share at least ψ of them, hence in a share at least ψ w_u(X) of F. This share is at most u.

*(b)* H(X | X on T_u) ≤ B(u) ln N with B(u) = min(1, min_{r ≥ 1} φ^r (1 − u)^{1 − 2^r}). Take 2^r independent copies of X and order the points so that T_u comes first. Given the past, the point i is missing from copy l with probability q_l; these are independent with mean 1 − p_i. Split the product of 2s factors into two halves a and b. By Fact 2 and symmetry E h(q_1 ⋯ q_{2s}) ≥ E[a] E[h(b)]/φ = (1 − p_i)^s E h(q_1 ⋯ q_s)/φ. Repeating this, E h(q_1 ⋯ q_{2^r}) ≥ φ^{−r} (1 − p_i)^{2^r − 1} E h(q_1). The entropy of the union of the copies is at most ln N and at least the sum of these numbers over i. Keep only the points outside T_u, where 1 − p_i ≥ 1 − u.

*(c)* Let M = min(1, u/ψ) and g = ln(N w_u(X)), so E g = H(X | X on T_u). By (a), g = 0 or g ≤ ln(NM). As (e^g − 1)/g increases, w_u − 1/N = (e^g − 1)/N ≤ g M/ln(NM). If NM < 2, then g = 0 always. So E w_u − 1/N ≤ M B(u) ln N/ln(NM) when NM ≥ 2, and it is 0 otherwise. For u < ψ and N u/ψ ≥ 2 we have ln N/ln(N u/ψ) ≤ 1 + log₂(ψ/u).

*(d)* Put this into (2). The part u > ψ gives at most 1/ψ − 1, so

E[1/m ; X ≠ Y] ≤ 1/ψ + (1/ψ) ∫_0^ψ B(u) (1 + log₂(ψ/u)) du/u.

The integral converges: for u ≤ 1/2 choose r with 2^r ≤ 1/u < 2^{r+1}; then (1 − u)^{1 − 2^r} ≤ e and φ^r ≤ (2u)^{0.69}. Numerically it is 5.562, so the right side is below 17.2. The sum over unordered pairs is N/2 times the left side, so at most 8.6 N ≤ 10(N − 1) for N ≥ 8. For N < 8 use m(X, Y) ≥ 1: the sum is at most N(N − 1)/2 < 4(N − 1). ∎

## 5. Stacks of small blocks

Let B_1, …, B_k be union-closed families on disjoint sets of points, with largest members V_1, …, V_k. Their *stack* consists of the members of B_1, the sets V_1 ∪ Z with Z in B_2, the sets V_1 ∪ V_2 ∪ Z with Z in B_3, and so on. It is union-closed.

**Theorem 6 (computer-assisted).** Conjecture H holds for every stack, of any height, whose blocks have at most five points each.

*Proof.* Let F be such a stack, B its lowest block with N_1 members and largest member V, and F′ the family of the members of F that contain V. Write w = |F′| − 1; for w = 0 there is only one block, and H holds for it by the check on five points. For a point c of B let f(c) be its frequency in B. Fix an order of the points of B by decreasing f. Let P(c) be the number of pairs of members of B whose first separating point is c, and A(c) the number of members X ≠ V of B whose first missing point is c.

In F the point c has frequency f(c) + w ≥ w + 1, and a point of a higher block has frequency at most w. So a pair inside B counts 1/(f(c) + w), and X ≠ V against each of the w members of F′ other than V counts 1/(f(c) + w) with c the first missing point of X. Pairs inside F′ count as in F′, which is again a stack: take the next block, with the empty set added if it is missing. As Σ_c A(c) = N_1 − 1, the slack (right side minus left side of H) of F is the slack of F′ plus

T(w) = Σ_c A(c) − Σ_c (P(c) + w A(c))/(f(c) + w) = Σ_c d(c)/(f(c) + w),  d(c) = A(c) f(c) − P(c).

By induction on the number of blocks it is enough that T(w) ≥ 0 for every w ≥ 0 and every union-closed B on at most five points. Add up d(c) over points of equal frequency and bring T(w) to the common denominator. The program `check_stacks.cpp` does this for all 2,771,071 families, and no coefficient of a numerator is negative. ∎
