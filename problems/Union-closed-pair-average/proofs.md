# Proofs

[← Overview](README.md)

**Partial result, 2 January 2027. No mathematician has checked these proofs.** Sections 1 to 5 were published first. Later the same day the proof in Section 1 was replaced by a shorter one and sections 6 to 11 were added.

Notation is as in the overview. We write f_F and m_F when the family matters, L(F) for the sum of 1/m_F(X, Y) over unordered pairs of different members of F, and L(F) = 0 for a single member. Conjecture H says L(F) ≤ |F| − 1.

**Equality cases.** *Chains* X_1 ⊂ … ⊂ X_N: the best point separating X_i from a larger member lies in X_{i+1} but not in X_i and has frequency N − i. The N − i pairs in which X_i is the smaller member contribute 1 together, and i runs from 1 to N − 1. *Power sets* of n points: every frequency is N/2, so the sum is N(N−1)/2 · 2/N.

## 1. Families that contain their prefixes, and distributive lattices

Let F be union-closed with largest member V. Order the points of V by decreasing frequency, points of equal frequency in any way. For a point c let T_c be the set of the points before c. Let P(c) be the number of pairs of members whose first separating point is c, and A(c) the number of members X ≠ V whose first missing point is c. Then Σ_c A(c) = N − 1 and L(F) = Σ_c P(c)/f(c).

**Theorem 1.** (a) Suppose that Y ∪ T_c is a member of F whenever Y is a member and c a point not in Y. Then P(c) ≤ A(c) f(c) for every c, and so L(F) ≤ |F| − 1. The condition holds if every T_c is a member of F, and also if F contains every set between a member and V.
(b) If the inclusion order of F is a distributive lattice, then L(F) ≤ |F| − 1.

*Proof of (a).* For a member X that contains c let d(X) be the number of members Y that miss c and agree with X on T_c. Then P(c) is the sum of d(X) over the f(c) members X that contain c. If Y is counted by d(X), then Y ∪ T_c is a member, and its first missing point is c. Different Y give different sets, because they agree on T_c and so differ after c. Hence d(X) ≤ A(c), and P(c) ≤ A(c) f(c). Summing P(c)/f(c) gives L(F) ≤ Σ_c A(c) = N − 1. ∎

*Proof of (b).* *First case: F is closed under union and intersection.* Delete the points that lie in all members or in none, and keep one of any set of points that lie in the same members. This changes neither N nor any m(X, Y). Now F is the family of all down-sets of a partial order on the points, where i is below j if every member containing j contains i, and a point strictly below another has a strictly larger frequency. So T_c is a down-set for every c, hence a member, and (a) applies.

*General case.* Let j be a join-irreducible element of the lattice F other than the smallest. In a finite distributive lattice j is join-prime: if j ≤ Y ∨ Z, then j ≤ Y or j ≤ Z. So the union M_j of all members that do not contain j as a subset does not contain j either. Choose a point i_j in j but not in M_j. Then i_j ∈ X exactly when j ⊆ X. Restricting all members to the points i_j gives different sets for different members, because each member is the join of the join-irreducible elements below it. It turns joins into unions and meets into intersections. The restricted family is covered by the first case. The chosen points keep their frequencies, and the other points can only raise m(X, Y), which lowers L. ∎

In (a) the inequality holds point by point, so Σ_c λ(c) P(c)/f(c) ≤ Σ_c λ(c) A(c) for all weights λ(c) ≥ 0. For general union-closed families this is false, and only the sum over all points can be expected to hold.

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

## 6. Products and stacks together

For a union-closed family F with N members and largest member V, and a real number w ≥ 0, put

T(F, w) = N − 1 − Σ_{pairs} 1/(m_F(X, Y) + w) − Σ_{X≠V} w/(t_F(X) + w).

T(F, 0) ≥ 0 is Conjecture H for F. Grouping the terms by the first separating point gives the sum Σ_c d(c)/(f(c) + w) of Section 5. In this section all families contain the empty set.

*(a) Stacks.* If A is stacked below B, then T(stack, w) = T(A, |B| + w − 1) + T(B, w). The points of A have frequency f + |B| − 1 in the stack and come first. A member X ≠ V_A of A gives (|B| − 1)/(t + |B| − 1 + w) with the members above V_A and w/(t + |B| − 1 + w) from the last sum.

*(b) Products.* If A and B have a and b members on disjoint sets of points, then T(A × B, w) ≥ b · T(A, w/b) + T(B, w/a). In the product a point of A has frequency b f_A, a point of B has a f_B.

- Pairs that differ in the A-part: each pair of A comes from b² of them, each with m ≥ b m_A. They contribute at most b Σ 1/(m_A + w/b).
- Pairs that agree in the A-part: each pair of B comes from a of them, with m = a m_B. They contribute Σ 1/(m_B + w/a).
- Members whose A-part X is not V_A: b for each X, with t ≥ b t_A(X). They contribute at most b Σ (w/b)/(t_A(X) + w/b).
- Members V_A ∪ Y with Y ≠ V_B: t = a t_B(Y). They contribute Σ (w/a)/(t_B(Y) + w/a).

Together this is at most b(a − 1 − T(A, w/b)) + b − 1 − T(B, w/a), and b(a − 1) + b − 1 = ab − 1.

**Theorem 7 (computer-assisted).** Let 𝒞 be the smallest class of families that is closed under products and stacks and contains all union-closed families with the empty set that have at most five points, or satisfy the condition in Theorem 1 (a), or whose inclusion order is a distributive lattice. Every F in 𝒞 satisfies T(F, w) ≥ 0 for all w ≥ 0. In particular Conjecture H holds for F.

*Proof.* Induction on the construction, by (a) and (b). For at most five points this is the check in Section 5. Under the condition in Theorem 1 (a) we have d(c) = A(c) f(c) − P(c) ≥ 0 for every c, so T(F, w) = Σ_c d(c)/(f(c) + w) ≥ 0. A distributive lattice is reduced to this case as in Section 1: deleting points that lie in all members or in none, or repeated points, does not change T, and in the general case the further points can only raise m(X, Y) and t(X), which raises T(F, w). ∎

**Theorem 8 (computer-assisted).** Let 𝒞₅ be the smallest class that is closed under products and stacks and contains all union-closed families with the empty set on at most five points. For F in 𝒞₅ and any w ≥ 0, T(F, w) = 0 only if F is a stack of power sets, where each element of a power set may be replaced by a set of points that occur together. So inside 𝒞₅ equality in Conjecture H holds exactly for these families (with w = 0), and for them T(F, w) = 0 for every w.

*Proof.* A power set has one frequency N/2, and d = (N − 1)N/2 − N(N − 1)/2 = 0, so T = 0 for every w; by (a) the same holds for stacks of power sets.

*At most five points.* Suppose T(F, w) = 0. If w > 0, then all coefficients of the numerator vanish, because none is negative. So T(F, 0) = 0 in every case, which is equality in H. Among the families on five points there are 4,732 with equality (`check_five_points.c`), and there are exactly 4,732 stacks of power sets there, families without the empty set included in both numbers (`check_products_stacks.py`).

*Stacks.* By (a) both terms are zero, so both parts are stacks of power sets, and so is the whole.

*Products of A and B with at least two members each.* By (b), T(A, w/b) = T(B, w/a) = 0, so A and B are stacks of power sets, and m = b m_A for all pairs that differ in the A-part. Hence the relative frequency m_B/b of any pair of B is at most the relative frequency m_A/a of any pair of A. Exchanging A and B gives the opposite inequality. So all pairs of A and of B have the same relative frequency. In a stack of at least two power sets this is false: the lowest one, with n_1 < N members, has pairs of relative frequency 1 − n_1/(2N) > 1/2, and the highest one, with n_k < N members, has pairs of relative frequency n_k/(2N) < 1/2. So A and B are power sets, and so is A × B. ∎

There is no fixed gap. Put the family ∅, {1}, {2}, {1,2}, {1,3}, {1,2,3} below the power set of k points. The left side of H is then smaller than the right side by exactly 1/(2^k + 2).

## 7. A limit model

Very large union-closed families can be built by choosing one member of a small random union-closed family independently at many positions; this amplification is due to C. D. Long (long-mathematics/frankl-union-closed-sets). The following model describes their limit when the small families are power sets on part of the points. It is not a statement about finite families.

**Model.** There are finitely many groups g with shares q_g > 0 of sum 1 and finitely many types t of points with weights v_t > 0. In group g a point of type t is free with probability a_g(t), always present with probability o_g(t) and always absent with probability z_g(t), of sum 1. A free point is present with probability 1/2. Every group has the same number of free points, Σ_t v_t a_g(t) = 1. Exact closure enters as the condition that the union of two independent patterns has no more free points than one:

Σ_t v_t (a_g a_h + a_g z_h + z_g a_h) ≤ 1 for all g, h.  (3)

The frequencies are p_g(t) = o_g(t) + a_g(t)/2 and p(t) = Σ_g q_g p_g(t). Two random members of groups g and h are separated by a point of every type that is free in g or in h.

**Theorem 9.** In this model the mean of 1/p(most frequent separating type), over two independent members, is at most 2. This is the form that Conjecture H takes in the limit.

*Proof.* Put B(h, g) = Σ_t v_t a_g(t) p_h(t). Writing out o = 1 − a − z shows B(h, g) + B(g, h) = 2 − Σ_t v_t (a_g a_h + a_g z_h + z_g a_h), so (3) says B(h, g) + B(g, h) ≥ 1, also for g = h.

Let m_g be the largest p(t) over the types with a_g(t) > 0. As the v_t a_g(t) have sum 1, m_g ≥ Σ_h q_h B(h, g). So for every set S of groups with total share q(S)

Σ_{g∈S} q_g m_g ≥ Σ_{g,h∈S} q_g q_h B(h, g) ≥ q(S)²/2.  (4)

Order the groups by increasing m_g and let m(r), 0 < r ≤ 1, be the value at share r. Put φ(r) = ∫_0^r (m(s) − s) ds. By (4), φ ≥ 0 at the ends of the groups. Inside a group m is constant, so φ is concave there, and φ ≥ 0 everywhere. Members of groups g and h are separated by a type of frequency at least max(m_g, m_h), and the larger of two independent uniform ranks has density 2r. So the mean is at most

∫_0^1 2r/m(r) dr = 2 − 2 ∫_0^1 (m(r) − r)/m(r) dr.

The function 1/m is positive and decreasing, so summation by parts turns the last integral into φ(1)/m(1) plus a sum of values of φ times the drops of 1/m. It is ≥ 0. ∎

## 8. Conjecture T

The proof in the model uses the sets of groups with the smallest m_g. This suggests a statement about finite families.

F is union-closed with N ≥ 2 members, p_i = f(i)/N, and the points are ordered by decreasing frequency. For a member X let w_i(X) be the share of the members that agree with X on the first i points, and w_0 = 1. Put ι_i(X) = ln(w_{i−1}(X)/w_i(X)). Different members differ somewhere, so Σ_i ι_i(X) = ln N for every single X. Let

μ(X) = (1/ln N) Σ_i ι_i(X) p_i,

the mean frequency of the points at which X carries its information.

**Conjecture T.** For every set S of members, Σ_{X∈S} μ(X) ≥ |S|²/(2N).

For S = F the left side is (N/ln N) Σ_i h_i p_i with the entropies h_i of Section 4. This case is the entropy inequality that is asked for, as an open question, in long-mathematics/frankl-union-closed-sets (`samples/`), and it implies Frankl's conjecture: if all p_i < 1/2, then Σ h_i p_i < ½ ln N.

**Theorem 10.** If Conjecture T holds for all union-closed families, then the sum of 1/m(X, Y) over all pairs is at most (1 + o(1))(N − 1), where o(1) depends on N only and tends to 0.

*Proof.* Use the notation of the proof of Theorem 5, and let G(v) be the share of members with μ(X) ≤ v. Fix 0 < δ < 1 and 0 < ε < 1.

*(a) Small u.* By (c) and (d) there, for δ < ψ the part of the integral in (2) with u < δ is at most τ(δ) = (1/ψ) ∫_0^δ B(u)(1 + log₂(ψ/u)) du/u, and τ(δ) → 0 as δ → 0.

*(b) u ≥ δ.* If X agrees on T_u with a share w ≥ N^{−ε} of the members, then X carries information ln(1/w) ≤ ε ln N on T_u, and all its other information at points with p_i ≤ u. So μ(X) ≤ u + ε. The sum of w² over the classes with w ≥ N^{−ε} is at most the square of their total share, hence at most G(u + ε)². The other classes give at most N^{−ε}. So E w_u ≤ G(u + ε)² + N^{−ε}, and

∫_δ^1 E w_u · u^{−2} du ≤ (1 + ε/δ)² ∫_0^{1+ε} G(v)² v^{−2} dv + N^{−ε}/δ,

because v/(v − ε) ≤ 1 + ε/δ for v ≥ δ + ε.

*(c) Conjecture T.* All μ(X) are positive, by the conjecture for one member. Let μ(r) be the value at rank r when the members are ordered by increasing μ. The conjecture for the k members of smallest μ says ∫_0^{k/N} μ ≥ (k/N)²/2, and as in Theorem 9 it follows that ∫_0^1 2r/μ(r) dr ≤ 2. For two independent members the chance that both values are at most v is G(v)², and μ ≤ 1, so 1 + ∫_0^1 G(v)² v^{−2} dv = ∫_0^1 2r/μ(r) dr ≤ 2. The part from 1 to 1 + ε is at most ε.

Together E[1/m ; X ≠ Y] ≤ 1 + τ(δ) + (1 + ε/δ)²(1 + ε) + N^{−ε}/δ. Let N → ∞ with ε = (ln N)^{−1/2}, then δ → 0: the right side tends to 2. The sum over unordered pairs is N/2 times the left side. ∎

Conjecture T holds in the model of Section 7, where μ of a member of group g is Σ_t v_t a_g(t) p(t); the second inequality in (4), applied to parts of groups, proves it.

## 9. Dense families

**Theorem 11.** Let F be a union-closed family of subsets of an n-point set that contains the empty set and has at least 0.79 · 2^n members. Then L(F) ≤ |F| − 1.

For such families Frankl's conjecture is known: Karpas (arXiv:1708.01434) proved it for density at least 1/2. Step 3 below is his argument.

*Proof.* Let M = 2^n, let R be the family of all subsets that are not in F, r = |R| = ρM, and assume r > 0, since for r = 0 there is equality. Put λ = log₂(1/ρ). Order the points by decreasing f. Let r_k be the number of sets in R that contain k, and d_k = (2r_k − r)/M. Then f(k) = M/2 − r_k = M(1 − ρ − d_k)/2, so d_1 ≤ d_2 ≤ …. Let P(k) be the number of pairs of members first separated at k, and w_k = 2P(k)/M².

*1. An identity.* Since Σ P(k) = |F|(|F| − 1)/2 and |F| = M(1 − ρ),

|F| − 1 − Σ_k P(k)/f(k) = −(M/(1 − ρ)) Σ_k w_k d_k/(1 − ρ − d_k).

So we have to show Σ_k w_k φ(d_k) ≤ 0 with φ(d) = d/(1 − ρ − d).

*2. The weights nearly halve.* For a pattern e on the points before k let α_e and β_e be the numbers of sets in R with pattern e that miss k and contain k. Then P(k) = Σ_e (M2^(−k) − α_e)(M2^(−k) − β_e), Σ_e (α_e + β_e) = r, and 0 ≤ α_e β_e ≤ M2^(−k)(α_e + β_e)/2. Hence 2^(−k)(1 − 2ρ) ≤ w_k ≤ 2^(−k)(1 − ρ). So w_j ≥ κ w_k for j < k, where κ = 2(1 − 2ρ)/(1 − ρ).

*3. The boundary of R.* Every X in R has a point x such that every Y with x ∈ Y ⊆ X is in R; otherwise every point of X would lie in a member of F inside X, and X would be the union of these members. So X − y can be in F only for y = x. Let D_k be the number of X in R with k ∈ X and X − k in F, and U_k the number of X in R with k ∉ X and X ∪ {k} in F. Then M d_k = D_k − U_k and Σ D_k ≤ r. The edge-isoperimetric inequality for the cube gives Σ (D_k + U_k) ≥ rλ. So Σ d_k ≤ ρ(2 − λ).

*4. End.* Let p be the sum of the positive d_k and q the sum of |d_k| over the negative ones. Then p ≤ Σ D_k/M ≤ ρ and q ≥ p + ρ(λ − 2). Also |d_k| ≤ ρ, so φ(d) ≤ d/(1 − 2ρ) for d > 0 and φ(d) ≤ −|d| for d < 0. If no d_k is positive, we are done. Otherwise let w be the largest weight of a positive d_k. The negative ones come before it and have weight at least κw. So

Σ_k w_k φ(d_k) ≤ w (p/(1 − 2ρ) − κq) ≤ w (p (1/(1 − 2ρ) − κ) − κρ(λ − 2)).

The last bracket is linear in p for 0 ≤ p ≤ ρ. At p = 0 it is at most 0 because ρ ≤ 1/4. At p = ρ it is at most 0 if 1/(1 − 2ρ) ≤ κ(λ − 1). For ρ = 0.21 this reads 1.725 ≤ 1.837. The left side increases and the right side decreases with ρ, so it holds for all ρ ≤ 0.21. ∎

## 10. Families with few members

**Theorem 12 (computer-assisted).** (a) Every union-closed family F with at most 13 members, on any number of points, satisfies T(F, w) ≥ 0 for all w ≥ 0. In particular Conjecture H holds for F.
(b) Theorem 6 stays true if blocks with at most 12 members are allowed besides blocks with at most five points. Theorem 7 stays true if all union-closed families with the empty set and at most 13 members are added to the generators of 𝒞.

*Proof of (a).* *Only finitely many cases.* For a point i that some member misses let M_i be the union of the members that miss i. It is a member and misses i, so i lies in exactly the members that are not contained in M_i. Let M ≠ V be a member with exactly one upper neighbour M⁺ in the inclusion order of F, and take a point i in M⁺ but not in M. Then M ⊆ M_i. If M_i were larger than M, it would contain M⁺ and so i. Hence M_i = M. So for every such M the family F has a point that lies in exactly the members not contained in M. Keep one such point for each M and delete all other points.

The kept points still separate all members: if X is not contained in Y, take a largest member M that contains Y but not X. Every member properly above M contains X ∪ M, so M has exactly one upper neighbour, and its point lies in X and not in Y. Deleting points can only lower m(X, Y) and t(X), which lowers T(F, w). So it is enough to check the reduced families. They depend only on the inclusion order, which is a partial order with N elements in which any two elements have a least upper bound.

*The check.* Removing a minimal element leaves an order of the same kind. So all orders with N elements arise from those with N − 1 elements by adding a minimal element below a set W of elements, where W is closed upwards and, for every X, the elements of W above X have a smallest one. `check_few_members.cpp` builds them up to isomorphism for N ≤ 13. There are 16,873,364 with 13 elements, and the numbers for all N agree with the number of lattices with N + 1 elements (OEIS A006966), as they must, because a smallest element can be added. For each of them the program computes the numbers d(c) of Section 5 and the numerator of T(F, w). No coefficient is negative. ∎

*Proof of (b).* The proofs of Theorems 6 and 7 use only T(B, w) ≥ 0 for the blocks. In Theorem 6 the empty set may have to be added to a block, which gives at most 13 members. ∎

Up to nine members even each d(c), summed over the points of equal frequency, is nonnegative. From ten members on this fails for some families (13 of 37,622 for N = 10), and other points pay for it.

## 11. Six points

**Theorem 13 (computer-assisted).** (a) Every union-closed family F on at most six points satisfies T(F, w) ≥ 0 for all w ≥ 0. In particular Conjecture H holds for F.
(b) Theorems 6, 7 and 8 stay true with six points in place of five.

*Proof of (a).* For at most five points see Section 5. Let F be on six points, each of which lies in some member. Let point 6 be one with the smallest frequency. Let F_0 be the family of members without point 6, and F_1 the family of members with it, point 6 removed. F_0 and F_1 are union-closed families on five points, and X ∪ Y ∈ F_1 for X ∈ F_0 and Y ∈ F_1. Conversely every such pair gives a union-closed family. F_1 is not empty. If F_0 is empty, point 6 and so every point lies in all members, and F has one member. Otherwise F_0 can be replaced by any copy of it under a permutation of the five points.

`check_six_points.cpp` takes one F_0 from each of the 29,327 classes, lists all F_1 with |F_1| at most the frequency of each other point, and computes the numerator of T(F, w) as in Section 5. No coefficient is negative in any of the 326,702,217 cases.

*A check of completeness.* Give each case the weight 6 · (size of the class of F_0)/(number of points of smallest frequency). The sum must be the number of union-closed families with at least two members on six labelled points that use all six points. The program gets 151,930,948,471. The same number follows by inclusion and exclusion from the known numbers 1, 2, 7, 61, 2,480, 1,385,552, 75,973,751,474 of union-closed families with the empty set on 0 to 6 labelled points (OEIS A102896). ∎

*Proof of (b).* The proofs of Theorems 6 and 7 use only T(B, w) ≥ 0 for the blocks. For Theorem 8 we also need the equality cases. With the same weights the program counts 32,060 labelled families with T(F, 0) = 0 that use all six points. A stack of power sets in the sense of Theorem 8 that uses m labelled points is given by the set of points that lie in all members (possibly empty) and an ordered sequence of blocks, each with a partition of its points into sets of points that occur together. Different data give different families, because the blocks can be read off from the members that are comparable with all others. So the exponential generating function of their number is e^x/(2 − e^(e^x − 1)), and the coefficient for m = 6 is 32,061. One of these families has only one member. So all equality cases are stacks of power sets. (The same series, for families that need not use all points, gives 4,764 for five points; without the 32 families with one member these are the 4,732 of Section 6.) ∎
