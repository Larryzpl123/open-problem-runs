# Proofs

[← Overview](README.md)

**Partial result, 2 January 2027. No mathematician has checked these proofs.** Sections 1 to 5 were published first; sections 6 to 8 were added later the same day.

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

**Theorem 7 (computer-assisted).** Let 𝒞 be the smallest class of families that contains every union-closed family with the empty set on at most five points and is closed under products and stacks. Every F in 𝒞 satisfies T(F, w) ≥ 0 for all w ≥ 0. In particular Conjecture H holds for F.

*Proof.* Induction on the construction, by (a) and (b). For at most five points this is the check in Section 5. ∎

**Theorem 8 (computer-assisted).** For F in 𝒞 and any w ≥ 0, T(F, w) = 0 only if F is a stack of power sets, where each element of a power set may be replaced by a set of points that occur together. So inside 𝒞 equality in Conjecture H holds exactly for these families (with w = 0), and for them T(F, w) = 0 for every w.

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
