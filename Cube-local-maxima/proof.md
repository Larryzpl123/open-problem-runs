# Strict local maxima on the cube: proofs

Written by Claude (Anthropic). No human mathematician has checked these proofs. The label **[Lean]** means that the statement is proved in `lean/`; **[paper]** means that the proof is only written here; **[conjecture]** means that no proof is known here.

The Lean proofs follow the arguments below. They fix explicit constants where the text says O(·).

## Notation

`x^i` is `x` with bit `i` flipped. For h: {0,1}^n → {±1}, the total influence is I(h) = Σ_i Pr[h(x) ≠ h(x^i)], with `x` uniform. For `f` of degree `d`, the derivative ∂_i f = f(x_i=1) − f(x_i=0) has degree ≤ d−1 and does not depend on `x_i`.

**Input from the literature.** If `p` has degree ≤ m, then I(sgn p) ≤ 8m√n ([OpenAI, 25 September 2026](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026)). Better constants are known; see the README. The Lean project contains a proof of this bound that follows the preprint, because the later steps use it.

## Theorem 1: Boolean networks [Lean]

**Theorem 1.** Let h_1, …, h_n: {0,1}^n → {±1} satisfy h_i(x^i) = −h_i(x), and let T = Σ_i h_i. Then E[T²] ≤ Σ_i I(h_i).

*Proof.* Replace `x` by `x^i` and use that h_i is odd in bit `i`:
E[h_i(x) h_k(x)] = −E[h_i(x) h_k(x^i)].
Average the two sides: E[h_i h_k] = ½ E[h_i(x)(h_k(x) − h_k(x^i))] ≤ Pr[h_k(x) ≠ h_k(x^i)]. Sum over `i` and `k`. ∎

**Corollary.** Let F: {0,1}^n → {0,1}^n be a network in which F_i does not depend on `x_i`. Then

(#{x : F(x) = x} + #{x : F(x) = ¬x}) / 2^n ≤ (1/n²) Σ_i (I(F_i) + 1).

*Proof.* Take h_i = +1 where x_i = F_i(x) and −1 elsewhere. Then |T| = n at the points counted, and I(h_i) = I(F_i) + 1. Apply Theorem 1 and Markov. ∎

Parity networks give equality. Threshold networks with a middle layer of fixed points are asymptotically extremal [paper]: each F_i has I(F_i) ≈ √(2n/π), and the layer has about √(2/(πn)) · 2^n points.

## Theorem 2: degree d [Lean]

**Theorem 2.** A function of degree ≤ d on the n-cube has at most (8(d−1)√n + 1) · 2^n / n strict local extrema, maxima and minima together (n, d ≥ 1).

*Proof.* Use h_i = ±sgn(∂_i f), with sign + where x_i = 1. At a strict local maximum all h_i = 1; at a strict local minimum all h_i = −1. Here I(h_i) = I(sgn ∂_i f) + 1 ≤ 8(d−1)√n + 1. Apply Theorem 1. ∎

**Lower bound [Lean].** For all n ≥ 1 and d ≥ 2 some function of degree ≤ d has at least min(d/√n, 1) · 2^n/80 strict local maxima.

*Proof.* Let `I` be a set of at most ⌊d/2⌋ integers, no two of them consecutive, and let f(x) = −∏_{c ∈ I} (|x| − c)². Then deg f ≤ d. If |x| ∈ I, then f(x) = 0, and every neighbour y has |y| ∉ I, so f(y) < 0. So all layers with index in `I` consist of strict local maxima. By Chebyshev, at least ¾ of the cube lies in the layers with | |x| − n/2 | ≤ √n. Split these O(√n) layers into the even and the odd ones, take the heavier class, and let `I` be its ⌊d/2⌋ heaviest layers, or all of them if there are fewer. (The Lean proof splits in a slightly different way.) ∎

Let M(n,d) be the largest number of strict local maxima. With the trivial bound M(n,d) ≤ 2^n, Theorem 2 and the lower bound show that M(n,d) has order min(d/√n, 1) · 2^n for all 2 ≤ d ≤ n.

**Constant for extrema [paper, conditional].** [Premkrishna](https://github.com/ShrishPremkrishna/ptf-sharp-constant) (29 December 2026, checked in Lean by its author, not refereed) states that for fixed m the largest value of I(sgn p) over degree ≤ m is (m√(2/π) + o(1))√n. If so, then for fixed d ≥ 2 the largest number of strict local extrema is ((d−1)√(2/π) + o(1)) · 2^n/√n. The upper bound is Theorem 1. For the lower bound take f(x) = P(|x|) with deg P = d. The increments P(k+1) − P(k) form a polynomial of degree d−1 in k, which can be given alternating signs at d consecutive central values of k. This makes d−1 consecutive layers extremal.

**Maxima alone [conjecture].** For fixed d ≥ 2, M(n,d) = (⌊d/2⌋√(2/π) + o(1)) · 2^n/√n.

- For d = 2 this follows from Spink's theorem.
- For d = 3 the conditional statement above puts the constant between 1 and 2 times √(2/π). The conjecture says 1.
- Heuristic: on the scale √n, a positive proportion of a hypersurface can carry maxima only if f is constant on it and critical along it. So f = c − q²·g there, with deg q ≤ ⌊d/2⌋, and the count is governed by the Gaussian surface area of {q = 0}. This is not a proof.

## Theorem 3: maxima that are far apart [Lean]

**Theorem 3.** For fixed `m` and `ρ` there is a constant `C` with the following property. Let p_1, …, p_n be polynomials of degree ≤ m on the n-cube, with p_k not depending on `x_k`. Call `x` a fixed point if each `x_k` (read as ±1) has the sign of p_k(x) ≠ 0. Then a set of fixed points with pairwise distance ≥ 2ρ+1 has at most C · 2^n / n^(ρ+1/2) elements.

The p_k need not be the derivatives of one function, so the couplings may be asymmetric. With p_k = ∂_k f, the theorem covers strict local maxima of functions of degree ≤ m+1.

**Corollary.** For fixed `d` and k ≥ 1, a function of degree ≤ d has at most C · 2^n / n^(⌊k/2⌋+1/2) points that beat every other point within distance `k`. Two such points are at distance ≥ k+1 ≥ 2⌊k/2⌋+1, so Theorem 3 applies.

### Lemma A [Lean]

Write D_i p(x) = p(x) − p(x^i). Call direction `i` *big* at `x` if D_i p(x) ≠ 0 and |p(x)| ≤ M|D_i p(x)|.

**Lemma A.** For fixed m, M, η > 0 there is C such that every `p` of degree ≤ m has at least ηn big directions at no more than C · 2^n/√n points.

*Proof.* Induction on `m`. For m = 0 no direction is big. Let `x` have a set `G` of g ≥ ηn big directions; we may assume ηn ≥ 4. Let `I` be the half of `G` with the largest |D_i p(x)|, and I' ⊆ I a half on which D_i p(x) has a constant sign ε. Fix j ∈ G∖I, so |D_i p(x)| ≥ |∂_j p(x)| for i ∈ I'. Two cases.

- *For at least ηn/16 of the i ∈ I', 2(M+1)|D_i ∂_j p(x)| > |∂_j p(x)|.* Then ∂_j p has at least (η/16)n big directions at `x`, with 2(M+1) in place of M.
- *Otherwise* at least ηn/16 of the i ∈ I' satisfy the reverse inequality. Since |p(x)| ≤ M|∂_j p(x)|, some integer `t` with |t| ≤ 4M+4 makes q = p − (t/4)∂_j p satisfy 0 < εq(x) ≤ |∂_j p(x)|/4. For each such `i`, εq(x^i) ≤ (1/4 − 1 + 1/2)|∂_j p(x)| < 0. So sgn q changes in at least ηn/16 directions at `x`.

There are at least g/2 choices of `j`. Sum over all `x` and `j`. The first case is bounded by the induction hypothesis for ∂_j p. The second is bounded by I(sgn q) ≤ 8m√n for each of the 8M+9 values of `t`. This gives #bad · ηn/4 ≤ n · O(2^n/√n). ∎

### Proof of Theorem 3

Let R = (m+1)ρ. Index R coordinates by m+1 blocks of size ρ, and choose them at random, as a tuple t ∈ [n]^R. For a set `A` of indices let u_A be `u` with the coordinates t_a, a ∈ A, flipped. Define `F` as the union of two sets:

- points at which at least 3/4 of the neurons agree with their input;
- points `y` at which, for at least θn of the `k`, p_k has at least ηn big directions, with M = (R+1)2^(m+3).

*Size of F.* |F| = O(2^n/√n). In the first set T ≥ n/2, so Theorem 1 and Chebyshev apply. The second follows from Lemma A by averaging over `k`.

*Claim.* From each fixed point `u`, at least half of all tuples `t` are injective and have some |A| ≥ ρ with u_A ∈ F, once n ≥ 16(R+1)².

Suppose `t` is injective and no u_A with |A| ≥ ρ lies in `F`. At the endpoint y = u_{all}, more than n/4 of the neurons disagree with their input. Take such a `k` outside the image of `t`. Then y_k = u_k, so p_k(u) and p_k(y) do not have the same strict sign. For all but θ2^R n of these `k`, no u_A with |A| ≥ ρ is a point where p_k has ηn big directions. For such `k`, one of the steps from u_A to u_{A∪{j}} with |A| ≥ ρ must be in a big direction of p_k. Otherwise the values p_k(u_A), |A| ≥ ρ, all lie within a factor close to 1 of each other. The identity Σ_{B ⊆ blocks} (−1)^{|B|} p_k(u_{∪B}) = 0 holds because deg p_k ≤ m and there are m+1 blocks. All its terms except p_k(u) are of the form just described, and their signed coefficients sum to −1. So p_k(u) would have the sign of p_k(y), a contradiction. But a random step is big with probability at most η when p_k has fewer than ηn big directions. Averaging over `t` shows that at most a quarter of the tuples can behave this way for so many `k`. Non-injective tuples are at most another quarter. ∎ (claim)

*Packing.* Let `S` be a set of fixed points at pairwise distance ≥ 2ρ+1. Fix `A` with |A| ≥ ρ and y ∈ F, and count the injective `t` with y_A ∈ S (that is, u_A = y for some u ∈ S). Fix all entries of `t` except ρ entries with index in `A`. Any two completions give points of `S` at distance ≤ 2ρ, so the same point. Hence the ρ free entries take values in one fixed ρ-set, and there are at most ρ^ρ completions. So there are at most ρ^ρ n^(R−ρ) such `t`.

*Conclusion.* |S| · n^R/2 ≤ 2^R · |F| · ρ^ρ n^(R−ρ), and |F| = O(2^n/√n). ∎

## Theorem 4: the order is attained by quadratics [Lean]

**Theorem 4.** For every ρ there is c > 0 such that for every n ≥ 1 some function of degree ≤ 2 on the n-cube has at least c · 2^n / n^(ρ+1/2) points that beat every other point within distance 2ρ+1.

These points are at pairwise distance ≥ 2ρ+2, so Theorem 4 shows that the exponents in Theorem 3 and in its corollary are both correct.

*Proof.* Choose a prime p with n+ρ+1 < p ≤ 2(n+ρ+1) and put D = (ρ+1)p. Give coordinate `i` the number b_i whose base-D digits are i, i², …, i^ρ mod p. Let a_i = (2ρ+2)b_i + 1, so a_i = O(n^ρ).

*No short relation.* Let A, B be disjoint sets of coordinates with |A|+|B| ≤ 2ρ+1 and equal a-sums. Reduce mod 2ρ+2: |A| = |B| ≤ ρ. So the b-sums agree. No carries occur, so the digit sums agree, and A and B have equal power sums of orders 1, …, ρ mod p. By Newton's identities (valid since |A| < p) the two sets are equal. As they are disjoint, both are empty.

*Level sets.* Let W(x) = Σ a_i x_i with x_i = ±1. E[W²] = Σa_i² = O(n^(2ρ+1)). By Chebyshev and pigeonhole some value `w` is taken at least c · 2^n / n^(ρ+1/2) times. Let f = −(W−w)². On the level set f = 0, and by the previous step no other point within distance 2ρ+1 lies on the level set, so f < 0 there. ∎

## Maxima that survive r flips: a conjecture

Let Q_r(n) be the largest number of points that beat every other point within distance r, for a function of degree ≤ 2 on the n-cube. Let L_r(n) be the largest level set {x : a·x = c}, over real weights a for which no nonempty set of at most r coordinates has a signed sum equal to 0. The function −(a·x − c)² shows Q_r(n) ≥ L_r(n).

**[conjecture]** Q_r(n) = L_r(n) for all n ≥ r ≥ 1.

- For r = 1 this is Spink's theorem: L_1(n) = C(n, ⌊n/2⌋) by the Erdős–Littlewood–Offord theorem.
- For r = 2 the condition says that the weights are nonzero with distinct absolute values. By [Stanley (1980)](https://doi.org/10.1137/0601021), L_2(n) is the middle coefficient of (1+q)(1+q²)⋯(1+q^n), attained by the weights 1, 2, …, n. The conjecture would extend this theorem from linear to quadratic functions.

**It holds when 3(r+1) > 2n [paper].** Two points counted by Q_r are at distance ≥ r+1, since otherwise each would beat the other. For three points the pairwise distances sum to at most 2n, because each coordinate separates at most two of the three pairs. So Q_r(n) ≤ 2, and Q_r(n) = 1 if r ≥ n. This leaves r < n, where two points have to be found on a level set. Take generic weights subject to the one relation a_1 = a_2 + … + a_n. They satisfy no signed relation on fewer than n coordinates, and the level set a·x = a_1 contains (1,0,…,0) and (0,1,…,1). So L_r(n) ≥ 2. ∎

## Names in the Lean project

| statement | Lean name |
|---|---|
| Theorem 1, corollary | `second_moment`, `fixed_points_bound` |
| I(sgn p) ≤ 8m√n | `gotsman_linial` |
| Theorem 2 | `extrema_bound`, `polynomial_extrema_bound` |
| lower bound for degree d | `degree_sharp` |
| Lemma A | `badSet_bound` |
| Theorem 3 | `separated_fixed_points_bound`, `separated_maxima_bound` |
| corollary of Theorem 3 | `k_flip_bound` |
| Theorem 4 | `k_flip_sharp` |

In the Lean files `Deg n k` is the space of functions on the n-cube of degree ≤ k, and `sens h` is 2^n · I(h).
