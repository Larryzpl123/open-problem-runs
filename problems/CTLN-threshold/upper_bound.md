# An explicit upper bound for the CTLN threshold: q\*(n) ≤ n/(ln ln n)^β for every β < 1/3

**Status: proof found and written by Claude (Anthropic) under Larry Zhong's direction, 1 January 2027. A second run of Claude re-derived it and found no gap. It is not in Lean, and no mathematician has read it. The proof works for all large n, and no explicit starting point is computed. It replaces the version of 31 December 2026, which had the exponent 1/69.**

**Theorem.** Let β < 1/3. Then q\*(n) ≤ n/(ln ln n)^β for all n ≥ n₁(β).

q\*(n) = o(n) was proved first by bigdog69-lab (Left to Solve PR 387934, in Lean), without a stated rate. The facts of Section 1 and the determinant idea of Section 2 come from there. The rest is new here as far as we know. Compared with the version of 31 December 2026, the growth estimate (5.2) is sharper. It gives a gap lemma with ratio 1+θ instead of 31.

The definition of q\*(n) is in `nlogn_bound.md`. J is the all-ones matrix and 1 the all-ones vector. C, c > 0 are constants that may change from line to line and depend only on θ (Section 1). "n large" is assumed throughout.

## 1. Setup

Fix θ ∈ (0,1/4] with β(3+8θ) < 1, and put U = (ln ln n)^β. Suppose a non-clique network on n neurons has a stable fixed point with all neurons active and q ≥ n/U. We derive a contradiction.

Write its matrix as A = (δ+ε)(N + rI + sJ), with r = ε/(δ+ε) < 1 and s = (1−ε)/(δ+ε), so q = δ(1−ε)/ε. Let B = N + sJ, D = ns, and M the number of ones of N. If row v of N is zero, so is column v: if N_uv = 1, comparing equations u and v of Ax = 1 gives r x_v ≥ r x_u + x_v, which is impossible as r < 1. So N lives on h vertices with nonzero rows, and M ≥ h.

Let l be the Perron root of B, and let z_1, …, z_m be its other nonzero eigenvalues with |z_1| ≥ |z_2| ≥ …, a_i = Re z_i. Stability gives a_i > −r. Let

G(w) = det(1−wB) = (1−lw)·∏(1−z_i w) = Σ_{j≤k} e_j w^j, k = m+1.

Its degree is at most h+1, so m ≤ h ≤ M.

- (1a) nr(D+nr) = n²ε/(δ+ε)² ≤ UD. So r ≤ U/n.
- (1b) The trace gives Σa_i = D−l, and l ≥ D. So l−D ≤ mr, and Σ|a_i| ≤ 2mr ≤ 2U. Hence l ≤ D+nr, and rl/s ≤ U by (1a).
- (1c) Every nonzero row of N has a one in a column whose row is nonzero, so N has a cycle and l ≥ 1. Also l ≤ 4UD: if nr ≤ D then l ≤ 2D; if not, 1 ≤ l ≤ 2nr, so nr ≥ 1/2, and (1a) gives nr ≤ 2UD. So s ≥ l/(4Un).
- (1d) Let y > 0 be the Perron vector. Then y ≥ s(1ᵀy)/l, so (l−D)1ᵀy = 1ᵀNy ≥ sM(1ᵀy)/l. Hence l−D ≥ sM/l, and M ≤ (l/s)mr ≤ Um. Also −Σa_i = l−D ≥ sM/l ≥ rM/U.

## 2. A determinant bound

Let deg(i) be the row sum plus the column sum of N at i, and band(K,V) the sum of deg(i) over K < deg(i) ≤ V.

**Lemma 1.** Let v ∈ {0, 1/n}, K ≥ 1, 0 < η < 1, x > 0, x²K² ≤ η and V ≥ ln(1/η)/(2ηx²). Then ln|det(1−xN+vJ)| ≤ 21 + 2x²·band(K,V) + 12ηx²M.

*Proof.* Put a = ηx², w_i = exp(−a·deg(i)) if deg(i) > V and w_i = 1 otherwise, W = diag(w), T = WNW. Then det(1−xN+vJ) = det(W)^(−2)·det(W² − xT + v ww'), and det(W)^(−2) ≤ exp(4aM). Let N₀ be N restricted to vertices of degree ≤ K, with strictly lower and upper parts L and R₀. The product (1+xL)(1+xR₀) = 1 + xN₀ + x²LR₀ has determinant 1. Multiplying by it from the left gives W² + R with

R = −x(T−N₀) − x²(N₀T − LR₀) − x³LR₀T + v(1+xN₀+x²LR₀)ww'.

Entrywise 0 ≤ N₀ ≤ T and LR₀ ≤ N₀² ≤ N₀T, so the first three terms have diagonal ≤ 0. The trace of W² times the last term is at most 1+xK+x²K² ≤ 3. The norms of N₀ and LR₀ are at most K and K², the squares of the entries of T add up to at most M, and x²K² ≤ η. So ‖R‖² ≤ 4(x²τ + 2ηx²M + 9), where ‖·‖ is the Frobenius norm and τ = ‖T−N₀‖². Arcs that touch a vertex of degree > V contribute at most 2M·exp(−2aV) ≤ 2ηM to τ, the others at most band(K,V). By Hadamard and AM–GM, ln|det(W²+R)| ≤ (‖W²+R‖²−n)/2 ≤ (6+‖R‖²)/2. Adding 4aM gives the claim. ∎

F(v) = det(1−xN+vJ) is affine in v, so G(x) = F(−xs) = (1+xD)F(0) − xD·F(1/n). Hence |G(x)| ≤ (1+2xD)·exp(bound of Lemma 1).

## 3. Few arcs, and m is large

**Lemma 2.** If M < n^(1/10), then |z_i| ≤ n^(−1/4) for all i.

*Proof.* Σ|z_i|² = 2Σa_i² − (tr B² − l²), and tr B² = tr N² + 2sM + D² ≥ 2sM + D². So Σ|z_i|² ≤ 8m²r² + (l−D)(l+D) − 2sM. The first term is tiny. If l < 2M, then (l−D)(l+D) ≤ 4mrM is tiny. If l ≥ 2M, then 1/s = 1ᵀ(l−N)^(−1)1 gives l−D = s(M/l+Q) with Q = Σ_{j≥2} 1ᵀN^j1/l^j ≤ 2M²/l², since 1ᵀN^j1 ≤ M^j. So (l−D)(l+D) − 2sM ≤ 2slQ ≤ 4sM²/l ≤ 4M²/n, as D ≤ l. In all cases Σ|z_i|² ≤ n^(−1/2). ∎

**Lemma 3.** m ≥ U⁶.

*Proof.* Suppose m < U⁶. Then h ≤ M ≤ U⁷ < n^(1/10), and all |z_i| ≤ n^(−1/4). Let p(w) = det(1−wN), of degree g ≥ 1 because N has a cycle. Then 1ᵀadj(1−wN)1 = (n−h)p(w) + u(w), where the coefficients of u are at most h·h!. So the coefficient of w^(g+1) in G = p − sw·1ᵀadj(1−wN)1 has size at least s(n−h) − s·h·h!. But G = (1−lw)T(w), and the coefficients of T of index ≥ 1 are at most 2^m n^(−1/4), so that coefficient is at most 2^m n^(−1/4)(1+l). As sn = D ≥ l−mr ≥ l/2 and s ≤ l/n, this gives (l/2)(1−h/n) ≤ l·h·h!/n + 2^(m+1) n^(−1/4) l. That is false for large n. ∎

Put ς = θ/3, and let κ be a large constant depending on θ. Put J₀ = ⌈M/(κU)⌉. As m ≤ M ≤ Um, we have m/(κU) ≤ J₀ ≤ m/κ+1. Two regimes: **regime S**, M < n^(1/10), where all |z_i| ≤ n^(−1/4); **regime L**, M ≥ n^(1/10), where m ≥ M/U ≥ n^(1/11).

**Lemma 4 (regime L).** Let Y = U^(1+4θ) and i₀ = ⌊ςJ₀⌋. Then |z_i| < 1/Y for i > i₀.

*Proof.* Put b = ςJ₀/(50Y²), η = b/(24M), ρ = 8η^(−3), K_0 = 1, K_(i+1) = ρK_i². Here η ≥ c/(UY²) and η ≤ 1/(64U²). The bands (K_i, K_(i+1)] are disjoint and have total at most 2M, so one of the first ⌈2M/b⌉ has mass at most b. Take its K. Let ω = √η/K; put x = ω if ωl ≥ 2 and x = ω/4 otherwise. As D ≤ l, (1+2xD)/|1−xl| ≤ 5. V = ρK² is allowed in Lemma 1, since x ≥ ω/4. So ln|∏(1−xz_i)| ≤ ln 5 + 21 + 2.5x²b.

As x ≤ √η ≤ 1/(8U), x|a_i| ≤ 1/4, so 1+x²|z_i|² ≤ |1−xz_i|²·exp(4x|a_i|), and Σ ln(1+x²|z_i|²) ≤ 47 + 5x²b.

The number of bands is at most 2M/b + 1 ≤ C·U·Y² = C·U^(3+8θ) ≤ (1/2)ln ln n. So K ≤ ρ^(2^((ln ln n)/2)) = n^(o(1)), while b ≥ n^(1/12). So x²b ≥ 47, and the sum is at most 6x²b. Each |z_i| ≥ 1/Y contributes at least x²/(2Y²). So there are at most 12Y²b < ςJ₀/2 of them. ∎

## 4. Coefficients

Write e_j = p_j − s·q_j with integers p_j, q_j.

**(4.1)** |p_j|, |q_j| ≤ E_j := n²(3M/j)^(j/2) for 1 ≤ j ≤ k. Indeed, by Hadamard, on |w| = R ≤ 1 we have |det(1−wN)| ≤ exp(R²M/2) and |1ᵀadj(1−wN)1| = n|det(1−wN+J/n) − det(1−wN)| ≤ 2n·e^(2+U)·exp(R²M/2). Take R² = min(1, j/M). All E_j are at most E := n²(3U)^m, as m ≤ M ≤ Um. For J₀ ≤ j we have E_j ≤ n²(3κU)^(j/2).

**(4.2)** If E_j|e_i| + E_i|e_j| < s, then p_j e_i − p_i e_j = s(p_i q_j − p_j q_i) shows that the integer p_i q_j − p_j q_i is 0. If also e_i, e_j ≠ 0, the integer vectors (p_i,q_i) and (p_j,q_j) are nonzero and parallel. Being parallel is transitive for nonzero vectors. If (p_j,q_j) is parallel to (p_i,q_i) and e_i ≠ 0, then |e_j| ≤ E_j|e_i|, because e_j/e_i equals p_j/p_i or q_j/q_i with a nonzero integer denominator.

**(4.3) Regime L.** The condition of (4.2) holds whenever J₀ ≤ i < j ≤ (1+4θ)i, i ≤ 22J₀, j ≤ k.

*Proof.* Jensen's formula for G on |w| = R, R² = i₀/M, gives Σ_{i≤i₀} ln⁺|z_i| ≤ i₀/2 + U + 5 + (i₀/2)ln(M/i₀) ≤ i₀(ln U + C). Here the Perron root costs only a constant, since ln(1+2RD) − ln⁺(Rl) ≤ ln 3 by l ≥ D. Now let J₀ ≤ j ≤ 44J₀, and use Cauchy's estimate and (5.2) below on |w| = R := Y(j/m)^(1/2). As rm ≤ U, the factor exp(2Rrm) is at most exp(2YU). The z_i with i > i₀ contribute at most mR²/(2Y²) = j/2 to Σ½ln(1+R²|z_i|²). The others contribute at most Σ_{i≤i₀} (ln⁺|z_i| + ½ln(1+R²)) ≤ i₀(3 ln U + C), and i₀ ≤ ςj. As m/j ≤ κU,

|e_j| ≤ e^(2YU)·(1+Rl)·e^(j/2)·(CU³)^(ςj)·(m/(jY²))^(j/2) ≤ P·l·(C·U^(1/2+θ)/Y)^j = P·l·(C·U^(−1/2−3θ))^j, where P := 2Y·e^(2YU).

This bound decreases with j, and E_i ≤ n²(3κU)^(j/2), E_j ≤ n²(3κU)^((1+4θ)i/2). So E_j|e_i| + E_i|e_j| ≤ 2n²·P·l·(C·U^(1/2+2θ−1/2−3θ))^i = 2n²·P·l·(C·U^(−θ))^i. This is less than l/(4Un) ≤ s, because i ≥ J₀ ≥ n^(1/12), while ln P ≤ U³. ∎

**(4.4) Regime S.** The condition holds for i = k and every j with J₀ < j < k: |e_j| ≤ 2l·2^m·n^(−(j−1)/4), and 4E·l·2^(m+1)·n^(−J₀/4) < l/(4Un), because J₀ ≥ U⁵/κ and J₀·ln n/8 ≥ 2m·ln(6U).

**(4.5) Both regimes.** Let N₁ be the number of i with |z_i| > n^(−1/2), and J\* = N₁ + ⌈20Um/ln n⌉ + 20. The condition holds for i = k and every j with J\* < j < k: Jensen on |w| = 1 gives Σln⁺|z_i| ≤ Um, so |e_j| ≤ 2l·2^m·e^(Um)·n^(−(j−1−N₁)/2), and that power of n is at most n^(−9.5)·e^(−10Um). (If k ≤ J\* there is nothing to say; in Section 7, J\* < m/2.)

## 5. Growth

For X > 0 put t_i = X|z_i|, S = (1+Xl)·∏(1+t_i²)^(1/2), A(X) = Σ t_i²/(1+t_i²). A is continuous and increases from 0 to m, and A(e^v X) ≤ e^(2v)A(X) for v ≥ 0.

**(5.1)** If Xr ≤ 1/4 then |G(−X)| ≥ S·exp(−2Xrm), because |1+Xz_i|² ≥ 1+t_i²−2Xr ≥ (1+t_i²)exp(−4Xr).

**(5.2)** For g > 0 and |w| = gX: |G(w)| ≤ (1+gXl)·∏(1+g²t_i²)^(1/2)·exp(2gXrm). Indeed for a conjugate pair |1−2a_iw+|z_i|²w²| ≤ 1+g²t_i²+2gX|a_i| ≤ (1+g²t_i²)·exp(2gX|a_i|), for a real z_i |1−z_iw| ≤ exp(gX|a_i|), and Σ|a_i| ≤ 2mr.

**Lemma 5 (gap lemma).** There is A_θ such that the following holds. Let A = A(X) ≥ A_θ, Xrm ≤ θ²A/100 and Xr ≤ 1/4. Then there is an integer j with (1−θ)A < j < (1+θ)A and |e_j|X^j ≥ S·exp(−θ²A/50)/(4θA+2).

*Proof.* Let H(X) = ½Σln(1+t_i²), so dH/d ln X = A(X).

*Low terms.* Let u = θ/2. Then H(X)−H(e^(−u)X) = ∫₀^u A(e^(−v)X)dv ≥ A·∫₀^u e^(−2v)dv ≥ A(u−u²). Cauchy's estimate on |w| = e^(−u)X and (5.2) give

Σ_{j≤(1−θ)A} |e_j|X^j ≤ (C/θ)·S·exp(u(1−θ)A − A(u−u²) + θ²A/50) = (C/θ)·S·exp(−θ²A/4+θ²A/50).

*High terms.* Let u = θ/3 ≤ 1/12. Then H(e^uX)−H(X) ≤ A(e^(2u)−1)/2 ≤ A(u+1.1u²), and in the same way

Σ_{j≥(1+θ)A} |e_j|X^j ≤ (C/θ)·S·exp(A(u+1.1u²) − u(1+θ)A + 0.022θ²A) ≤ (C/θ)·S·exp(−0.18θ²A).

For A ≥ A_θ each sum is at most ¼S·exp(−θ²A/50). By (5.1) |G(−X)| ≥ S·exp(−θ²A/50). So the other terms, at most 2θA+1 of them, add up to at least half of this. ∎

Put R = θ²J₀/(100rm).

## 6. Case A: A(R) ≥ 22J₀

For X ≤ R we have Xrm ≤ θ²J₀/100 and Xr ≤ J₀/m ≤ 1/4. So for every A in [J₀, 22J₀] Lemma 5 applies at the X with A(X) = A.

Fix X with A(X) = 2J₀. Lemma 5 gives j in (J₀, 3J₀) with |e_j|X^j ≥ S·e^(−J₀).

**There is c with c ≥ 11J₀, e_c ≠ 0 and |e_j| ≤ E_j|e_c|.** In regime S take c = k, by (4.4); k ≥ m ≥ 11J₀. In regime L start with c_1 = j. While c_i < 11J₀, let c_(i+1) be the next index with e ≠ 0. Lemma 5 with A = (1+2θ)c_i (at its own X; A ≤ 22J₀) gives an index with e ≠ 0 between (1−θ)(1+2θ)c_i > c_i and (1+θ)(1+2θ)c_i ≤ (1+4θ)c_i. So c_(i+1) ≤ (1+4θ)c_i, and by (4.3) the vectors of c_i and c_(i+1) are parallel. Stop at the first c_i ≥ 11J₀ and take it as c.

By (5.2) with g = 1 and Cauchy's estimate, |e_c|X^c ≤ S·e^(J₀). So X^(c−j) ≤ e^(2J₀)·E_j ≤ n²·(CU)^(3J₀/2). As c−j ≥ 8J₀, either X < 1 or X ≤ C·n^(1/(4J₀))·U^(3/16). This is at most CU^(3/16) in regime L and at most CU^(3/16)·n^(1/100) in regime S.

On the other hand, in regime L 2J₀ = A(X) ≤ i₀ + mX²/Y², so X ≥ Y(J₀/m)^(1/2) ≥ cY·U^(−1/2) ≥ cU^(1/2). In regime S the same holds with i₀ = 0 and Y = n^(1/4), so X ≥ c·n^(1/4)·U^(−1/2). Contradiction in both regimes.

## 7. Case B: A(R) < 22J₀

Take X = R. As r ≤ U/n and J₀/m ≥ 1/(κU), X ≥ cn/U². Each t_i > 1 contributes at least 1/2 to A, so at most 44J₀ of the t_i exceed 1, and 44J₀ ≤ min(M/(2U), m/10) for κ large. Let T = ∏max(1,t_i).

**Lower bound.** For complex c, the mean of (1+cos φ)·ln|1−ce^(iφ)| over φ is −Re(c)/2 if |c| ≤ 1 and ln|c| − Re(c)/(2|c|²) if |c| > 1. Apply this to all factors of G. As a_i > −r, the maximum of ln|G| on |w| = X is at least

ln(1+Xl) − 2 + ln T − (X/2)Σa_i − (Xr/2)·M/(2U) ≥ ln(1+Xl) − 2 + ln T + g, where g := XrM/(4U) ≥ cJ₀/U ≥ cm/U²,

by (1d).

**Low terms, j ≤ J\*.** Use Cauchy's estimate on |w| = vX, v = U^(−3), and (5.2). For the N₁ indices with |z_i| > n^(−1/2), t_i ≥ n^(1/3), so ½ln(1+v²t_i²) ≤ ln t_i − ln(1/v) + n^(−1/4). For the others ½ln(1+v²t_i²) ≤ ln⁺t_i + v²/2. So the sum of these |e_j|X^j is at most

2(1+Xl)·T·exp( (J\*−N₁)·3ln U + J₀U^(−3) + m·n^(−1/4) + m·U^(−6) ).

As (J\*−N₁)·3ln U ≤ 60U·ln U·m/ln n + 63ln U, all terms in the exponent are o(g) (for J₀U^(−3) use g ≥ cJ₀/U). So the sum is at most (1+Xl)·T·e^(g/2).

**High terms, j ≥ m/2.** ½ln(1+4t²) ≤ ln⁺t + 4t²/(1+t²). So Cauchy's estimate on |w| = 2X gives at most 4·2^(−m/2)·(1+Xl)·T·exp(4A(X)+J₀) ≤ (1+Xl)·T, as A(X) < 22J₀ and κ is large.

What is left is shared by at most m terms, and g is much larger than ln m because m ≥ U⁶. So some j in (J\*, m/2) has |e_j|X^j ≥ (1+Xl)·T. (N₁ ≤ 44J₀ ≤ m/10, so J\* < m/2.) By (4.5), |e_j| ≤ E|e_k|, and |e_k|X^k = Xl·∏t_i ≤ (1+Xl)·T. So X^(k−j) ≤ E, and X ≤ E^(2/m) ≤ 9U²n^(4/m) ≤ n^(1/2). This contradicts X ≥ cn/U². ∎

## Remarks

- Where 3 comes from: the number of bands in Lemma 4 is ≍ U·Y², and (4.3) needs Y² > (M/J₀)·(m/J₀) up to small powers, which is U² in the worst case.
- The double logarithm comes from the bands K → ρK² in Lemma 4. This method cannot give n/log n without a new idea there.
- The true order of q\*(n) is open.
